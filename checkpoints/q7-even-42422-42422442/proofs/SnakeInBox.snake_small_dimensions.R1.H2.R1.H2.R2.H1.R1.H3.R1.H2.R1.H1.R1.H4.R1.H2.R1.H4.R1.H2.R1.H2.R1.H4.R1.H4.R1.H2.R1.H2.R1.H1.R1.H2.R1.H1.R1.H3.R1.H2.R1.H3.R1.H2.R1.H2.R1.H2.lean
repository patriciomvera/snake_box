import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 1153030366324899862) (lf 57349)) (node (lf 794641) (lf 116557896908816) (lf 794641) (lf 794641)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 882795697320525860) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122313) (lf 1080971122617221136) (lf 7305793459875714990136) (lf 1122313)) (node (lf 846771849111306380) (lf 105563317338136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7315496973) (lf 7822320306140008218676) (lf 7315496973) (lf 7315496973)) (node (lf 7449927727) (lf 140754334187576) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206245908618) (lf 13423108168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 8855392002071987912728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 1008922871206674510) (lf 14295916693) (lf 14295916693)) (node (lf 206716105818216) (lf 8559955857719852957704) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10256632912558071889926) (lf 1080969474624847936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516139) (lf 100067101294636) (lf 516139) (lf 516139)) (node (lf 778319) (lf 698139315632504846) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 1153051256375050252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3211631) (lf 1071946878650023972) (lf 1335435)) (node (lf 10773348927599370608674) (lf 783705505234534416) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 91269867372582) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900803498022609030) (lf 878307490654584856) (lf 9076689904751377694788) (lf 900803498022609030)) (node (lf 91277957880799342247591950) (lf 8855211858086892765208) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5302214727) (lf 7527172402059630149686) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 1130531063107223622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424645268) (lf 138549069316126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843413) (lf 1130494775062216712) (lf 1843413) (lf 1843413)) (node (lf 9445872513900345000124) (lf 7231952413996934955016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 954875284275494988) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 1071941932995690510) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 9076861011850404134926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 140748628820006) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9298023783451228373008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 7379562416274619760686) (lf 13490512007) (lf 13490512007)) (node (lf 68726792478797) (lf 1130538757541249062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 1135014318682636312) (lf 9076861042636729712710) (lf 95117487743115)) (node (lf 62125695688749) (lf 8264952076524132401176) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583948817) (lf 8265042170506912530496) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 1130537662458789992) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 8781695088973470040072) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12416393367) (lf 1135039058432458864) (lf 12416393367) (lf 12416393367)) (node (lf 16980123837) (lf 112163608428616) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 9002893894868871446548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 1044942872669356080) (lf 2617368583)) (node (lf 15772016811) (lf 9298167898639304491024) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1008901980485697582) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 135250333057072) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863553039) (lf 954849988058832926) (lf 1153056760375722092) (lf 43433863553039)) (node (lf 12282405043) (lf 9298023787849274884120) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 7822338331533634011208) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980596) (lf 140753461534830) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283283) (lf 900819991971561526) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 7822338308443889827870) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 882790748511567884) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 6789140486433576091660) (lf 3326217) (lf 3326217))) (node (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 138552693194836) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 891797948437413910) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 738672805482364950) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 9076843001849941131286) (lf 155659)) (node (lf 6510092305) (lf 6420241635954756255760) (lf 6510092305) (lf 6510092305)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143286557491204) (lf 711652308504789016) (lf 8560181064089500958776) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 116558433779736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1135006070466002996) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1130531062973005892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 13691805772) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 9298239960631389061144) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 9298239993616737894484) (lf 16443416725) (lf 16443416725)) (node (lf 2072827) (lf 7231799291609604079624) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301511) (lf 1135014321366990912) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 9002677718788222386190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7822230214356251344912) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1008900880974069804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461640) (lf 1130511269750145062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 9076843027138708570180) (lf 11476770955)) (node (lf 96218744414351) (lf 7379481339386699038744) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731087) (lf 8855337975369133785142) (lf 7449731087) (lf 7449731087)) (node (lf 7584194609) (lf 1130534361642156102) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288473609) (lf 918828892922937388) (lf 3288473609) (lf 3288473609)) (node (lf 65424767508519) (lf 7527046288075924013086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843353) (lf 882790748243132424) (lf 1843353) (lf 1843353)) (node (lf 210014640652350) (lf 7305793433487435923464) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3825410071) (lf 1135019267223158860) (lf 3825410071) (lf 3825410071)) (node (lf 4362575925) (lf 138550545711156) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 698140415546802196) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 1153003977911222292) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 9076689888258703278118) (lf 11074117765)) (node (lf 1035927981531652258) (lf 8855337954478412857360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528773) (lf 8265006131814288850990) (lf 4899528773) (lf 4899528773)) (node (lf 62129722466349) (lf 107762541953072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 783713201077731358) (lf 9076897071433748742214) (lf 112709673787525)) (node (lf 35737416605713) (lf 7379517368183718068248) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510190609) (lf 7822338327135587500096) (lf 6510190609) (lf 6510190609)) (node (lf 9224480056519836713138) (lf 140754334580840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 95668451000366) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 9297969747952281223198) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 8781713103371979554824) (lf 3195139) (lf 3195139))) (node (node (lf 12416393353) (lf 6346364587667236257808) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898681516) (lf 131954818023496) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 9076689878363098628116) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 819744752043212816) (lf 1107994367903711280) (lf 4765048839)) (node (lf 24741897609229) (lf 6420178589958019465240) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 9298113871936450363438) (lf 15638012101) (lf 15638012101)) (node (lf 139104127393965) (lf 882806692436803640) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723237347941498886) (lf 1080953531370700830) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308953267) (lf 8855337958876459368472) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 1135007172595253302) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 954849988058923038) (lf 3825639449) (lf 3825639449)) (node (lf 761941) (lf 1044920335097200652) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 1107962482066325516) (lf 3244303) (lf 3244303))) (node (node (lf 253977) (lf 7526983229984559317008) (lf 253977) (lf 253977)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1062934734277804054) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 1044917583901753366) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1153055655092715542) (lf 1204357)) (node (lf 417827) (lf 7379472327789397770256) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 774708756306296856) (lf 1153049060304551992) (lf 110510650499207)) (node (lf 26941189316623) (lf 6641602569237720039448) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268718) (lf 1130534361507938372) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1140973577) (lf 15033172003) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728663) (lf 698136016694919176) (lf 1728663) (lf 1728663)) (node (lf 1711436585663037532) (lf 1153003977105915912) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100615985488019) (lf 109964249645128) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 882790748645785614) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 8781388847497343172622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 1153030367264423972) (lf 2483101701)) (node (lf 1026919682161262724) (lf 7527091316375616405520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 9298167914032467279916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 954852741401444376) (lf 1153051260133146692) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 8264925054926368129048) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510207053) (lf 9298077847537477845046) (lf 6510207053) (lf 6510207053)) (node (lf 141303419363565) (lf 1130538759688732742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 954857684640227372) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295834777) (lf 1044920334828765192) (lf 14295834777) (lf 14295834777)) (node (lf 141304224686305) (lf 9076680864566774104072) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 31337759285257) (lf 138546787237955) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 12214452278) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130494775867523092) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 1098959680723877908) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 1153049059096592422) (lf 13221798021)) (node (lf 1400875) (lf 8855355968876922372112) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 7822320302841473335342) (lf 4899528713) (lf 4899528713)) (node (lf 110016382146554406048989228) (lf 127553751547952) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918813498284261508) (lf 819741998096760862) (lf 9076861061328427384936) (lf 918813498284261508)) (node (lf 11215908654132681342992) (lf 8855256894083166552088) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7583899665) (lf 1008911876090347584) (lf 7583899665) (lf 7583899665)) (node (lf 8389566517) (lf 1130537662727225452) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704425491) (lf 864790095440904244) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 9297978755151535980574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 738675560435449868) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 1153052355618258952) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 7084234350616960499728) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 123158993305676) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 140754333892628) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 9003056024455457079316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 1108013059601662000) (lf 13355786375)) (node (lf 33538124849165) (lf 711652309242986520) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044945627757707400) (lf 8264961099116549947444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368015970476) (lf 1044936279022436408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87420906365063) (lf 11544059948) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 8265060162915189489688) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045589) (lf 1008918473160114252) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 6789032397843495747592) (lf 7986896951) (lf 7986896951))) (node (node (lf 7822230218758660702340) (lf 105564055650368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 8265096195010743402526) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1153029266142167052) (lf 3424537) (lf 3424537))) (node (node (lf 6509813785) (lf 94567664025616) (lf 6509813785) (lf 6509813785)) (node (lf 141300197744825) (lf 8855220876281263800364) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 1107970730551590934) (lf 7449944167) (lf 7449944167)) (node (lf 3211601) (lf 7231952421693516349462) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 882795691481890852) (lf 1204359)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 900814488709169196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 1107975678689460260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 684626317392527492) (lf 810737553325326360) (lf 9076897063737167347768) (lf 684626317392527492)) (node (lf 61026049810471) (lf 7527046284777389129752) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 864791189248278582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 1130538759554515012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 139279) (lf 16107462768) (lf 139279) (lf 139279)) (node (lf 9002857885867424759972) (lf 10603839518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1630359) (lf 698140414741495816) (lf 1630359) (lf 1630359)) (node (lf 14020088509751603462204) (lf 1153012773199069192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10671546503) (lf 112161125417036) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 1044920335231418382) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 1153029266276384782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 1153049058962374692) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 864770298527350800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 1008913529116033048) (lf 8707908146763358076998) (lf 3020038157)) (node (lf 1071961176664260750) (lf 7084360455804573614104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583948873) (lf 9298167919530025418806) (lf 7583948873) (lf 7583948873)) (node (lf 140753663541484) (lf 1130533264412213352) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 1080958479508570156) (lf 9731948684) (lf 9731948684)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 141304157569248) (lf 9002902895471056437256) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 101715094462613) (lf 1135023665269669972) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 1130511268542185492) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9002839851673342902292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 878285499884830736) (lf 1062950674377408560) (lf 1543577607)) (node (lf 11745468587) (lf 1134986279256702992) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 918829986730311726) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 130852286480432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401540) (lf 878307491057238046) (lf 9076870070726705397868) (lf 918828891648401540)) (node (lf 11216124835161333661712) (lf 864774696573861912) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473472877428752) (lf 8855446067257749012544) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 139104664576181) (lf 1099009161364930670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 8265006123018195828766) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 85221546786828) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 1153002877862707212) (lf 3211529) (lf 3211529))) (node (node (lf 2080563215) (lf 7822104113566684741648) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 16107044942) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1130494776001740822) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 1153051256911921172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 107212048023568) (lf 140753326932016) (lf 11208417415)) (node (lf 95119232770189) (lf 9297870665461944008728) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211047) (lf 1071957876786708536) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911367) (lf 12080930868) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 1008889885857792024) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 8855392030659290234956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 8707502788712033533960) (lf 7986913385) (lf 7986913385))) (node (node (lf 30238650343447) (lf 954868679756505152) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897432) (lf 9298167906335885885470) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980353237) (lf 1107970729880502284) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 8707908114877520871436) (lf 3473693) (lf 3473693))) (node (node (lf 204817) (lf 105562780467216) (lf 204817) (lf 204817)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 90170355744804) (lf 7986864231) (lf 7986864231)) (node (lf 3424597) (lf 9002893895968383074326) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8707908120375079010326) (lf 90117)) (node (lf 794689) (lf 123154966773776) (lf 794689) (lf 794689)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1130511269615927332) (lf 6912794663) (lf 6912794663))) (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 8560172056890246201400) (lf 9739988966106397196292)) (node (lf 1062952877763674276) (lf 109961363914776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 891820488761327684) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908614) (lf 13423370312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025196665124454420) (lf 9298113859841822457880) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832803989) (lf 1080987063388209230) (lf 14832803989) (lf 14832803989)) (node (lf 206716105818168) (lf 8707529810309797806088) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10256632915856606773254) (lf 1080969471201927232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 417835) (lf 109962706092076) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 698140415144149006) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 1153052355886694412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1098968476816900132) (lf 1597579)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 8265060173910305767468) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 137999849750566) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900803498022609028) (lf 900803493190197272) (lf 1153030369411907652) (lf 900803498022609028)) (node (lf 91277957943850287122169870) (lf 9297933715856727310360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6375989319) (lf 900819986267308086) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 1062958374113345606) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 810742501865848876) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 85221278351368) (lf 1745097) (lf 1745097)) (node (lf 9445872513899808129212) (lf 7305739390291907379208) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910037) (lf 1008918479804039244) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 12080234548) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 1130534357884059662) (lf 843811) (lf 843811)) (node (lf 3359023) (lf 1153052356020912142) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 9002839861568947552294) (lf 11074084997)) (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 7527136368864564609070) (lf 15503777927) (lf 15503777927)) (node (lf 68726792478765) (lf 140754334040102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787531) (lf 10940039198) (lf 1153051260267364422) (lf 112709673787531)) (node (lf 35737416622097) (lf 8855247886883911794712) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510190665) (lf 8855337980866691924032) (lf 6510190665) (lf 6510190665)) (node (lf 16443662547) (lf 1108013062084804712) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 864786790463569966) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7822230222052832739358) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 9003056017858387312648) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 101715094446217) (lf 1135039060579942512) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 13422411848) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1062934734143586324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 1153029266679037972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 774708755769425936) (lf 140750642249776) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 9298239956233342550032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 1080959575597367342) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091565) (lf 138005219033136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 954870333990141982) (lf 1153055660998295662) (lf 43433863667727)) (node (lf 12148170899) (lf 900803493592891416) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 8855355999663247949896) (lf 1745107) (lf 1745107)) (node (lf 1135041812513849524) (lf 140754334629998) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190661) (lf 100060793167926) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 8265060166213724373022) (lf 3825655833) (lf 3825655833)) (node (lf 794717) (lf 1130511268005314572) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 6346391609265000529936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 131956428636256) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 8560027923010472411158) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 1153049058022850582) (lf 77978150488493595035746308)) (node (lf 10625756967207314849808) (lf 6641602564839673528336) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1130531060825522212) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143287027277830) (lf 878288798956634136) (lf 9076689898154307928120) (lf 9740205143287027277830)) (node (lf 1062952877763625100) (lf 123155503644696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 8265096207105371308084) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 1062957274601717828) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140973581) (lf 1335374) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 94568603549726) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 7305586267904576503816) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 918844280247222307) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 1130494775464869902) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 1153003977508569102) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8707745998485074772004) (lf 1089541)) (node (lf 810742502000967812) (lf 9297969740255699828752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 1080958476085739564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542600) (lf 891803996086911014) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 89620398850072) (lf 1153049061109858372) (lf 13624254603)) (node (lf 131403384971431) (lf 7527055291976643887128) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 9298059833138968330294) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161841) (lf 1098987171132375110) (lf 7584161841) (lf 7584161841))) (node (node (lf 139273) (lf 918841537910636588) (lf 139273) (lf 139273)) (node (lf 65424767508503) (lf 774706002561171486) (lf 65424767508503) (lf 65424767508503)) (node (lf 1646745) (lf 1130511267736879112) (lf 1646745) (lf 1646745)) (node (lf 210014640521278) (lf 8560172030501967134728) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31337759301641) (lf 1135019269370642508) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 105565330604086) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 738675560972320788) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 738671705970737172) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 1153030367398641702) (lf 13221601413)) (node (lf 1035923583015338118) (lf 9298059812248247402512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8855301942174068244526) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 138001863180336) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552868493) (lf 810734798842003486) (lf 1153055658313941062) (lf 112711552868493)) (node (lf 62126769446957) (lf 7527091320773662916632) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583932433) (lf 8265060184905422045248) (lf 7583932433) (lf 7583932433)) (node (lf 2007157) (lf 1071986464089030764) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 107214061289518) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 9003074032256896827400) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 6420151563962208682000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1098963531162615828) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1153030366190682132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 878301992559493136) (lf 140750776483888) (lf 9597689991)) (node (lf 26941055082509) (lf 6641539518842936737816) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 8855446057362144362542) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 1130511270958104632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044590043142) (lf 1080950779504255006) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8929043885775664726162) (lf 9298059816646293913624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 8855392028460266979400) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 140753998405750) (lf 974963) (lf 974963))) (node (node (lf 810731505810817156) (lf 900825483422752832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 1008893184392675358) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 140746883989516) (lf 3195157) (lf 3195157))) (node (node (lf 253969) (lf 711647911196475408) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 1071939182068629526) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1153056754604359702) (lf 1335429)) (node (lf 1351843) (lf 7527046280379342618640) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 8855301941074556616748) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1130534359360454692) (lf 16577781959) (lf 16577781959))) (node (node (lf 84122371432581) (lf 878296495538143256) (lf 9003074058645175894072) (lf 84122371432581)) (node (lf 61026184060967) (lf 6715389545532692463640) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 9298239976024551850036) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957436235950) (lf 1098986071620747332) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 26939175854089) (lf 15033720928) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 105563719991326) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827015) (lf 1130481580922486792) (lf 1827015) (lf 1827015)) (node (lf 1711436585663037500) (lf 738665108900970504) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10671546515) (lf 954873077803057219) (lf 10671546515) (lf 10671546515)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130511268139532302) (lf 17248821469) (lf 17248821469)) (node (lf 3211559) (lf 1153012773601722382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8855256889685120040976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7084360467899201519662) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1062940781927301158) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 954846689523949592) (lf 1153052359644790852) (lf 1155085)) (node (lf 855780147877691534) (lf 8855220865286147522584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583948877) (lf 1008906378532208694) (lf 7583948877) (lf 7583948877)) (node (lf 141303419363561) (lf 140750777180230) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 954870334929666092) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7084333437505344225310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101141145) (lf 1130531058946473992) (lf 15101141145) (lf 15101141145)) (node (lf 141304224686273) (lf 1153029265873731592) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3825410057) (lf 138551552344142) (lf 3825410057) (lf 3825410057)) (node (lf 499765) (lf 123157516910646) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 85222083657748) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 7231952420594004721684) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 9076861025044543668262) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 9298077826646756917264) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 138004279394352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046280383705464964) (lf 878301993499017246) (lf 1153051262549065832) (lf 7527046280383705464964)) (node (lf 11216124835161333678124) (lf 9297978751853001097240) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7584096273) (lf 1080969471202017344) (lf 7584096273) (lf 7584096273)) (node (lf 7852433461) (lf 1108015261108060268) (lf 7852433461) (lf 7852433461))) (node (node (lf 3556974613) (lf 98966985883700) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130493675819008012) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1153055654153191432) (lf 3547567) (lf 3547567))) (node (node (lf 172045) (lf 7379382255796850196496) (lf 172045) (lf 172045)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 738675561106538518) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 9076843000750429503508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 918823943845543952) (lf 140753058463792) (lf 10134610055)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 8855256909476329340980) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 1130531062167699512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96216999387271) (lf 13087637548) (lf 96216999387271) (lf 96216999387271)) (node (lf 29140480991253) (lf 8855355973274968883224) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1080976068271784012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 8707493781512778776584) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087049461892) (lf 105558351306816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703129) (lf 8855392005370522796062) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389))) (node (node (lf 4362330129) (lf 95667175669776) (lf 4362330129) (lf 4362330129)) (node (lf 141300197728441) (lf 7084360466799689891884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 140754333909014) (lf 7986815079) (lf 7986815079)) (node (lf 3244369) (lf 7305793441184017317910) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 891802890870849572) (lf 1335431)) (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8265042159511796252716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 819744752580083736) (lf 8560181070686570725444) (lf 7379382255801213173892)) (node (lf 34637770711055) (lf 774702704026288152) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 7822284278442500816950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211053) (lf 140750642962500) (lf 7584211053) (lf 7584211053))) (node (node (lf 3288473615) (lf 16107724912) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 116558836432926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023575) (lf 738675560167014408) (lf 2023575) (lf 2023575)) (node (lf 141304224719085) (lf 1044909887320358920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282224791) (lf 112155421147203) (lf 12282224791) (lf 12282224791)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 1130531059349127182) (lf 827459) (lf 827459)) (node (lf 3326247) (lf 9076689875064563744782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 9076861023945032040484) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 7822284257551779889168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 819750794927980590) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 1098969578946330662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167521805) (lf 1080947480969371672) (lf 9003056051943247773766) (lf 5167521805)) (node (lf 1071961176664227982) (lf 7379508360984463310872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302198289) (lf 7527172407557188288576) (lf 5302198289) (lf 5302198289)) (node (lf 140753663541480) (lf 1071984265065775208) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948680) (lf 1080971124496269356) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669491) (lf 8855220868584682405918) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 1130534357481406472) (lf 778315) (lf 778315)) (node (lf 141304157569216) (lf 9076689871766028861448) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10268893333) (lf 1135023662652096579) (lf 10268893333) (lf 10268893333)) (node (lf 1024061) (lf 123158187999296) (lf 1024061) (lf 1024061)) (node (lf 1925315) (lf 891797948303196180) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 7305793440084505690132) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 734173610343907344) (lf 1071957873766367280) (lf 2617319431)) (node (lf 11611234443) (lf 8855391997673941401616) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 8265060175009817395246) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 138004682096688) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 918841536971112478) (lf 1153052362329145452) (lf 1171471)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 12396716473472877395984) (lf 9298167925027583557696) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 139104664461493) (lf 1130537662861443182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840614172431630340) (lf 1080962877555081268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 8855301933377975222302) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 137998104920076) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 8559964867118130970636) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777367054) (lf 8264825971336519286800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516143) (lf 16912449614) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 85222217875478) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 9003083046053221351444) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 954870333050617872) (lf 1108016358136594480) (lf 13355901063)) (node (lf 103915460010125) (lf 95667712540696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1130534360702631992) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 1080947480969461784) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 8855446073854818779212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 1152999579059339272) (lf 7986913337) (lf 7986913337))) (node (node (lf 30238650327059) (lf 954870336271843392) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881048) (lf 9298239963929923944478) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980353229) (lf 1130538755796418572) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 1153049057351761932) (lf 3490077) (lf 3490077))) (node (node (lf 532505) (lf 109960827043856) (lf 532505) (lf 532505)) (node (lf 140750441922748) (lf 7822230229749414133804) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 137999715532836) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 1153029266813255702) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8781695096670051434518) (lf 90119)) (node (lf 4362280977) (lf 131951059927056) (lf 4362280977) (lf 4362280977)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 891802896575283236) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760533807327459983364) (lf 1135014318145765392) (lf 8707746009480191049784) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 112160387203096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 1008905279020580916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206178758790) (lf 13690830883) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 8855446045267516456984) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416773) (lf 1135030259721961550) (lf 16443416773) (lf 16443416773)) (node (lf 206716105719864) (lf 1153002877594271752) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 87421443301523) (lf 1135012670153392192) (lf 87421443301523) (lf 87421443301523)) (node (lf 1414164371881738282) (lf 112161729380396) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778271) (lf 738675560569667598) (lf 778271) (lf 778271)) (node (lf 3277089) (lf 1153055654421626892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1107975676205858852) (lf 1335443)) (node (lf 10773348927598900822020) (lf 7084360451406527102992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 8855355984270085161004) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080992019110461640) (lf 1130504672680280102) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 900827138058944536) (lf 8707908145663846449220) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 6715398552731947221016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 7822320307239519846454) (lf 7449731143) (lf 7449731143)) (node (lf 7584194665) (lf 1130533262130511942) (lf 7584194665) (lf 7584194665))) (node (node (lf 139277) (lf 864785697394393132) (lf 139277) (lf 139277)) (node (lf 31339772796967) (lf 6641602572536254922782) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745049) (lf 137997836484616) (lf 1745049) (lf 1745049)) (node (lf 9335178535360133824700) (lf 8560117987306438590472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13745439023113) (lf 1080976071694614604) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 116560312827956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1107970730014720014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 6789077440436839301140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 8707745999584586399782) (lf 13221568645)) (node (lf 127005875364007) (lf 7822320286348798918672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 864786791201767470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 101165472088112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 13087522846) (lf 9076870049835984470086) (lf 112711552835723)) (node (lf 62126769446959) (lf 9297969744653746339864) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583932489) (lf 9298059838636526469184) (lf 7583932489) (lf 7583932489)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 8264952079822667284510) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 140747891343368) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 9076842994153359736840) (lf 3162371) (lf 3162371))) (node (node (lf 10268876937) (lf 5829855753602429288464) (lf 10268876937) (lf 10268876937)) (node (lf 16980091061) (lf 116561655005256) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8560181044298291658772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 878296495001272336) (lf 1044943972181000240) (lf 2617434119)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 1135002771931119662) (lf 13490512009) (lf 13490512009)) (node (lf 132507057627309) (lf 17181138992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81604190059559036492267526) (lf 1008895937332641822) (lf 1153056760509939822) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1008916274136858696) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 954863182198366262) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 8855355976573503766558) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 891797947766325260) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 828739301008605196) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 6420178585559972954128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 1044920335768289302) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 8560036930209727168534) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 9076861016248450646038) (lf 1106053)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 864785691690139692) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 1062939682415673380) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205143287027277828) (lf 10939990040) (lf 1153030368606601272) (lf 9740205143287027277828)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 8855392017465150701620) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 1130533261996294212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854093) (lf 1597518) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 698134917183275016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 8559964864919107715080) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 918844286085726280) (lf 10671562903) (lf 10671562903)) (node (lf 1548443) (lf 138550008840236) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 85221681004558) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 6125057700878335901710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8707755005684329529380) (lf 872488965)) (node (lf 1026919682631049378) (lf 7084369458605781860368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 8265096202707324796972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957033582792) (lf 1130512369261789222) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11476787339) (lf 83568118751256) (lf 9003074065242245660740) (lf 11476787339)) (node (lf 131404458746023) (lf 783709903281045528) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 8265060179407863906358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992432) (lf 1130537660177088582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473609) (lf 94568939372588) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 891797947497889800) (lf 15101239497) (lf 15101239497)) (node (lf 210014103650366) (lf 8707745983091911983112) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1677893641) (lf 116553870327875) (lf 1677893641) (lf 1677893641)) (node (lf 532541) (lf 109963377180726) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 1153011674492731412) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 1035927981061849222) (lf 918813494055895056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 7527172397661583638574) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162339885) (lf 108862053597232) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112711552835717) (lf 878300893987373086) (lf 1153056757825585222) (lf 112711552835717)) (node (lf 62125695672337) (lf 819738700300075032) (lf 62125695672337) (lf 62125695672337)) (node (lf 7584096329) (lf 8855355995265201438784) (lf 7584096329) (lf 7584096329)) (node (lf 8389566579) (lf 1130534364192292972) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 819741998834958366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 9076861008551869251592) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 6641512492847125954576) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 13690847308) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 8707908119275567382548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 1062977062656868400) (lf 10134560903)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 9298167915131978907694) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 891813891691561016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365067) (lf 1134993975838007326) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 918817892102406168) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9298167929425630068808) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 140754334695542) (lf 7986896951) (lf 7986896951))) (node (node (lf 954846693886673028) (lf 900827140743299136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719541) (lf 1080950779504345118) (lf 106115288719541) (lf 106115288719541)) (node (lf 761933) (lf 1062934733606715404) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 7231952416195958210572) (lf 3162391) (lf 3162391))) (node (node (lf 532511) (lf 8264852992934283558928) (lf 532511) (lf 532511)) (node (lf 4362543153) (lf 783720898397323308) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 1107967979624464406) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 747687701318516772) (lf 1597573)) (node (lf 1368227) (lf 774698305979777040) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 9298023798844391161900) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 1098968479434702884) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499205) (lf 783715955561054232) (lf 9076861034940148318264) (lf 110510650499205)) (node (lf 61026184060943) (lf 7084324427007554584600) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 7379562420672666271798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973577) (lf 15033172035) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 109961766567966) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826967) (lf 698139315229851656) (lf 1826967) (lf 1826967)) (node (lf 1711436585662906428) (lf 8707601867903835865096) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 140752589668572) (lf 891797947900542990) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 828740400520232974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 8781695104366632828964) (lf 2483134469)) (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347394) (lf 8264952088618760306734) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005387) (lf 954870333587488792) (lf 1153055658179723332) (lf 3020005387)) (node (lf 1071961176664260774) (lf 9297942723055982067736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302231057) (lf 8265096208204882935862) (lf 5302231057) (lf 5302231057)) (node (lf 141303419347177) (lf 140754334302278) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 783713201815928862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159531028632) (lf 1062934733338279944) (lf 123159531028632) (lf 123159531028632)) (node (lf 141304224555201) (lf 8560181037701221892104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107765) (lf 131953610063926) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1130504671472320532) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 7305739396888977145876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 1597475) (lf 1153052357631524902) (lf 1105927)) (node (lf 3020251147) (lf 954842291477528592) (lf 3020251147) (lf 3020251147)) (node (lf 7047028805) (lf 8855337970971087274030) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 129752774836272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891648401546) (lf 864780749256523806) (lf 1153052362060709992) (lf 918828891648401546)) (node (lf 11216124826914795126800) (lf 7379562404179991855128) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644405983100600336) (lf 1135012667535769664) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 68727329169461) (lf 1130538762238869612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704458261) (lf 954862087988478004) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 1153056753664835592) (lf 3383707) (lf 3383707))) (node (node (lf 1279072875734794252) (lf 7526956208386795044880) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 138552156323916) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 1130493676490096662) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1153049057888632852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 1071986461069115440) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 8264852997332330070040) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 7379562419573154644020) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 1062950677531951160) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 9298077831044803428376) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 1135019264605536332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 6789041405042750504968) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087250813060) (lf 107215269249088) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845495992472) (lf 9298113863140357341214) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 1098963530625744908) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 9076689873965052117004) (lf 3391773) (lf 3391773))) (node (node (lf 6509813777) (lf 98965710602256) (lf 6509813777) (lf 6509813777)) (node (lf 106115624304824) (lf 7379508371979579588652) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 8560172038198548529174) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1044925280483147812) (lf 1597575)) (node (lf 29140078338053) (lf 9297933711458680799248) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 8855337969871575646252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161865) (lf 140748495478820) (lf 7584161865) (lf 7584161865))) (node (node (lf 900799099506311300) (lf 819738699561877528) (lf 8707755023276515573828) (lf 900799099506311300)) (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 140754334285892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140957193) (lf 16912769148) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 123155906297886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577519767) (lf 1130493675550572552) (lf 16577519767) (lf 16577519767)) (node (lf 141304224653533) (lf 1107960283043069960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 112163272900684) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 105565196386356) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 1062934733740933134) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 1153030365788028942) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 1153055656032239652) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 8264961095818015064110) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 1134996726496591896) (lf 9076843028238220197958) (lf 5167751181)) (node (lf 35737416622125) (lf 810731501045317656) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096335) (lf 900825483825446976) (lf 7584096335) (lf 7584096335)) (node (lf 140753663525096) (lf 1130534363923857512) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731932296) (lf 1135001675037114412) (lf 9731932296) (lf 9731932296)) (node (lf 105015777091751) (lf 9297942726354516951070) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 1098963530357309448) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 1153030365385375752) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094462601) (lf 1135023667417153620) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 131954281152576) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 1130512368053829652) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8560172037099036901396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 878288798419763216) (lf 1098979471933243440) (lf 4764803079)) (node (lf 15772000427) (lf 9298113855443775946768) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 8855355985369596788782) (lf 13490512069) (lf 13490512069)) (node (lf 132507057823949) (lf 134150821412912) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25840603766799) (lf 89620801503262) (lf 9076897092324469669996) (lf 25840603766799)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473472743178256) (lf 9298239982621621616704) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190675) (lf 1135006073083625524) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 900806792127774750) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 828747552983023628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 1153003977374351372) (lf 3260681) (lf 3260681))) (node (node (lf 105014031999119) (lf 8855121781696298680336) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 123159530176596) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 137998776008726) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 1153052356423565332) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 140753461166128) (lf 13356032135)) (node (lf 130303739076749) (lf 98966247473176) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315497029) (lf 9298023803242437673012) (lf 7315497029) (lf 7315497029)) (node (lf 7584210991) (lf 1130537659237564472) (lf 7584210991) (lf 7584210991))) (node (node (lf 711647915559436422) (lf 12886237248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 1134990677303214104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509764628) (lf 9298167931624653324364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986815033) (lf 6789068426640514777096) (lf 7986815033) (lf 7986815033))) (node (node (lf 84022336846697872777953286) (lf 1008911880586788928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499763) (lf 95669054717996) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 140747891376140) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 9003074034455920082956) (lf 3522845) (lf 3522845))) (node (node (lf 794649) (lf 112159850332176) (lf 794649) (lf 794649)) (node (lf 140750441922744) (lf 8264952087519248678956) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 828752501791981604) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 8560181045397803286550) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 9003056025554968707094) (lf 548871)) (node (lf 6510092313) (lf 138548129792016) (lf 6510092313) (lf 6510092313)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1130512369127571492) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205138888510980100) (lf 734173610880778264) (lf 1153029269094957112) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 10201186328) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1080962874132250676) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1044942876092203076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 13691543628) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 9298167903037351002136) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295802005) (lf 9298167936022699835476) (lf 14295802005) (lf 14295802005)) (node (lf 206715971502136) (lf 6789077433839769534472) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10268893331) (lf 1135012667535679552) (lf 10268893331) (lf 10268893331)) (node (lf 1564861) (lf 11543363628) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1130493675953225742) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 1153056753933271052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3342703) (lf 140748494602276) (lf 1597587)) (node (lf 99517413499013) (lf 7527082309176361648144) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 9298077842039919706156) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957033582820) (lf 882796796832153638) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 918817891968114712) (lf 9003056050843736145988) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 7084333434206809341976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 8265042165009354391606) (lf 5302181903) (lf 5302181903)) (node (lf 62129722695729) (lf 1071965573368102982) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288473613) (lf 900814494413422636) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 1130504670667014152) (lf 1843401) (lf 1843401)) (node (lf 210014640652382) (lf 1153022668803866632) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1677910025) (lf 1080976073842098252) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 140754333843470) (lf 1892581) (lf 1892581)) (node (lf 3522863) (lf 8707538824106122330132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1153029267886997542) (lf 10000375941)) (node (lf 819750800901554310) (lf 8265042144118633463824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 7822284274044454305838) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 138001057775664) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 783715955963707422) (lf 1153052359779008582) (lf 95117487743109)) (node (lf 62125695688721) (lf 7084369463003828371480) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584096333) (lf 918839882334961728) (lf 7584096333) (lf 7584096333)) (node (lf 16309182643) (lf 140753058881640) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 8855247890182446678046) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 140754333794312) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1153049057083326472) (lf 3187075) (lf 3187075))) (node (node (lf 12416393365) (lf 83572547584016) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 123158724870216) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1071941933398343700) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 9002902902068126203924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 783715955024183312) (lf 1062958370958917680) (lf 4764917767)) (node (lf 26941055131685) (lf 6346391613663047041048) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 17181925424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370651179753903570950) (lf 1008913529518686238) (lf 1153056760912593012) (lf 81605370651179753903570950)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 1080973869248528456) (lf 1990867) (lf 1990867)) (node (lf 1135041811574325428) (lf 140753864188020) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136316053) (lf 1008906383028650038) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 9298077834343338311710) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 1130512367516958732) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 891789696731316236) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 138554572243056) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 9076545764274534137878) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1153052356557783062) (lf 1138821)) (node (lf 319523) (lf 7084324422609508073488) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1130533259848810532) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 13087473688) (lf 9003056044246666379320) (lf 84122371432583)) (node (lf 26941189349415) (lf 138548666662936) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 8855446060660679245876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 1071964473856475204) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1140973581) (lf 14228676692) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 1130480481410842632) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 8707538817509052563464) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 918844288233209928) (lf 12282175639) (lf 12282175639)) (node (lf 2056381) (lf 100067235512366) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 137998239137806) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 738668407435853838) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 1026915284114751620) (lf 7379517363785671557136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 8855446056262632734764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957033566408) (lf 1044926383417786406) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13624270987) (lf 107212584894488) (lf 9076861041537218084932) (lf 13624270987)) (node (lf 131403384938639) (lf 7822203197156533583896) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231113) (lf 8855355989767643299894) (lf 5302231113) (lf 5302231113)) (node (lf 132507192107241) (lf 1107994370387132486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 401425) (lf 107213927071788) (lf 401425) (lf 401425)) (node (lf 65424633258023) (lf 6641611579735509680158) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101239449) (lf 1130512367248523272) (lf 15101239449) (lf 15101239449)) (node (lf 1720439936224313406) (lf 9002893888271801679880) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825410069) (lf 131954482479182) (lf 3825410069) (lf 3825410069)) (node (lf 8389140541) (lf 112162400469046) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 747682760227078164) (lf 1876131) (lf 1876131)) (node (lf 3260721) (lf 1044916484390125588) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 9076843010646034153510) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 7822338300747308433424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 900815588220796974) (lf 7047028807) (lf 7047028807)) (node (lf 68726792233005) (lf 138001997414448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774698310208405636) (lf 819744752982736926) (lf 8781713156148537688168) (lf 774698310208405636)) (node (lf 62126769446929) (lf 8264961083723387158552) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510157841) (lf 954868679756595264) (lf 6510157841) (lf 6510157841)) (node (lf 8389566549) (lf 1099008061853302892) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 698140415009931276) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 1153051256106614792) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 6715299469142098378768) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 140747891441684) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 8781695095570539806740) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 864770297789153296) (lf 1071984262045827120) (lf 11208302727)) (node (lf 59926672416781) (lf 7526983234382605828120) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 7084369478396991160372) (lf 15638012041) (lf 15638012041)) (node (lf 8855504637150434525356) (lf 1130512370469748792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387275) (lf 1135014319085289502) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 7822338305145354944536) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 9298239987019668127816) (lf 64327135158293) (lf 64327135158293)) (node (lf 974903) (lf 630578717843881992) (lf 974903) (lf 974903))) (node (node (lf 954862087250813074) (lf 918841539252813888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107974297) (lf 1134993975838097438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1024093) (lf 1130533258238197772) (lf 1024093) (lf 1024093)) (node (lf 3277079) (lf 8707691942095406694412) (lf 3277079) (lf 3277079))) (node (node (lf 794655) (lf 8855148803294062952464) (lf 794655) (lf 794655)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 140747555078166) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 828752495148138532) (lf 1138823)) (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 7527172396562072010796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 878297595049787416) (lf 9003083065844430651448) (lf 110511187435657)) (node (lf 25841409253391) (lf 7379472332187444281368) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 7527136373262611120182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 1107993270875504708) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 15033983072) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 112160789856286) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023623) (lf 1130484879457419272) (lf 2023623) (lf 2023623)) (node (lf 1711436585126035516) (lf 8707610875103090622472) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 100615985488007) (lf 1080973872671359048) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 11677581358) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 1130512367651176462) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 140747018207246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 9076843009546522525732) (lf 4630618117)) (node (lf 30239724199943) (lf 7527136352371890192400) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027628456416746422278) (lf 7084369475098456277038) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040943819) (lf 1071947981182058534) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 1008895936929988632) (lf 1153056757691367492) (lf 5167489035)) (node (lf 1071952929991475342) (lf 6715425574329711493144) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510207049) (lf 8855446061760190873654) (lf 6510207049) (lf 6510207049)) (node (lf 132507124990184) (lf 1062977065811017832) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 1008913530458210348) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 7822203200455068467230) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 8707754990291166740488) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 84122774184073) (lf 1080980466318344259) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 109964048269376) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 882790749048438804) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8560117993903508357140) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 734170311808974864) (lf 1153055656166457382) (lf 1006706695)) (node (lf 3154468875) (lf 1080943082922950672) (lf 3154468875) (lf 3154468875)) (node (lf 4899512329) (lf 9298059828740921819182) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 138004547862576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 1153056760107286632) (lf 918828891447050372)) (node (lf 11216124835161333678096) (lf 7527136356769936703512) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716463577138528272) (lf 8265096213702441074752) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139104664576213) (lf 140754334613612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801155093) (lf 954870335466537012) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 864777995108745246) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1130494775330652172) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 639588116121894924) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 684626313432203280) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 15033172046) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 747682760361295894) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 9076861015148939018260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 89619861979152) (lf 1108015258624950320) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 8855148807692109463576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 13087653934) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 954846689524039704) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 8265096220299510841420) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805928259766) (lf 8559928836122088685576) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1237015) (lf 954868685058244672) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 8855446048566051340318) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832804045) (lf 1130537656284774412) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 1153030365653811212) (lf 3440925) (lf 3440925))) (node (node (lf 6510092319) (lf 100065222246416) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151800) (lf 7527082324569524437036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 8707745990788493377558) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1062939679261065252) (lf 1204363)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 918828887218683948) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040712) (lf 140754334023716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900803497552822404) (lf 864780748853870616) (lf 9002902928456405270596) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 8264916047727113371672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 8855301946572114755638) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211049) (lf 1044943975603830854) (lf 7584211049) (lf 7584211049))) (node (node (lf 26939175837705) (lf 16913031292) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 131951999451166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568218308758) (lf 747682759421771784) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9445872513900345131196) (lf 140746615554056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6715326495144419672198) (lf 954875276826345539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1400987) (lf 109963242962996) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 1130533258372415502) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 9076842997451894620174) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 1107976775717486630) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 8855301925681393827856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 9297978763947629002798) (lf 15503794375) (lf 15503794375)) (node (lf 68727060930667) (lf 1107976778201088038) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017446539126980612) (lf 1134990677303123992) (lf 1153049061244076102) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 7822230218754297856024) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510206993) (lf 7822320312737077985344) (lf 6510206993) (lf 6510206993)) (node (lf 7986913395) (lf 1099005862830047336) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 6715425577628246376478) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154291384394) (lf 1130537656016338952) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1157563658807279808) (lf 8707908112678497615880) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10268893321) (lf 1135030264486920288) (lf 10268893321) (lf 10268893321)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 8707745989688981749780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 9663963152) (lf 1107986671322202160) (lf 1543626759)) (node (lf 11745452171) (lf 8855446040869469945872) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 954858784151945262) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 138005084799024) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789811215) (lf 107212987547678) (lf 1153055660864077932) (lf 43432789811215)) (node (lf 7717969971) (lf 8855301930079440338968) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 918844280381472840) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 1130538762373087342) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235091) (lf 864791194952532022) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 918821190637289502) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 1130504670935449612) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 738667307924226060) (lf 3293449) (lf 3293449))) (node (node (lf 855771350710796430) (lf 9297843639466133225488) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 882790749182656534) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 1153055654958497812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 140753863868464) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 100065759117336) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167947789) (lf 7527172400960118521908) (lf 5167947789) (lf 5167947789)) (node (lf 7449960495) (lf 1130538758749208632) (lf 7449960495) (lf 7449960495))) (node (node (lf 783705509597364358) (lf 13087801408) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 8265096191712208519192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 9298239989218691383372) (lf 14295916741) (lf 14295916741)) (node (lf 7852597305) (lf 7305577260705321746440) (lf 7852597305) (lf 7852597305))) (node (node (lf 10256524826167014998022) (lf 1008913531800387648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 499755) (lf 98967589650476) (lf 499755) (lf 499755)) (node (lf 794719) (lf 140754333827084) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 9076861010750892507148) (lf 3359007) (lf 3359007))) (node (node (lf 532497) (lf 9664315408) (lf 532497) (lf 532497)) (node (lf 140750441906360) (lf 9297969755648862617644) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 1130504672546062372) (lf 7986798663) (lf 7986798663)) (node (lf 3490139) (lf 9076689879462610255894) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p36016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c916526d801a00742f38505085d49ae283816ca4d345543f1526790061e62932c54d0929498e30691350b721a3228ac5150a221572930d1ad101d495e92b879aa4bf0a4c11e525d8cda496e2dc86dea4b31d8492bc7cb0fd210ea8e1c40b08c2470a92ac04f039545be03e916ea4a71b042f385c2a4a3179c28291c48fa710243e9524186624902927c5ff08754936401875ea49706fc1a9c06d013d0d461a8839106a5489601f81312449492602f81d902fd491e2ed862aa31f08348c75241841e4902922c7950ed320b43b45243802200340cf52418bee019411f523f83021e5c91ec8250edd48ee23780a0864301dc222431d86420e2418e515380fa454a63ed23b18fa0ee45f9523b875e0ea41d58bfe8dcf084c024822a8dc7050c0b546758dce16ac37146718cea16a433852398aea1cc42ca47a190561e8291bc5eb046548d6319868ca467029c06752318d821b82917c6950d6d07961c683870b120792916c31f06e9093e1f383e9049d48ae1f2834a902f1f2c40b4223841a00d41398222a453050c0b85227814e03fa912c0a701a5488e384873ca4431b04372521f8cd21ce28dbc3db0776446c16e8385236e20e20a5c1cd0296157290ec1f903d629da90dc3e122c9486620485710ae610c2908c2012421485e42987c9870a1f543e45215866a484e42687bd90661ef2908c1f903d629d2907c5a70d190ffe10083fea41b07fc0fc81eb14d9482e05380d0a41307440685207814e03f27abc119024a04bc7ab5205842e096c01451d980ba4762901c329047d48061f083f4a3ff006c2e151fd8c0610e28fdc6110d1d10e62018438a3f3183c3454ef782323bda8c5c1bf231547de1c6839f050147d6027816ca3e7085430885c2a3e308fc8f7c6910ead47b622891bea3d711b431251e98c2201bc12551c18c2247028f3c2911441297614681029457297451586cf1451297636886d314b9479627f91c4a3c7021c3c4c78923c320dc3ac47ad905a1eb28efc61f047a4776348880ea3af20d43d451bfa37e475c04351dba35a1fba8ecc4030872021c3f0c7e123af20d43ab51d59cbe1be473151d388b6113c69751d184b20aca8e7ce7d05ea37328e6c6cf1b99472e3678ba4a39313d48e3c83f0ff320cc3fc51c5881211ac8e1c045085d4706358868a8d8b170c38586c50ab946fe20191bd8fc210ea8ddc1ed13c146e63028626a36f21243df51b5951612f454351b3879e0fba8d8c83f10631c0c3a7c74f106110662008418886b100c21a51af8f0e46b641a87e0a35715242ad8496a3530ca45d651a7841a088a8d2c1ff03f22b7a8d1c1fb147d4686036809a9f4b06b40d381b31f49467e4e281ed13a14676159868ea337466c68c81a31a29466e0d681a71b5146661da8712a32f181431251958d62178438d8739227a148436f46c38e161b0a8c9c4010b96115420c51918eca1e2a361c6c30ab9463e17a85cd007208928c6c14302d903660f183e90205035606a800f01b1441e1f391068e470ee4327871683c707340f143ff83f207fc56e41758af61c8a0b7c16f002205d21fec213008617a4187823081470ffc1c383fc8143028c00680a0a31701b4050474b809e10aa3a4c00b0e961d223b8c8330ee146262ee8428a30f08541a0824ca30b173411142e985d20e928c1c57709354606170834ca2ff10241098051005145f612c82808ed720dc3b5481f906a207a8bdcda31b4215728bcc5eb00a210b23eec8030fb945de41b87888f1f18248ba474d8e9a1e3a058c1d1016145d62058444a2df102c8b75173a29236328b8c6330d1545be30b8444a2db1854126516b842a093a8b4c143033d05960af81650051459e2dc86e0a2cb096415c516389c614328b0c7db0ecb20b43b2515f87820fea3f6c8490fd9206e416881aa2bb1b0436f515b8ae6125a8acc575078a455e3848722a2ab20dc3ec51538c2e0932003c0070002173c3288419103620b43ed479f907a1e7a8a8c7dd10061e328a7c57b093945361df91248eef1edc4198776a2971f6441b8810a29307340e880fca28f1b441da8714a28b18cc33651438f6e20cc41f51418c1a1a2a423c84710921eca89fc259056918be2d386f68c5b18b42d3862ea27b16cc2dc868aa277169c2d4868aa273160487b51378ea2210a89ac60d0ded44ce302862ca2270edc8895131a1de20e2897c84b225b20ec88d47278b0219ec393512b877e0fd288dc3b3223544a61b990eca24f085c10c83a4a24b0964143512388ee1572890c709078e19a4392511f80d6027400780fca23b01cc07e47558eaa1ee419a511b8ade1b4438a4775907a1dd2886d10d07dd052e0a581e28f6b20f43da5119881a103c2ae511785ba0c0288ac0cd044e0a22889c56f0c8e1c5a888c2e1221f09641e183a4a21b20ec3e7510b83f607fc4e951098ade1c52883c1cd0316078a882c5db0c491f4e2f3842e8d271e1c348c8350f21040e34885b10d250406080801702051d4e3a987d28f4f1d4c3d351038cfa1bbc39448078cf6160437787268e8f1d1c40385a4a2031cb487fc2a321fb213c3d2c82b0f4943ee33e90f98b0a1cb287bc67b0e591e8e42487a2a1eb050c01450f3839a079241dc83d10751dfe424877ea1e321443c1c8050f0543be4248846a1db0ef41fa50eb87860a0a874c84710921f323a8c7510ef5) (ReplayFast.packedGroup 6 0x495a8cad027203e465481151dda5e61aac8ee53618c661ffa0b0c16102994c6601b9318a6bf174c20d535d8a0e10ba9adc04526b31774216535783522a1a9aac54d0b294d4e1489184a6a3046c922534f80de027a9a6c6070c554d2e0f78bc6a6930f8c0ef53478d6618929a2c06f01394ace30392b2a6870854308929d00520b9c0a64ce189e633829a0c59708314af601b85f5257a4c6299fc7f30fb54cf62c481e0a677142c3e953399c0a381c2ae533788fe106299ac4190b2e10e2999c5d90d5e18a2998d14b264547768ee9322a65f4c8c2e5803b10224cb68aa841aa65707b48eb5329a63e47f2993c5f508714bce03092f2a64b17dc11e53238b96187a990c5f50d5610e498fd1db09b549160308291047a491407550358d561a8c81a531da4ce49fa98dc4a7052202943019184a63311fc8c94849909247f2973c5e308594b76929862ca4e71acc3165257a62e180c1488848a4a71cdc051524f909620ec88951ed8b1243ca8efc60522e13e4625384a51f2146160749245047921263f4879b047920f6308824a906f2b740f68a74906b01a493b48338c0247b2416c06b22e920ae2fb91de904b171c973424f839a093a406c5fb24e5202e0349256900b015c97948038d3a4b72400c05b24f11ffe20492528fab01a492747cb841a4612110c20d0441087e106821e844b083411244158802105220bc401082d1076200841c8483083c1204239841e08e211ec20f047908ee107823a886f100c21b443d880610f23bec7d50ef91f1640287c48ec31f2c3b047e790061f9a3f5c82b0fd51ede41987b68f8720f43e14745907a1d123fdc8490ff51ee642487b88f0b20943c247f3905a1fca3b1c8370ec5002e41a800a8b4b20342d247fd9016169229fc8010a7d1fee3fd853e8f8b1ffc29f47c38ffa14fa1c2c7c307091f063e283848e8b1f041c2400b8e8a002a92ec71b0bc2497298bc60300d24c562538438a58b018c962523b839248ea93fc06924fd0c862058320a46f084c91b42238ba2088a8fec06923f905d638481748e9710243a5531387c244aa8c4c409231105360e7814c8d931c2c3644263842e098a125c2150495092610a824888f3103423c4233842608ca118c213046108b6109822c845f084c1174247842a091a215c409085510c620484308c771c3431d47218e121c8238fc7090e3d0bae10c82ea8457084c11541e1839a07820f3c1cd03cd077e0e681de8e4b1c24392510987764422216c409085910a62048428a2db01e48b6527d80f249f28bcc40922f144862bd91209f1b018c0348f8ca6230ddc1de8378a61f0614014428b8b321a12142c28507160a2a986c46122e94c2e232930980e24a963079174a45b18cc33551e987220e1c91651118bc64a923e3c3e522211dee3bd8385100a1f1a126c06f042a47a430882ab055a0932983c2ed02e14c160379294a6070764532479b8f961e6a126c24d26030cdc1d251df841e0a4c35091dea5ff477430f52fd808a11ac92552fb815e03fa8dec403237a203a8b6c215069245b2127c215049e077a930d2610c3d4be61a18378a52b085494a47f7907a1fda20dc401083508fe107823ea4e7083c962829d24e54bde0848086a51717849455153842a454a92fc20f24bd4bd68b78350a2a70d048a952f38bee49e2978c5cb0be21a8430f52958c2a4a52977c5f508754bb6027918ca5d704a404348178ec2205c30f52e9902e1d82973c6a70c3d4b962848ae90a6a1cc433a52d183864b42971d1ef01051d7e3af82d510061ec2970c609088e45d2410c1a701051406280855c90131694410883710114b7e3048445881601c42224819906e20623b3c8350ecd208e4168822a5bb09bc2e7848325614b6e0d68082a47f01740d28141247d4b663c882d4a5af041496ac28d05a948fe198923f24fd475e10791d6a5a70714968c041013d209e342879b0f96209a3dfc5dd0f7d4b3e1378483017d05f6004817ca4f70fb416b47bf8a0e49ea3b7c8490f7e0e123aec76f104a1d72966c20f02260a4404591ef04714b2e1e1831ea4f3083c93c52c98252022a963c5d90c661abc33752c58bf612ac21c52578806495a961c40b0c12119c22252c1842a454a0dbc1b7013d4afe1df8280a57b100c3eb91bd906a46f2217c409085d4aee21c92b981d21da43f252578c06495a8ebc23d05ae1e468eb8790a56f0e2c1595257864e495a95ac60b256711b494c476d906a1db2952c40900964a92046c20f01194ac63188650a55f05040c052ad8b6a4aae2db802886730ce41d252a9851a03fa927c4030662493c93f9267a4ce1f9a953c40b0bb2012c22f92a5892210b2951c48f0912157292bd25724fd4a863579234a53f20dc40485a4a53b0854126529b8c12117c94cc5dd0c554a5e0d38084a407083c02d808d8c02480a045c08b0002023294ac34304994a4e200803308354a4635786050d1d4a3e3579170a4f7102493d528d8d5e1a3a92dd25b0cd54a2e360871b0dbd478613083a48fb347843ec5289841e1804198823ea50f1824942c40b08c6111293dc04f24f54a0e16b92818d2e189a93fc20f0c0608fa93ec60b230d10ee201843aa4f711a421751f1841e06ac19391f1011549e6148823ca4ef100c301843aa4eb0a34082525988064962939c7e724ce08f2938c047231949be201924ea45b)) (q (ReplayFast.packedGroup 6 0x135c23d845d22f14f9e2f5850b062a10c40658232a4c3093c7a6805d21b203ac86885f124c2012c85785cb27ce46f430f53e781d643449e790d8a7cb1adc52b53e38a0e1d2a9efc61f279f1a8483b5399810e04a483b5261849e3d3402e90d901d643442f8869f094a19e4930812b087217142e585c9005e1f9485790dd1fae1fcc28584d708f610c2930c24f1e9a436407590d10be2129409591d88cf317c434f84a524c103ae1278f4d20ee04a433c90c1248a436433c90c120ee03ac424905281d74f7c85790d90cf243042fd824f1e9a03ac76a8ed300ea4e6481d8031279d4e660289398a7c3013c99d53dfa1b219e486085fb049e3d3401993cea5070fb4941539b80b24e6a9abc26b05a94d460a1900ca4bf17f492f467981d601dc94340eba0ee43641278f4d1f420a540898679212a4d44348876726ae414c93e900d095203aa9a8c679212a4f741278f4d20ee044c02b8757010e020c92290c1049e3d3428c9350a7bb093c7a6802b006200bc81d8fd727b7177c9eac30d046119e61278f4d0cf200cc01790af0f7e3f5a33cc24f1e9a41dc08990d900ae4f643ab91ad27aa19e486053d5a48a4b129abc5fd100149ee17b93d48cf341dc86c8295049e3d34089805727b21d5c3ad87ad24f6118c348867924f24d5c82953d9849e3d340438083035606c48068fd70a321efc860844d215d4f5e03d878ea787175c20c41098bfa00b408493c2a7ab175411253378bae4cda9e9c5fb27a300b409093cf894a47629e6c2e1069d4f2e3048320a793111c31653c78bba11a431553c58bfa016c08a93c3853a4ed604391ef04794ece30484630c554e8e1278f4d034a4e6e28c900ca6af01f43c75351834e4032990c45f08594c2e30b824a8fc317ec02e802d094a04843f08438a48b093c2288f4ca44f093c0d38f4c8fc31f84042427b861209ea127d30b244e4304038803f049e42540e48465013d489e985803f049e42540e492270bea180c868905308de4d3a913d30b007e093c84a81c920ee489c868846f2476041c098809f24963e84037900d094e07649229052a44f41dc9da922700de01ac8298fa125e61a44407931aa44f4c2c01f824f212a072404f93b5261641dc223846b215e4c6c9d9880f20a61a440349257047a3e841468131244d4c6e355844f0c3d4c2e7bf824f212a072483b931b2616027c223846508d611bc86090af21a21aac2fa9330a6173dfc83b8045008642bc81d828504d64c2a98dd077024e0154038806f00d64304829931b1f414c2e23f8499170946860df91a0a5cb112492b424fa7864b94237939b1f424c84985835720ee3b547698139007e492c806935703b2023c0e293511fae414c9d1860b049e40ec92382f5063a2c3a9e1d2e508de4e6c7d0932120ee046c4ff539ba5ca11bc035939b007e04c404e539b80d64b9423792d327363dfa9e0c043013949869308438a76f10648a5861ea5cb434437f90dd24a242bc83b930b0d5611549919331101e3dfc972846521824ecc82991dd1f424aa60358131014e4aa29d9c45520ee1aac9988f7f007e4c8c40791ad00de4ecc21c806700c640347d081bf02620262972d0770dfe437492890af2616115435593311efe00fc99188130f5a4b9481d85e9276e414c037809d045e041c13283ed05b14ede83b86ff21ba4944857930b08aa1aac9988f7f007e4c8c407869123ba4edc7d0900d277f01ac09881bf01354b9698590770dfe437492890af08aa1aac991881122ee43849da918f007a08947eb82ed06d20714972530ba77e43442f885f521b24c2c86053bf88de4efc82986030bfa430498490d8a77f11bc2f7859706ae3b54769806f256a4e8c85792d3248e40ec01e8fd7063a43749dd82f509e62e7c3c68ba50fba10742618521174d4ef601a826b234d4d1e9a390e0a77700ec17a8224a77311bc021924aa76f0194193823ea76b172c2e490af24a243729d9c06f094a129c86c883d1f414ec62f48230a75f0b841f2834ea75b169c8ba53ab878644929d4c0cb0931061e0c3814ca74f0fb45db53a580da06f404f53a3808601bc9cc53a18bbe08ba9c5d1771022187a990c4a7271505f6253932080bf017c3b3876d02fa03929cfc7df0e9a08929cec061052217dc8eb427b84f608aa9a3c605268d4e6e0e98fd6a733182c2ef929d049608c43e3822ea72f17ac1185395877e0fd41c98286a727485c39453918b1607829c7c5eb045d4e36021822aa7174b7c86052c380e24b0a9c4c6ff21b94e1e01e85cd0c3e20448aa91770832469c23d826524494c1e01e841b044a13ac98351dd8bee477224fc44708ba42bc34f9322893312642a2849e9093180c0348293094a2122954c60300d21a44954823ca70b0abc308916a907b0abc41e5331a6624c62281c5f51022203c8aa91ad232612d421c45018a0614029c1c06708754e061b883f487ef0f7c1fb5335806e11fc99a537f8f421f0299ac4d70fe21fbc8aa91ad26694ae603192c5052a4ae29bec6ab0d3e40829bdc2e1062d4de630a824aa6ef09842e15375829a00a29b9c2950d094dc614a8a208c7316c433540a98c7202a413140eb80be03aa9b7c3e307f54db699f9318a2c3173c052803704de02fc8b08418a6d7181494740eb83b203aa9b4c47d23254d9e8fe91db09a94d962ec8626a6c717148dc525780c2) (q (ReplayFast.packedGroup 6 0xa1413581371391142e2858047215e4c1e2eb9306a7f7162c87953f5a7de434402f93f501d54fe69f790d100be4fe485785dd237203aa9fcc1a127de434402f824f1e9a3e8483b811300ae03ac01993f921ba174c9fd909527ea40ec041875922ee089417d81c71fad4fee1278f4d006603ac9ec875922ee49ec9fb53f9a7de434402f93f301d5142e023850b02e54c561278f4d0062044c02b80830eb245dc93d90dd0bb61d5c8d682250b2e175c8578625049e3d3402b844708be4c5486053f7a0764fd62ef91b8a7e7176c8dc53f181d61b4c8dc85db21b94fbe7d0805f049e3d3483b81130276461e3558a048dc701e48c34313809a0c4c37153ed803205aa9f4c04d0bd20c5411853df95f612c4582535d809610aa86cc45d26b93b562e693bc8b4717ac028843085570f7c894405f9f4241dc075805f21a2092635990e080bf1a5c1278f4d022603ac308805700be0aac125828d049240ec01885cd279e43048ba8447010e1d643ad91770f5a08941b382d68493093c7a68249009201440268f7f215e3f5c22c81b101160d1e3ac8279a2aa4c62124c0eb0c22092c156828d253a0d5c34b824f1e9a09e41c4834f0366093c7a6824927d10aae1278f4d00ae01f403c90c1201a114c2fa81ab011609ee3ab91ad262909e634b80eb0c22093c7a68ed51da60a3415682ab074a09e40d5900d00f20d1c94e4279849e3d3407586110492430403e92c122ea0b84223822b27be022a124c4530bea022c3ad924d0f5a205416a861f04ca1714117405f849e3d3434b811301d6184402b8ed51da6425402f824925824a7415682ab2182006400693cf207643641d2830705d616ac118405fa12a093c7a68697022603ac30880571daa3b4c1918341067a0cdc8068279051a0aac12183a500be00ac13d903b009201440268f7f215e3f5c052840108b2172c0a080870eb249343a488150b46187a13dc02b049e3d342e693cf218245d422380870eb21d5c3ad91770eda1eb49de822505ae3dfc17683eb008e0dec7eb81a1255d017e84a824f1e9a044c02b90d9218245d4223827b207600c42e680870eb21d5c3ad91770f5a089416b82ed07d60dec0d081d900bd09ee1278f4d022609ec1848f7f045649849efc2650ebd4f463d682d4a1b3093c7a68057279e40ec13d90d91efd4f3e2fa8453279d09e619b833d01d618441278f4d00ae092c00b800d00fa430422985f504f240ec9e7c031093f17349a842799daa3b4c24f90d91efe09ec13c50d98bea093c7a68453005a129c8ec449f845608bc18485a904c60e920c1c5b90b521b92075d0d901d6434409f8f7f0306127c81d907725ef17342f886a127164ef2930c02d00ae4bda24fd0d901d643449e79261249a20540c1813f1efe436407590d10be2093c7a693230c3e42bc2e285c900a243749e885052182127c2175261a4c240341278f4d27be01749f4c51921814f7e0c1824f1e9a04fc7bf802d2733047404352618306093c7a6813f1efe00b402c939924c240ec1278f4d00b2060c09f8f7f21b203ac86885f10eb249348aa881527a24dcc98c90c10b8a172485790dd00a2127c282842ea73701442175399834e02229b9c02d0be2048434f9351902e021a930c24f1e9a04fc7bf811d01d643442e6824f1e9a01640c1813f1efe00b4043875922ee4ef483b4183849e3d34075845b21a105fe289850f0ab904fe07590d1049e3d3422d813e828b11ec20c413f81d6434409f903b0b9a43642f8817f028a493440a93de82ff4984860824f27363d320a2c145049e4e647a6413f828a093c7a6813f1f42015c0bf8111010d05fe09f8fa121b203ac86885f10eae493440f881520ee1a8430f859909524dca09fc1831fae0124109814524c24304205824f1e9a029c03b8029027e4d4490381d727ce4fa404487570eda064c0bf900ca7d3093c7a68059032640329f3c24f035a3d329a8c04924c24304205821300ee029c0148183049e3d34083907727ce016402d900d26a2414a9f3d0d901d6434434f85f1049e3d347eb81ad0116493440a9323215e1d5c348925f27d14d460ca92c083070124109814524c2430420590d901d643442f8824f1e9a4d447d080a700ee00a40a1900d00b24fac043924d102a060c34f93230c3e42bc2e493e721b9060e1278f4d00924984860840b04264d447d08077014e00a40a1900d00b205149f580870eae1db4348813f01d6434490380ff03ae0a34992818320a64f9619192c0a6a301240a29077049e3d3402b90d901d643442f886a1052a044c043875b249a1eb440a82d52646187c13290af0b9248dc18a90dc828b03ac86890d90d3e4d440a293e527d7093c0958f4c828b4d4493090c121b212a47d080a700ee03fc14693eb049e3d340178fd7006642bc018903b24c243042f590d909523e84053807722fe05149a880ff240e0fa407590d10d3e00ac2f88ed51da6187c2e490dd0a160c5433a8233078e09e613c83a4a7d7093c7a68033215e000407590d1101e1a4499293e9a0a6185c22e9174a6a3436407590d124c243041278f4d006642bc018903b0d3e00bc7eb802b0be2041c9f390dd0b924fa430f84a9102a3e8492680a700ee022c8bf81a726a14fa607590d10056093c7a68031207600cc857802f1fae4f9c86e85c9020e498486090d90be21a7c30f88130fe6) (ReplayFast.packedGroup 6 0x8aa410c3dd03b61cac0bb86e9069d205e3278f809017177c11647c1985602f467947a787be0dc41fc47898bae4ef23b5c5df0ed3010c117453f8bb61774856450b80ae044c04144f183624eec3c4808a89df01cc87a44a38c0608f2250d3bd023e478a189c07527090a6e2e680310eb21d5c8bb86910f96089499283b104a603aa12bc031023e478c76a424f8b16078a124c11d011503ae2fb805b264a03ac11f4009801241da075c2dd07a6034e15187a50f81002612b824f1e9a03ac004805f20a6016c069903b00624fac043924d102a1d648bb91550536039c15690d108be42bc2eb841b044a09249f842ad8bee1734355861e8537430407590770012017c8298603049e3d3402d825701a640ec018812d237d095e00480eb088e039c92290c081cf01dc95240d381d6093c7a680e701a6111c95284512181034e07380eb0012017c82980d321824a9412b8fd708c643442958523049e3d3428c900d0bee016c9f591f1212a0c340b7425781ce034c86080eb0c1e4a9412b90af0536434487086b30bbe189a14dc24f1e9a00bc075800900be414c02d85f70b9614642958527201a069404491b5102d095e07380d3218203ac22e92a4822304f44fe40d381d6044486885df01a5050e279935e8223093c7a680eb0012017c829805b0222050c12b8fd7009a4fa418690dd046217242f590af006602243ac91550836071c3698a7c84af0444075800900be414c301824f1e9a016c12b4143822203ac004805f20a6180c1278f4d00b642540a18fd704af00bc92c808882b746b421d4143a7d24e22088c24f1e9a04440d990948223093c7a68111061a06b47eb41118342489c806811127ce3f5a088c0e7042600240268143062608c411585ad00524814053828681cf093c7a6800900e640340d3800900e601dc860824f1e9a039c8688453022203ac02f90530c06403402d829b061a3f5c01780890eae1a4411e814124fe0f4c1278f4d08a6016c1868fd7005e02243ab91ad23fa128c3ac876b061e4374176815b09de095a14dc24f1e9a002403b90c101ce4344229800d01d6017c829805b046217142f585e9215e11c486e8033173e02243ac86d32659095e1278f4d08a6180c201805b041e002406d80eb0cee0bb4186830f1fae437401785c901121d643ab924d0ed61d2434891ad102a056c11e91fd263613c412b84a105461e9c29f411181d6002402f9053201a202c84a40e78bbe03ac069c2492371017e03a883c8013044415681c70012093c7a68fa100ae039c85780332746021c3ab869100be414c9a381110012093c7a68fa100ae039c85780332746021c3ac917722aa0ab402f90530b2e17dc20c90d108f64c0c81d91a704ca41dc9de8f7f008e4c1c00f813b01a5044684a8009049e3d347d0805700be414c0d9829b201a0c9c088429b8012093c7a68fa100ae039c85780332746021c3ab869100be414c28c90c10c064d1a088d2cd20ed00267d0824f1e9a04441278f4d01ce42bc22690c10a32403402f90531f42015c14d87570ece1db40d381d924920024072829120ed0a6e07390af049e3d3422690c10a3240340198fa100ae2082073c2ad00be414c1278f4d1f42015c99d87bf21a2039c81d803103e2142c98a41f18b9a00c42fb80570eb21d5c8bb86910f9608944029325047e0b741d8829705361dbc3ce827681cf017c82982ad009e1efc86885f70a0e093c7a68fa100ae17ac2d190d9085e11ec8608447262e129c08a87e50fd247649b387690ec2000c07381f101154cee9ec90d1055a013c9ee933b21ba172402f90530bee093c7a68fa10a0e10bc2f5903b27ea1e4c9ed53f5849e3d34016917724f6089484a93f385da4fbe0e3816ea7bb017c829824f1e9a4f6486885f71f42111c93087570d224f6e4009076a7b31efc15653c9809208ba9a3d27920ed0ab67eb82ad21a24d1c83b53a38a163e82934d26923f94e6e2f5939aa68f017c829824f1e9a00bc7d0805702264bcc3cc924d262b116c04342ad849e3d34017805f20a63e8402b82ad274643043019077022649e43cc924d08a2021a156c24f1e9a00bc7d08057055a044404142ad80be414c1278f4d055a40ec0178fa100ae1d5c3489077022649e498a860321ba43042ed80eb08c64d1a156c2ad20ed142e12781111e990ab62ef80eb0c0a093c7a6802f00be414c7d0805702260ab49d190c10c0620043158799088e493404342ad9f42017c829824f1e9a044c2ef802f00ae020c3ab869124f2180c9d990c080bf093c7a68fa100ae03ac83b811300be4fbc868850b212a4f7493e93f3201a43741568fd7034a4fdc98ac5d505f6020c3c48224855b4fbc868850b212a4c0c156903aa60701349ed42ada7de4344285909527ba017c1278f4d1f4241dc0898057055a1e3492693c9010d0ab6075805f27de4344285909527e643742ea927d201a4f741278f4d234e069c9fc805f20ee03ac54682c114f60ab49f790d10a16425493e900d27f23e840ef93028a174fe49f790d100be093c7a68fa120ee044c075861100ae4fd481d803127b21d648bb927b21ba142c80681ab262a0bb417a8fd70a1205ba285c24f1e9a06cc9f790d1049e3d3483b93f5207600c47d0805702264f643ac917724f643742ed915527f2017c0758611262a0bb417a8fd702861894223850b1efe)))) (q (q (ReplayFast.packedGroup 6 0xac2ad85510a92155ca4d8d511c22047c34e935105aa1eac3d88819249a200c700804f1b5637f41248083088e0174a624dfd839e07340d081b1034a37f46e98341033d2fae5f594b5071a0e7c143949d296e526ca6054c586424ce29a8c5ef0c2e182c7028e0900ba171c2299350a9874ba404354c183a207345be8295020a3612a5ad4b5071a0e7c143949d17d652dca4d869d04461e2c40d87ad297e200c0e881cd298204146c854c1a93a013c0e881cd020a074c6c054b5871a0e7c143949d17d652dca4d94b4a55f01640d292aea96b0e341cf828703a20734a5a8b7ca97f0a5408682d4a96f526ca5b54bd808a52f2a5bcd710ab61524a5b8dc7009e52f624e8e8f2977120c5c254b783a635c2a4bc10522f52faea4e804d17d635c40e98dc6a6e7182c1254beb8a92156c0e881cf22fe1274a4e8043071a0e7c14386310d3a2fac6b08d0d0b9e52dc6aa824b0bde182ca4b8d6897d709bc9b9848317d61a0c60f537384de34a4a5d8e270496185c3058e831d0e017422985c726e552ee1498b7ca9730a4c2fe805b05aa1e4411e54b783a2073414985fd00b608f43ca88230d0a04142548d48a96b0a540828d48a93752d4a4d8d6ca96b09ac1378e0ca96752cc14a82911c6d52ce2ad85510a92155c6c494b1852645eaa57c1d1039a0412a56c1051b1952761c6839f050e156c2a4949d1caa3564a56849b1bf209cc24094a6a95b0e341cf8287294552a671382911b21528e0e781d129515276a4e838d073e0a1c0e781d1294609b413794a91aa152ae0e881cd020a45241468107276947be8f78086a94752741c6839f050e156c2a494a3093a527ca5354a9845e084c2d68028a94f073c0e88929125600a2a52c1cf03a223c44798028a9470e341cf8287039e074420488f1005152761c6839f050e073c0e88d6d293a00a41098e0d04d623c2a4ec38d073e0a1ca4e8e331ada07440e6840908163a2c75180370c0601a4a528e0d04d6175c8d394a30f0d52962d6822ea9471a4493c94a1847a49d46ce549d8ab6073c2a481d1042a00a420485ad093a52746b694a1045e3832a50c4091d1609ac23f892aa93b15242ad8409093a5284a4e538ba7161f2aa50c5490ab6102424e826d1256527e240847d1ac152762d6949d04de1204495549d845e3542a4dc26d1aa152660839148a92f07440e7917f1ac200ac021804d1a1a352c22c932f0c3e13cc40a8d75249a17a4a4b81b129263572a4bc1d1039a022c285810701fa3522a4ac72f065e0a7aa49c30f0459197634491748cab195432e85c2a923085c10a82b2a91f064c0cc80288f8715fc2b187c2a91b147c271853484670c54119548b84be0ae2a3fc409081a1252070c25301c251faa44c3e70b16066c0f154878b66169c372548587ce062c0ef54838b1606340f054818b1606340f1547f857e51f61ed8683220151ee1f3819703bd51e60f789e6a8ef08044365475910e07dc45b4f238892115c79154418c6a11e2878c3dd21e1450e1d582bd28e90c168a1830486070b74a208847060508ce2f48232857712c465e42b785760e4c15b547584a609da276c7fb09da1212a39c6610929517e2ba945ea8e31a0c87f872ea8df19dc11a83e1056951b62b09146a8d713a40a6546987821cd43d351578782455aa33c3c128cb1cd41fd546380ea091a87cc3dd21f143ee39c80a287b30f6487d54618bca08baa1ec3e122511df61db90e10daa1df4422943ca8bf1cd48ab545d8ad61c5aa2dc6ef05ba485c3955169868201e48b454598e6e50daa2bd1b12211515638193030e55514e39790f1a1e2076aa28c5e50459513e3de8384a89b1ba40c7834ea89750f4a24d13703a9511e306868ca88b1ccc051544386e6028aa20c57f23e150fe12982c104ed50f6327856b0e3150ee87791388e4715ac39154398706099c17f54378b0e1652a1ac3d107dd195e32f86570b8550ce049813ca8631b2c884542f87a21caa9c0c3df270150b69a58b14a85715fc91354298dde1c0a9fec3c727f950960639424a1ef160c1ee90f6a84f19f43965425818200a22a6c54d0935508e3bf81daa843178c217510da21a1c52a0fc585244d42be2b38703215e1c52a0ec5530935506e16e9411876a50429fec57527f95066272814ca82f090c07982b2a7fb1cc49fe54159072451aa09c2810bca08c2a08c3010f6e20fc38a540f877615bc31e8716a8030efc952534ba69614a4a00540d811e0412a05d12902ce0e4418d540987761c5aa03c1670635501603a8028a8071b3c3688c80a80307a4541428f851e0cca9ffc06b02094ff63319156a7f31bbc9839226a7ef0d8c37792270d9e4c1a9fac66527e3032c14353eb8ace451a9f3c3110ce94f762c49106a7b70f0495250d187d243429ecc6830e594ef60ac8fdea747212c41d9146a71302cc0ea53858dde1b3c2c083d70e5644c4884535f8ace1b3c38a53478d9e442299dc6ef21c94cb658081e916e54c1e38193038e9e2132966c7c510a14a961f083faa4930f8415c52458b02489e1eb91f18dde1caa8dac269060543d616e876ea1c30ec42b280bd21bb05640ea50d181ea47b2860c0f5057142be3a7883ea15b010c04f509583d22d9283bc5e90459414e41f874f0e0d40ee54681e9163d40360f48b089faf11e42ae4fa187be3dfe1b690ec9e9b142433a483d809a) (ReplayFast.packedGroup 6 0x141428b8e5d0df2398214dc007068e39440e881cf29b200a42d785bd071a0e7c1098281042a38842fb94db0c3a394434f82131bf208547108d59006a5374691812100b62184043813701b60a6aa6ec1cd08d650b2a6dcd590ab61524724849708aa4cc434b866ea9b335642ad85490812392424b94d588fe2422314c1ef09b90d1e6ac855b039e15240e88629068e00a4204840b1c92393424b847f0892263c2378d23024204f443a4347871a0e7c10982810b7a085400385d91ab2156c1ca8549068e392424b847f0cde1abc72c82b5128a1a0c4cc43478f7e0d1aa56c8e503da25f2956c0690c06056a62cc1cf03a24ab2111c5d90446189a314d4ad1a4618a47248d59000e0e7c1ca91ab024211fc22b94d508c6393402e94d70c0a182ca698e591c420ad46c684a5053a3162a6bc5d929ae4dac72c54d7894a4a0499a54d5a95a348c3148e49000e115c6ac847f024246ac2ec8a43026e18aca69c39f072a07440e686050c160ad408254bb8b6219caa56d4c51ab145a66ed91691c415276223846327a6393291fc00717ef17643154629800e17640288045009e11a43148db31a460e7c1ca81d1039a17bc302860b0c12181c72c8e21056a3934730805b247e376c5fb81c124860c8c93f87990fce10f425594ac97ef39847108db31bf20e341ca839b1c8a0c5c1a682f517370ca45cd46298c52088e35a8e64800f52740038e551ab252ec72480511bf209cc0228d230056088c3c5878d0eca49345fb8e510902048422d80bf000a021a5fbc051009e11a46ac8e551bf209cc6d9838d073e0a1c2ad85490736126c8c484810a0a397418f82fb17ed52ee0038d591caa5274a5d82731bf201341a354bb8a92156c208849d000e356472a838d073e0a1ca5d54c580820d1e0e98db2800f52740038d6d068e524c69a54a1824e11fc509549380824a0e0e98dc29bdb0734a16450b83a20734073809501f90d1e003838d073e0a1ca4e850b1d1635b40158ded1c1a01349418eb708b20d1ca4d94931d95526ea5782af298a38caa49c6a125b717c49984347800e0e341cf8287293a142c745802b1ada37b4706804d25063adc22c8d9d068e4982941ce8b2506111c226878f1d454a0e7458ded1c1a177c6e1811f25b61d643ab875b22aa1a443d681431d9e526ca688ea3294238cc305824b29260a349418e74a94307440e6860310025282a68c5df2765526e02e80591d4614646f452db823e531c0438de900ba533a6f6c11f0f121e3492692db1d6e37b4751805d089a021a96dc7890f1a493408f845924c2021c97b8d9d00b63b2ca5782af1c6537b63c4878d0fba4b8499b450b9ada00ac0288045009e526c7068d351b86047c2858ded25b5533e28c8ea2a5b700aca638de90a323a8c02e92daa98f01640d280829bdb1d648bb91a70b8a1754767855b0a92141424d84288a17011469a811f00a23834015850b0eb245dc76a84691d6d142e223808700ba11747514249814a043405f4007871a0e7c143949d000e142c124826f0ab615246f6849b0902049ca5e52cf889234b26f6c249008a01046f6928583a636da6f6c5490ab6011424e92ce849300ac6868045008601046b0949b1aa237b46b48605049211bc92342499a9635446b0838d0a920e6c2ab8d75063e14341244ded8f961e343ee93688a175274a638ded1aca4a146b4850b0d4e00ac0e781d122fe358422c85c726d24554408861f0be6145c6bc5285800e531c6f68d650c1e4a12285d4c7025a1aa4a4e802b293635442e894cf0f161e343d6924d05b20b5414694af1a9207ec2854deda98e001ca4e94d11a921144015811300ba021c3ac915522ee37b46a885d1299d37b601581cf03a245fc6f654d180561144a6654cfa936469c6a854cd80ba07440e68105055e3554a65c6032955532674394c51c4d531e240855b0a92126c08f826f01020e341cf82872979531602d85f729555306223845b01ce3a7aa5ec13d142552de3ec8086a93f07440e69351855e04128b0c48322c139e60e98dbe903b20743ee841897d7155c28f4a99965207a454c424989e60bec5fd4007873e0e545f582b9051a52741c6828703a207340038e790056092434e93511a1a01140218d61293635442e782d5234e52668bb87aaa6a31a7413782d50f5620648bb880304464d4402880451a354d4669480431c0109262ad85491ae234e413794bc800f0e7c1ca8beb056a0ae4146949d0056001ca4d82490ba2469c3c587ad26a21aa416a5351873e0e54a4c82b8800f0e7c1ca8beb056a0ae4a4e838d050e156c0e7854903a207348bf849d000e39e608380fc800f01340e881cf22fe0a3401581cd000e4d4434e8e79293e09bc16a87ab0f6220649268803010636dc0d081a50362377c73494b58682490aa4fcd61089a52da73cc69d03a2073c8bf80870eb21d6c8aa87ad1cf14d466b88e8f259f09bca5d400783a2073c8bf800526a2001c04587590eb645543b187ad293e35c49678e8ea93f1a7473cc2d504de37b66b085cf293e1062003c05900ba07440e7917f039a06846f68007033e39e41a08dbb036239b273cc0590a32001e34e86311a9e377c1378483000d37b602c805d1b8e3a9c6f681b122a639e29a8c05d088e52dca5a93511d4d52de22393511ac952d634e826f05aa1eac40c88031d064d4630b83208493)) (q (ReplayFast.packedGroup 6 0x84c8bf849708e23a1c4c5898f016a00a40268dbf082e1d640434417a2aa1d240a884168b3735a46988e9f025a060402e8451005a156c0e7854903a2166c704821322fe125c2388e87182e263c014804d044e36fc63f815302b202143ec84168b37060402e8451005a07440e693d3010e128475d87590b2e1d8c1248d99295604141578e2e83030174228802d039e07440e6847f1d0e45fc704826b010e12843ad85970f5a476425384b325ae36620a0c0b70b364a1c0a08d6903a2073c20582150052013c73c414180a602dc9438d31025a35a40e881cf0816166c10a802900563a1c22b93371c1201346df85191bca4f9402c8141034a02143ab876d03014cde22b9336a9f353d431354f7850219c2a7ac6b51a894d5e70086a326ad53ce22b8e26a5c7016c971925ea9e3115c747459ba50e166aa77c5191bad4cde3c49151266d166e21980b700a60e7c0e7838d03a235a46988e2f005a047c02d94ef1d76166c743917f0502382413589f1026e530425085972955166e02d811f005a11fc22b80870eb21d5c8aa86910832165c400823d0b363662a77c05b023e00b40e781d10d460a4c92f87950f321eb492682d5010e09ac22b8e0922fe3a1aa76cd551c6e38aca628d88a9d70ad4a5754e9805a00cc6b054e78c16189aa72cc1103de2c9a8b3d1670cd9538e2fd91d8a323464405f54c9806200b46a85399809a08ca36bc69110023662364cd2d089634a205bc007273218cc05b844700a60e7c0e7838d0736155c0e894c30812178c8bf82812992343468d826b006a3b5422781270f1634b43b2860f01ce344409b85170492218c23d85c3085219cc36b86c8a993116c05b5399816e073c0e8939922fe530e22d84551a514e6605b805303a2073422d8d0d1a72346c350826b1daa049c3c587ad297e0b54688828d027a03ea9a8c759010545a6238942c8b370a34a5740b780a64e6409686ab016e04f4502425781ce04da05bc0532732001c0e881cd0d2e04b48b4802d016e166c12b85f500ba4f3c8ec84a5094e38446c294ab020a0abc6fa42578ab615442a485572672095c97b805b00ae3a9c715805f1b29374e74193cf1c01166e016812d0c36156c0e7854903a207348bf849708e209e474185f523b24f4c2538e8f1b224d44a64427988fe2f0205bc00700a64e648b4812d0d2e0734a6194e3016e38442f893311c021174a1640b78c36001c029939922d2538c35d8697025a530c205802d0ab6073c2a481d1042645fc0148497009a09e47478db70be2374c30f859b0b3a172474985191bbe069402c94c702821d643a494e5016e2a12a72c0070e3607440e7917f00a64e6409685171d2e1bf4734830f0cea04f429889fa9ba700b4408881522aa4934a6385191ba509e676e827910213b7697893230be6145c76e54e38d2e04b4a6181cf03a21ac4a71875922aa38748bf93191d35374e0e781d11ba645fc98c8ddea9c700b4930808700b6016428c8dd7293e360aa61c26b1daa095c3c5805700b21eb416a828d0a3252bc6c15169825a1a5ca6194e31aa2173401894e5249a205430f85f30a2e45a2a72c08700b25392a71d4c30816073c0e882130bca45fc0148d61005601346a594e3298e539628c8d4ea9c71d649269155102a050c97893231aea35c42f985f70c6635e46aa86c123e5530e0e781d11aca53842fa805d22fe358401994c3264553866a88d65279f01749e754db80d220aaa62c0a5021a4ae625592b8a7334e646948d0d00a61aac99885f30bea350428b8d2ca73334340298007073e073c1c681d122fe0a0468d826b25ee34e4319939927e71ac46a253998bc610240e781d10cde1aac60e89392443108401451699af2386412b92f700b6015c76e8e3f293e3692722ce450c22183471f4e459dba185471b434780ba10ea138c63323e505961a186f680a70d1c72882711ab2014ca62845b1a45014e1a38e5104e239940158d590ab615240298045008601047248df91b66125c98c847f0fbe1d34112918f1c8a07240a98a8480a70d1c72882711cca05940158d59000e348c8b4939929b6014c7224e658b96173472480511bf1014e3ac917722aa00ac7328e6129be48847248053009a36cc0a18e5d0d820c3c3724053805637e402993f3044948860158051009e37e46d9822505da0bec9108e5ca9bf45dc8aa802b09d6106c72480511bf2537c1124e65a49a20543ac9155005617cc30f86970df2397473294e109d6141420d8e48a9c31c6c1cf838d24ba19d4a6ec2270501536e3ac917722aa00aca6d8e490b96106c27594dd0dfa3982a6ec6ff1cba4a2c73254db80a2013c6fc918f1b6545a602e80591c9a14646ed416584e200ac0098015068e39446ac800703a207342e285e30bca17847248df91cba536c691805308b25374275816508361f7c3b0874d24f6391408e808700b601648b454dd9ca2348c22c8df929ba1e34112927b05da4fbc72254dd8fba4cdaa6dce5d1bf239241c685490736155c0208db30a1a0c7ca6cc4f305f62e9214dc71b1cc909c61a38e511ab2001c1cf81cf071a0744a6c8029042608542d785bd050237e471080350b9a17dca6d829b29ba187c408880f102a45dc348924d234e0894138826929be50848e2845d1a4639349e9926101d5537e28385051b660bec72e54dd8b5e111c227842f1c9a) (q (ReplayFast.packedGroup 6 0x1f063d8838d073e0604140808300a6001c2ad85490f8223cc47f8d7d092e31fc2278ed988923a1a63fc127039a31fca168e1d812a27f64fe80bd13e131fe0e781d118fe00a26bec1cf03a20114014892318ff37b48a4898b839a025c4a5c88d128f07a44614923871a0e6c223844f28423824282850704d63afc6df831f05f6248a47fc007071a0e7c0c0828101061764a6992c70d5e47ac8d548f3873e0e54a7547c18866073c1c6839b03a235546a888f32356011401487c11ad211b43df92510222352c6ba831f103e0bec4a947c18c0601a40e881cd089e1f0415648f3839e07444798d610bc601142168029088e16f4424866f1ae21ac46be48f38c0601a40e881cd089221246b892c71ad21aac99187c1901e1a4493a823c8f630e341cf81810502014c003855b0aa20e542a484090b5a16ec24b866f0d2e1ec46b08d551aa211240348603007a21246b892c70d6235a49918811101e45548bb8691235a464c3e5823d23fa0af425883fb0b2a25fa3d8c38d073e0604140855b0a92102424b801500a65294a6a875f84d638020c0c08300a6001c2ad839f039e0e542a481d1042645fc021849718b200a40a0818105661d7c09387b1296648d434b86af0f8238bc6c48e27089e129c03193348f83180c1488d9108924cc46cc47b1928e252c23f84a71b211d7e6aa8d490943129c148894a830307440e7917f0ab6152424b82130106010c014814100a6001c0e681811ac211248a4942d0843025c46281e9111d0a2e45c81e911cd06060e881cf0426010c014917f0bca0604021828b04620c34942441788de18aa145c38d072a0fd4734821f87da23fa0c0c127039a11fc224887511b6263c04b81e9115105062058083071a0e540e68d651d0611fc46d81d303d207b46dd88a912de070c1fa40b785ee2dfa041c28b0f82020c02980b70282060400384a1095e087c20b847f1aca108440f44179d06017425284a71d1e364431986af0c0a1a3c15794cb1c4d087e041828b0f82128425984af00a604b423d80b702820604003855b073e073c1c68551072a15242ab81d1039a10248bf8281258e207c3af93391d4e09ac20b84a90f561ec46ca9177249a041410f92c9056a08540148153009e36ea3afc55b0aa215242ab81d1039a017425284a71c2245ec1358105010e0a343af481f91e635923e0c1cf03a253248bf94e889430a2c0a084a11aca1144029812d000e02dc0c091d90bde17ec9478d708943014c05b81410302020c23f84a10f820a2c7418451025a001c40f86af27a63a3a40fc00700a602dc0a081810bb2295c09b94d30c4d1f0600380530d2e1a8c8ef8e8e89430a2c0168053025a020c23d80b702820604003839f039e0e340e8917f05024b1c40f87c10d4613147088ea700ba47642cb84a0903f1ad40e881cf22fe2e1c1358e1c8517020c23d8053016e05040c08007073e073c1c681d11a1a34b423f8d2922fe0a0468d92c704d634e435184a529ea30aa041c00700a602dc0a08181039e07440418d0d1316346c8bf8d2926d60a2a3b1c763017d0a2e6968449006e049c0e881cd1a721a8c25285fb298a166c68887f10fde04148aa881f051a0a2c20c498b81060e341cf821b05023434029826b028234b44c58d39094a2e1a4c5c38d073e086c1408053000e02dc0a081810bb21abc30292c7235611a431241118bb2262a041c00700a602dc0a081810bb2156c0e785510a92155c0e8812d0222111c22884571aca3a0c3df917f1b764ce41358083082e3a9c4c5c6af232d105e0e881cd0d4652fc16a92751b29020e01687ab0f621d8c8bb924d017e087c002815301050446029812d016e05040c08111082e3592479c4a51ae1105e02e8053039e074420b8d5122fe53a46b080870eb21d6c8aa87f30832166c2cb8d7123b2108625394cd1a91105e02e80070bb2014c1cf838d043600c414080870eb21d5c3ad9155235a1fcc9e18d610b3635c435792c70842355498b860329563522088c111082e0e341cf821b0502073c0e888f1170a23cc5c192212355105e02980b702820604003855b073e0e342a885490aae262c140933900ba00b409685d927a6021c70887570d5e4b1c8d691ab0842105a4c5c1110282156c0e7854903a245fc24b898b03a2073c1098b8517822424014804d044e36ec5d0815302b22a142988bce8edb3a3c3b68d90931701740e881cf22fe04440168053025a021c3ad87ad0ab6152424b800700a602dc0a081810bb207440e689fd026e534c082828d25020b523b6c05f1c4d16762ad839f0aa20e542a4855703a2073415a94968b371a8c25284d6882f01742ce41118b361d5c8d6875900a609ac132802d000e02dc0a081810bb204443b693d3082e384435792c7235610842cecdf5262e180ca558d848843102430281cf03a2085401484210c49105e9e9840322aa0994016855b039e15240e8917f092e4b1c74784190b3a174c76c9399082e371a3b6d15504d609940e781d11c0a45fc7418401083216742e98eab273236ec20bc0b5082d0446029812d0282156c0e7854903a20174702917f092e04422cdc05304d6099409680b7028206042cd805d00b601647158e051bc2528c93e804d1cda36ec0d8808a8b37014c01692ea8303156c0e7854903a235a46988e9f005a04b4228840300ba06042cd826b1c12) (ReplayFast.packedGroup 6 0x36642278d949a1b34346bec4a9094e3a9a6aec1cf03a20734a168095012e00a40e68d5d1ac3227c0f488d49abb07eca3a4d5180fa4c2a50aca15017a2932686c55b0aa215242ab917b094a36525f5c4a7172d05f6227817c970f07b44fc4b0d839e49aa4c5c10b039a27844c586b10aa215242ca49f5839a27842ad839f0aa20e542a48557057227fc4f980e31b1a45eca5984a500fa36524f2c1cd13c2262e0f78a0292df53846b447ff9daa526416a475f85222df2168c45127a50476691838d073e0474143810b1a6a3434137813d13e104761688053023a344403b80730bb21d7c30394f88f830a4c96c925e85a3014c08e8d1100ee34b403a8d1f0c0601cc68c8d0d1a46042c02a801b1a620b441498d390d56113c3ea93311a8234a430687c10c661ffc69e85c9237a4c6a3e0cd231a1a042c2ad839f071a15241438d35093609bc24094bc85a3344469182d11a611d7e2a88bea85a301d468f805500ee34b4301823d0f2a1eb43e08d35001a07343af82d112de03cc8dd496f839a07b45864133864e2e3a08ec053023a34b403d8d191a4601f468f8291072a036c1cf82b302651f0613786a705a91d7e132875e8f131b24698411d80a6047403c8d1901b6042c0e68137094e1db60ec89ea8267036c08581cd026607644f2411d823a347a3afc26b28c2346a08ec0531a46180c68680a50216015425393528217014c3af8d59023a042c691806b1b191d7e0948123022e34340358d488cbb21740f68870810700f42eb80830f11135e0f489c8828316b42d780288107454420c40538106050410a892312de19740298181889e115474140538cba25bc0a081810c22092c14680530f82049c33b8083042a248c11a84d71d061db42fa8063014a129c95d44d783a2073c0a0821509ae00a4029818100be1f04093855b0a92020c491849708fe04e443a44d78cba014c4b786ab0282156c2a48083042a248c24b818100be1f04093839f071a010c140875f08fe4c643ed87df0fe61d3426b8ed51b0a129c702465d80a625bc0a0855b0a92020c10a8923092e0604308824b0f82049c1cf81cf071a0744205802900860104140865d0ebe4c643ef874d1daa074c6d5475f80861d7c70e8b828cbb1aac22384550cba1d7c5c5496f800e05042ad854901060854491849703024dac02f80530f82049c0e781d11d0e11fc4b7840b0052010473c496f9b32248c74381cf03a23a7c22484a7133a337c526809500511f060c080070f824dac6b447c180a605040c0805f1a92046c308824b051a020c10a81cf03a21f04021802908163594253813910f11f0610a89231ac211543558d490236073c0e887c10052102c6b2881f894e24323e0cd51042a248c6b0803d0b961f0494a8d790be64c8c408881322ee1eb411282d703920bb41f5837a8f8301046a58d51071a0e6c6ae831705ea2e7c04a89f48303020c0a082151246001c0e781d1039a06042f2804304623164014929d08163e843e0896f08fe207c47f496f881607346b888ff91be07b44ba47c18ab6152424b81cd11b607b44b7418180a6020c0a081810f82156c2a482151246125c003839f071a0a044c5802b00822e1c30b930b051a23fc0938d7d294202548ba4d7d9d0e3804747935729323b5247fcd691ac2115447f4b878ab6152424b8b87103e35c423f94a1012a305c22484551d3d35c674184a51d1d262e0e781d10052529c2d685bb0ce619bc49786bb09621cc449b47c184ca1f0402194a28f830854491875f0f8211546b4826b1c111f0610a89230ebe073c0e887c11242102c014802b008223fc1358e09206a4b6c70848ff9aa235a46b88d4b0bae1aac2f8932f25e220448bb815904491f06491875f039e074421987c11aa235a46b8881f0bae24345e186790052018c04a91491a911f06093826b08fe3824708936d0b351d7e3af8d608303020c23781808f6307bc4bf450b8d6a189a0c0c1410c1648fa0a0c7c111e61f048a487c10f620e341cf81810502020c02981410a1624846be450b88c2039a0a0c7c100a6020c0c0838d073e0a043d8855b0a92125c0a081cf03a223fc490850b01ce262c014494b839a252a4a2c1e9111924862ad85510a92155c6b2826b267123fea5280410a1636ec0e98d648f830e341cf81810502020c0298007072a0acc47f87c1296624844a2826b18fe3b543c687dd1afa4c64a544d7d808a529263fcd99052238ba4a2cdf505223612490c63325211f0602988ff072a0e7c15987b1071a060414080830f8216dc490826b017a38144a2930d23551f0602988ff024e0e541cf82b30f62020c2ad81cf0a920744491849702821f040144923839e07442048045005123fe1ca839f05661ec404180531aca35546a4811b0522102c0e781d10f8223d401447c18ab61524022849713e602545cb8b93095e2e523d8c053073e0e543e082b30f6235546a484a705222e5a3d8c395073e1f04159855b0f620e340c082810106014c0038549124635f424b88ff08fe31fc7c6826b182e0254a504f8d824e37d47c68d850c06129c0528291257531fe0e781d10052529c63f89989afb0e541cf82b3039e07440228c59005216f447a8695296531fe13584a71b09248e0e781d1089223fc0228c59005216f4491928d296624844a4826b1f2123fe7008d911c4e09ac253829117d9))))) (q (q (q (ReplayFast.packedGroup 6 0x37a4040817700fe1844767828d1d8e18cc358868c9d9f114402a802d010e1d5c3b380a5094e03a2765c0870eae46b49774eb7a6c23afa751c45108b63a7a745cd85258a384273acf8d1c9a36347288e590be2395625591d89c6727c41608a049c3b38bc71b92f11c4d383604592611ad937a602980770216020409b89f5072a014c03b839f00fa0acc00386330c1e1a3c09b898a9b8753b47104d35809234d2285c5d90a151db608c84a90ed92c360278b0c9b3b1a7c6734d6d834e353a6aece9f089a3a1a69ac5e504fa08ba50acd5d0f622852526c1ed11bd1ec60f687b0942b0734473c8d90406239a4f5d149133304c4029492d83d227aa491ced91d3d23fe006803f00a521ce906919e8283073c0e881408b430e342a486710cde178439044a1a69a147a233c55b0a92125c029806b00e2042c6c68d591c92393425385a088c31a4c8d3445f873e0e340e880d101aa0124141442d889a10e203dc10723b1002e01f809c800f01ec6ce84611d46129c22f80071ada10b4025840900160e7c0e7838d03a20734141828908ce50b4048890b0051119e03d8d9d08c23a8c253845f085a002c706838d073607342278eb724a21efc767831f1b860bec5a0895303b2248c0368de888c310b40038d6d0096117c230807125ad117e03d800b000e35b41cf838d050604ec1444441839e074410a807d005110b600585490ab6125403d80071ada10b409d839f071a074401f828301ad10b62a4855b092a3a2c03d8d9d001638340038d6d05124824132803f1a6a045422b80570373175c01e813fa3c6469a03dce55001638340038d6d0ab60e7c0e7838d0a920744141807b0512041c0988d35006204fc03b842d01ae00a424a82151c66110422381b901ce37a48cb8eca8883016c0058e0d0062001c6b6839f071a0a0c1448107039a50b4043845f249a3adc40a82ac885b04fc03b800b1c1a001c6b6839f071a0a0c14481311a6a00c408381cd0096011c7458dc308ae06b4a16808b249a20542318eb729364bc4765413f801638340038d6d073e0e341418289026234d4018810700f6073c0e88ea308a210b402e80871c661d5c10a8075235a00a402580471d16370c2eb84f11cea017c94a926f027d10b60038d6d073e002c1c68283051204c469a8451039a50b47068031020e156c2a481d100d2180ca558087001a1d5c92680d7235a205424a8467055a3ada144c55b0a92074406a80cf0096125203dc54903a20054a3f80d68017001c6b6855b039e15240e882130092002c719807b051245fc0148e8b092a102c9048ea300d2180c21681311a6a00cca55442d800e35b40e88049039e0a2472a82130052102c751800b1c660e7c1ca8d9d05661282144c2891bd2110472a428985123a8c03d800b1c660e7c1ca817710e636742538e550566046c21691e690e739540358d3500f604b443981a7011521ce0058e3305123a8c03d860300aa4962220c2891d4601ec0058e3300e6495c6ce442d873e0e5406d84a7052201fc1598091189d0a2603b8d9d00f6002c719839f072a3954159829108822e4a03dc07b1a6a114422d8ea329a23ada03dc07b088e001c6b68049071a0e6c0388ea3089e112475b8e8b0bbe4e849ad87bf24da08c4065923b063501ee0038d6d0092084c0e781d122fe00a42058e8b08923a8a005c00b00ea01f403c8d9d1bd23a8c25381cd03b22c62005c00b03a2073c10980071ada0124014840b039a3a8c6ce84a711be16b462c8231253a07b47d089748017001c6b681d10092073c109802908163a8c2d68c59039a017c1188ecb253a12947d088fe800f02cc0058d9d00f621cc1448d350242002c6ce80b3000e00b402d80870eae46b403b842c90e738cc03a805280f70a2469a80b300f5119e22f842da4ee3a8a144c00b1b3a02cc96342398bfa1a7c05fc4552661002e2ad85490166126c0e781d1014a043c0058d35047212a42538ecb1d46102c3078071051245d47458467006e11fc75b93190fb61d9405f82651c3a00a443992d912950a260388045124611842d7842c8473002c69a810f0ab61524059849b073e0e3411c80711d461684745892d142a0a242359178925b01c475181cd012250b49ad844f1d6d168623f8449149a024466f4239801634d42ad85490166126c0e781d10b423a2c23f899904711686059839f039e0e340e8892322fe266414480bd125908e64ce94930051002e08780db0ab61524059849b073e0e34040800b00a60a1c09b807d25923a8a005c0b3001601ee2ad85490936114422d84571d463adc74585dd26420034003400b814a043c02b8e3300f637a401692610eae002c1488e5480f738cc02b81b924c21d5c8d693171d4608e4348823f064601ea11cc6010a3a3b4a0dcc451299d01ee3ab91ad00ae073c0e693171d4601ec0cf851d0012023473a81b92505039614e85fd09524612005c20f0ece1a4411e823901ca16840bd800aa5b7116c2fb849ea5b3024c04b92d798b245d25abd2d716ae07a456c52d783f607b453852c9894e2852963c06b000d4aee03b94aea5231144a60528d801a0412943d33f08314a160f78b54a503171c30f5275977649ae0f68b1ca47f07a44f652218ade50228f5c4a51c99477e2529328a377073409e8100a32f069c9714f8d9ca2114c7264ed597862e4c0718b149cf3) (ReplayFast.packedGroup 6 0x1c248847b0006102c22086290b05127e00381d1020e04b4067849f22a213822c1c583010d18a6003849108f61d649269155102a13848c982ad1c4d160e0e781d1039a015402d80291c42389c46186ab23261f6c3f986288a07000c205815b00fe073c0e880d72412099408385030f961e349268087011601540d0894b0051140e9048107000e074406b827d081611046fc8df50d56016c2fb80870eae49343488815100a4c94991850282b7000c03f8007006600c40ad845d2221140e3b3828d2575056e69a8e00800701fc0408007039a000c319815b0a0600ac0198031005e160c0e880d704fa38046d585e30a0e10c2281c503025a197c3ac80870116017402d805700b236547158de106260d040d98e6c8cbf45dc2ce812d000e156c2a885490aae07442f184910862035c282826504fa1f2c99c8e1500ba17d42e4808725d24c6a2cec081039a45a2281c0070c66003402580490cbe140c23d80c90b3a45544008e831c0204b43a6c6ab279d197e024800d0ab615442a4855704ca031c2ce91770f964ce409488228b3b16743ac92ea8b3b07440e6805d00b6015c7158d95055e03ea281c049008e012c0e680d5020e140c3ac80870116017402d805903423a0c6dd8e051c5637842e584f1296a39b2281c00722ee140c6db8dd31c021a5c2e682250cde0bec2f08e928a0745dc8aa80070b96106c27588231b7638140a182251d560bb40ab85e101161b94337924d0d821a5c40a8eaf0be64c8a0adc00703a2393402e85f502b606c40438759249a45548bb8815093e138406b804b008e39947248db30c3e106c0a1869709d6397492e85a089c311ec24891931c91127e003826504fa1f2c6fc41b183a213820adc05d000e0744083815b005600cc06884911c91056e083800703a2056c06880cf08f61244132827d1c92464c6fc87df0e9a1f2a0adc1070bea01246fc81b101aa09943e5815b0f0d06c60258e491cca17d423d84190fae140c8d69323098210e2001c07f0102001c0018107025a393472c805d036239640e880d1019e12448f584710cca36720d8ce650cf102d63e591af0871000e03f81cf039a02d410a865f0006208c75385f10d42127c97885cb102220548aa924d0836021c04584eb00aa01640d08de1033e0d0473681b124e236ea24fc007039e07447418409009600a42ce8055093d208e02e8eca8467099406b4003842a001c0e781d1000200ac0018033006200bc41186a10b3a4ae43b38075005210246e98db704fa08cc74985c90cf116762ad85510a92155c0e893390b3a3a0a411c1d11d1e1674708476783a236442ce8d848cbf02d403f800703a2393472c85f502a239d4270c02b0cbd0546726821500ea05440e781d1005600cc01484091c9102d603f800703a202d402d85f709c2393472c880d1b1a16648f591d90cbf00cc0188e491bf21676248827d01ad166602d800d005652aa270c0b500b601fc05984e10b3200340158049010e38440f8859c8b3313847538081000e07440e686ab279e384413e80d70b0750b4248847089c317dc02d800703a20a4c350925f10561f043ca87990b32172c1328823249a1a14043802b01ae12446b840b580fe001c7108e2b1c6e1a849e78d351be901fe03f80b501d105468f591d881d3014c1cf839500ea0ad407440b5816a001c319805300fe01cc03a8de9252205442708e9f1c5e37943ea94471d8513866f4807f2522014c0398055021613843cc924d0fce021c0168d651a9e17d49c144e19bd201fc05a929102a2001c319805300e601d491a944709c238ac6f092411d5d1386029807f00e601d402a810b140909ee9378e6082a3014c039807500aa0a34079827b1d3e38ac0a8932484f7014c02a810b04f635a4717802d0c064ed213dc05300aa042c0a89325230e38820a8c05300aa042c3cc924d010e022c0168d6c816b001c319867700a601fc03980751bd2015408586b11a92197c759827b051a03cc228805300aa37a403f807500e61a5c75985ab016a35a46aa87670bea4c9436086911aea203c2e4861e816b1a5c029807f00ea37a402a810b0102156c2a4802d010e1d643ab875b0d2246b43d680b502a2125c2388a43017a0b5472893251c4105460e6942d00a600340858007045e19942d1852d13c902d6201805300aa042c00381cd23ee27c44f089fd13fe27ec42f80b50b0646ac330841f07ba1d242088a07140205442b784e109ee1fd4877926f0e5d197e34b80531bd2006c00e810b0102001c32a85c30bc6179432f84711d4625bc5c180bd178135263068a051d3e35947158de11d5e00b422d91ef248128163b3802d140a11447178de50faa3b0a502c453010e1d5c8d68a051bae20cc6f84a058bde4e0a3b3cd691a9e35546bc84530fa909ee03f80e9810246ea03fcde900a60154085808100fe3a7c7268d951aca029422d92610eae1d9c13d80e9052a2814753427b810209ec502ce4d0216001c09b86ab1316281213dcd7d1b2901fe0298055021601fc2298ecf00f209ec01680870eae46b42fa8055087509ee2fa84531a9209ec7064ecf88a63b3c0168d591a92495c6aa4ecf80a617d42298055021646fa400c5cb083101fe0298055021639446b48d99005a114404387570d2201fc6f280791c5e180c400407f800e39446cc8d6900a61144a628ebb0216)) (q (ReplayFast.packedGroup 6 0x21c3ac9155000e07448ec84f10bf6099406b847b09224f0c74741f180ba073403a9207020e021c3ab91ad086e017408380870eae46b43ac915503a2073c10a8029081210cc0e684a51ae250b4291852b0a4e10ec0b685971b8e10640d684b11171042602e839f072a073415a810903e2040408391be83e30424219812d1a1a47620a8c0030c0a140a089d171000d03a600e91fe81cb001c001936b00ba042c04387570d2201ec00380030bb203a4072860b022617ec31386b51dc1044e2ad85510a92155c8ec84a5094e45ea084c5fb0c0638da072c4331b8652cc251407b80f60392052c00703a20344067847b04ca09f46fc85d7036101ee03f80a51c9a114400184691c9200cc03d86070226316203dc00308d2392401980a51c9a11441cf8395039a04240a88d8d00ea388430185031cb20ad48f5807b020106c620c9151234d05460198007014a39342288003022a129c8ec85fb251e3962084c003021211a4724803300fe0294726845100ba073c0e881b1010e1d5c8d688351c4208540148151103e36320a8c0a51c9a11440d8949f1cb217ec0a841b1839a041c0f841139cc2044c08a8d8d00ea01cc71087d51bb5044e02e80870eae46b413d4109800611a47248007014a3934228805d02163564a4e8e590c0a535a072c0a51c9a11446f640a58212111c08980771b1a102c03f84411c42016c0018007022239640d8810b1ab2029407241b1a54e115c7244109822601dc6c6840b00fe1104710805b0006001c23181111cb204246ac81b12789044e205807f0882000c00381cf03a2014c01492a71c92115c089414588f608ca089ce21072a0e6c28b851908c639841aa8ddb0662258203fc00d00a6012c03f8e4908ae01fc08981291c99044e006807f000e000c02e811326d6388472c88f3101a3632089c60b044501fe0068003073e0e54089860b0b0601fc0a244f18eb21d5c8bb91ad0872165c2fd91a71c2101fe003800300fe044c2c184f1001a452408385990d6a3acc0158ee10b3b1294a7145998c164d9400345838006044c3058503a51e001a089c50300fe001c001936b001a014c0258e271c5611340158e3711e617ec6c481131ca9140e03f8007000613c49b582350056003447985031b2a21246d0450380b6044c04387570d2246b492f93171d4d13c600680530096127e22b84511d050a6e2eb93ba82b705640aa89cc828b0ae4125407f80fe04a600181cd08c650b203fc00d25c2000e040800700fe000c22391112986000c03f8007088e444422b8e86800701fc0018e5102b63a1c019829b1c5e127c74f81450252180c02d80870b321b5c3ab414580060a6c717805b00fe394400381451a6a382224fc003053638bc02d807f1ca2056c7438033000e074424f800d00ee04b40a28d99010e38243ac875704fa455434880d724f211ec9a0449f8816000c03f81cf03a2127c70484e184260124014449f80fe0a6c0018e2f1ca2016c0ad8e8700661384043875922ee45542eb81450836089402381591b7d0a6e001807f1ca2056c74381cd0536102c220807d008e01246df8e090bae1384278849f1ce201646f281c12969138608381132292366224fc00300fe056c743829b081611040248e090bae011c6df8033000e021c0dc875904ca45548bb84190836050c112847b09d63afc17680d50bc21b9433a85b90e3619bc03e80810d760ab6a4f813a8537056c2ce414582b63a1c2eb803303a204b404381b90eb209948aa814501ad056e00381cf03a210242f1804b092210c406b920904ca09f40838e090062056c7178215088200a474f805500ea021c6cc87590eae45dc8d691a7258a49bc2ea8ebb1d86391475b415b8062041c02d80870eb245dc8d385d50a0a3afa075c05b1055000e001807f02b6127c006804b008e012407582ad05361aac270949f0a06172c76e800d102220548aa9177249a106c043808b00b2160c28c8da88b07160c6fe4503839a38046db85cd1d1e17c430f8811102a45dc926918f0116531c73481a1296a377a270c6ab001a012c1568049008e102c00385031c0236dc6c885cd00ae021c3ac924d22ee2054112861f05f617cc2f88e931d2e138474745038d5600341568049008e102c04080070c52464c23d813b01aa099432f8759249a45dc40a87cb25e24c8c6d585f30286140a32fc0870116015c0d68d808c5307343ef91550ec22044043808b2646015c02c81a10be6360c6d283492485160e0ab82248a07384470c8e1509c318cc36085e123e50a6e24f8e6500fe01246fc804b1c92056c00682ad008e36cc00381ad01161d648aa917729be050c1128e5d05da0a6c33a42ad839a041c09681f1822a481c6c640eb893e00340758107025a04548b940eb82b6000c075808700b60164a7740eb80fe127c02480470096004c0ad80030166493440a84e103e2016c07541f1a49a20543ac91550816001c7108e271c3a36bc35586330c1e050c9918e3b0be6178471f86c10b8503ae2e6875922ee08943e583b1249a20543ab8691055a4b6c992869f04a607c407544e19c0237e46fa85cb0d5617dc30f449f82b6000c205807f000e073c0e884410a0611ec248849f0b0618a404387590eae455434884e1232638047138213100a00a403b87668c53073c0e8805500b600a41098df48b0701fc0ad8503093e) (q (ReplayFast.packedGroup 6 0x87e1d7935e8363199414341518cd205d2094c487091a157208ec5e104e1044e0e781d109c104462f0925a8213114c22c8e8281cb0bb433a40dd80d219e205ad2ff047902960f68cca80ff01ac4cc4003800601fc038846511fe4b5a048c0cb0cd5000e03f840b0006001c08e8d230122111c231845d1a6234a435585cb014a110401580470092345468d80b51a7a178406e80e510224bc430f8d390be618cc8f986c11a8103968aa91772326051423d826501a9037600380030122111c03f845d1a52118c69885cb08160294220802b023a011c68a80491a3602d469e85e100fa085469186ab039e509406480dd1a7217c4978932f102213ac8bb822505da19d4372871b0b721aec2d040dd800601fc04880a500fa0ab2052c45d1a52118c6988d230d56111c68f85f723ba4c8c688880f0d224aec1468519047a019468c409180fe000c0488d312796000c003807f012234c428c8d191a460e7c1ca839b1a22044469c82b909520a543c7851700fa35041aa81091a3d02466f68003023a001c88894c280ff000c00381cd00fe0244052811d22221b24a1640a5812201fc00381cd014a014c88881812859029647f809100fe001c1cf8395039a01bc03582b3014a03747158d9525e60a44355811b0f2a3b543d6818105aa178c8888265045e248206ec07f01220734227942c814b0e54037839f00d60acc0e68e4d1b1a113c76a409181ca3a7c0018d311ca201fc003839f072a0244037806b014a39e41598c7f17d502460e680532222248ca16407f81ca073c0e8844700fe044c23588ff0122394474f80a501ba38bc10a802913d6207c6cc40dd814a495c4f58d98814b01bc0358e2f24ae3662048c0a501ba0244094805281bb001c0e880dd04fa033a06ec10b230e119a052c39f072a0294029810b08ce47dc048806f00d638cc15989f2814b111c003839f0aa20e542ab81d10252033c06882650cb6029406e805500de01ac036821f0566511c28f40dd83a2034423d80cf04ca073c62c80dd0052088c2e581b10d5622048a4815084471aac4409149044503768a480dc836300f40d840a59bf2392401e80a481bb08541ca81cd292208cc686894910ee2374a5980dd1b1904a60e781d10262025c048827b0d5639346c684a7129604a213dc1cf03a2246c48c8028822701fc0728003000e073408e8d231a6211c42f1804b09221aac2188531207502d60a182fb273d01fe05a800300fe347c6968d23088e001c42493f31a7101fe03f800700a6042c048806b131627d203fc447000e073c0e8803f00fe04c40488113121604a6486802882270e342a883950a92343435883fb0b2a285205ac007039e07440e68215016a01bc029803f00fe108401440b581ca000c08e8d311a5a17d410a8447000e073c0e884710812178c0258491005210c406b805500ea141c132827d1a22345468d84a7007202d2072c003000e04a423794f5000604a423784691a4616640728605022504a6094862c843f09ec00381d1019e09f410f427b8ab615442a485571c6e3a3c75392e522f5087ea59839f072a0ad410f8151044605143c3869124be046c6c44223823636420a8c11b1b09051601e85d7234d04a600185510aae04a4303814500a6054408e41458252181c30580070d5e000c88881450446039469142238aa2155c0a8c06d0a3d051647981451c9a39647108e491b1a01a4224880c828b23cc1cf8395056a014c07294b3007e073c0e888f511ee00a2094cbf7000d03966968d391a52347c224884880ff0744067807b8cca0342001c007039e0744040800300fe0394223812900f608543058151093e10248888029021601d40a24151888e4cca03dc00700060394223811101ca04a413d807b02a20a4c00380e5025205441cf8395056a111c03d80030102127c88887bf00a6042c02a821f026e01cc21b8799249a088c016802f1a9510de92f827b88a238aa111c4511b76531c6f0421f839a04046868a2083e307a459a415188a23a9a094c07f00060204003839f072a102c220812900a6042c03b82b30446051609b89f482530394223807b000604b409480550f1d04a60728447000e4444205807f0882000c304807b0bb20e7c0e7839503a20734094807701ce53cca788029056a0a4c2fe88c70c4a1a5c9954129800e102c03f844100060e7c1ca82b304460394223800327ae102c03f844100f652cc1ca839f05660394223800722220e6ca7994f10a2e0d5422b8d911bbe3a5c2548109866230ea072c0e500f601fc0018007039e0e340e881cd021204a409681f1042a34d4702803102a23a9c351827b1d06051402a805700b200a46ca8de1020a49f4900821f1cd909ee10a8007039e074420484910052035c02a807504ca021c6ca875b052a4f420f8c109000e34d409480e51c56016c03d812d000e000c7028031010e1d5c34881f084670e7c1ca919c828b00c4043875922aa07440dc81452785088e30492a0821337a403d80e500a6042c02a8007000602046b2802d010e1d5c348810900ea38ac0f8d25f26d63a9a084c10b073e0e546ca813726d63a9c68682b926e1039600180e5005a00bc08494e90f7e352a084c007000603940188033021238042349110821334d400340e582a2039402e843300f601fc00381091a6a07c409680870eae46b47458d0d00ba) (ReplayFast.packedGroup 6 0x80410194789293449c4a483a4a26f01c409d512d8b66169c36f4d59842608642e085af1ab1443e1b089cea1ff0d8c51650fd89c251443738498a1db2cb40f48a9ea1bb18a489887d49c671b4471950d9866a484c6bc50afa2621c5a83bc2dd1a3d41061d2833705653b0e2f486e08d8f3b0c3638c909d871b447614d4180d6350404d4ef1824a04ac778503b83fe25f26e9c00f1ba53b860de81e29dab003c00680fc9d5f0ecc2b490dc9b031bbc5d949619b023b646c0896107d252041ff49619b023b547708d81189225847574ea79d4e505224ec3ef093a1f327c6c1ff19b53b861678eae9dbb0fa4a404ed983fe07ac5ac4ed583fe3362769cd7926061c12150d0fd054136066c081eb16391ab637e86ac9d9f07ac59c4d8188823602765c371014536060fc8a8a931720e488942f18b16262a177c2ef05e2075224ed0ef1b01119e83b94510dce119c41e849c9d871b3c64547138c8e1c4a75dc29d20813ade1d483009d5f040c69e907c9d570ebc38b4ea7876a3a2a362c6130d8937f62d38e829a3f094c1d887448e271b443894d0b85ba0d6c68f4cfda28a18cc907494b929633f461886491a15252e6fe8645129537f66fe8c2e82a30f1c0a84ea3878e0e92683c5e50cd503ee010801b01f51b1e3698d06870b0f4c87a42fd870a0bf2175c6c709d20baa6c4cea31b1231e2751c36706ba327217fc2dd05fd3a7e1f485b70b7a1a2c6f84e978b6e16f43454e938e725002747ccb31d170b7414c4e87a26e4faa741c5a90d2939e6081907c92c325841638cd89c6f056471b4d3d9a7a31ac73ac67b18c134f633e8d3c9ce30f8c1df83fa85331bbc14c4e6d82b21b4c1804e698c12170a152c6cb054936261b08c708f430f9c6c442f185ea0bc49bf827485df0ec4177477987c60ab21c2c7b707090bce179827485df1dcc3bc876f0f420bba732c38b07e90bbe1c182ef04e939862f091669a9f52140c58d4f0479397612182b29cb30b9c1d24e5584b24494726c283009215421c0c83922350a9610d82fe85430a941c082a09c9344b43c04e458ade4e8ca0f4e3f80a24e5a71dc5db0dc138de3bb83009c6715bca084e2f850e0a0c715c0492761389e010801301a138860248047062d38761f082ac9c330f4489c4e1599a2327492286ef260d3846006816c9c1b0f1436e85790e4912762bb849d0aa61432702c045093137a66f48043062d38061de92009bfb193c67d4df58bbe176c18e4df1842e085415a4deda0b2405c1398f649bd30c5c490822e9bcb17943364de18e1a47826efc2a92455065e0cb81910051376e6eb807905650b9638582e49baf0ae415986112539374e00680fe9b8f1b0431786de9b87138c2868523222136ee274855c9b5724849e483169b531bbc4fe4921862e17a418d480185c2200215fc921057e31226d2c58128e1098e13183a49b4301040b646618af6198215fc2c3057e3042330c6610e490cbe1ed87a3065d3676039819e85330f4c87787b905321dba6ccc67d07b643fc3144d918ad236426cac47d0b2d0a8e1ed867d054536460aa84fc9b1b15dc24a4d4b9a9609d26c4c58b0336079a6c2c3e321d9360e1f191289a9f353c1a74d8198fe340a418c58119a11f4637788310fa127ce4f98bba9a97086c6a54d7d80d601bc15949e593ca2eea42fc85f177535e61e991029aeb16d42dd868a9a630f0c1138d309ae319ec6684d6d87ae50ea6b4c2e1069501ee03d82809acb078c03990f2813300fc04c4d598dbe0c626aac06d033d0a5e19282969a9f185403a824a9a97053c18b4d498c0e1bda6a0c00f01f534f63418d02852f0f4c1948297272534e6397868319a134c601f82809a5b0ae415986111a4701bc94e4d1f82f20cd268dc19903c134661d787149a231bbc603429985321ca2686c665050905d6330817498ff16049ec4beb8382078a521c16705c627fa50ac219129115362a0854c940b1c3412e83a4865f0cbc14f4a0183124c3a4ffc18528310a661c18299066503e60e782e3221d03de07c80f693fb1b3c85749fba1e6029c47949f58dbe0c724f9c36b06c22b3a4f8c3611765208e2bb882293d7107c24c49e586d62a2a4ccc4f3265d262ea4781e292df18cc141496185860b3c63540f781ee00a24a5c64718452526171802891ef0ad447b82b884c711d423b82628ab715242ad82890935248e89393770749248616182c917dd23fe02493a091ef01d494e42e585ca0e92402c3c3100923ce0f190f3118f01cc07f4881809610c242fc2c31731208e20f8494903f02b4131480d844e0a12402c283060f0c1c1d2480187ce0e923f0c7a1228518ee12e863a8fab1914a2e479584b20a0a343c6870d12170a06ec44f01b905f608d817c8ecf17dc94046d7876250e233cc44f0cf11b262fa931a8cbf11548ee465b889e4af2314c3db284d06060c089228bab01d44f5442d80ba10b2070c58101c116e601794c6821b04348b0410982121b222d0c4510fc116660309278886f161421b4597807a4f0a251c069094514fe2ec853e828700ec0a14583809e43622a8c5df0461140e033926e89e30f8c8f644e180a24e3a246c3c128bd119e028923688830f8ca40443787ba1caa197d0ef0e520cbc3b74421858a46ca156c73322bd09ee2c487370b2908f60c583e7069508ce879942c84470ad415c80a72809)))) (q (q (ReplayFast.packedGroup 6 0x27c6d584090b5a16d41188447071e0e7499585a5248e479e75091c388923a226d5c4470086027c1c7839d2386111c021809d2642007c04f838f073a084c96981c923ce50946d5822aa3cf010c223809f061215641d0809d26420724969924b071e0e5c05880ef07ea4ccc8f38d6926e211247168e6f1c9e378c9e5c32707da2eaa9b8cd6303a636e2990c043088e0e742aa8213264200a2999c3a1071e08ac11885e5050d4c8692592d302990c26223932127ca4f2c184804300e2027c9b881c90a2e4cca9b8c44727ca4f2c0218071013e0e3c1ce91c39c7e49442d24309808601c404f830927863a2427085eb1c7e470c8bc816701964dc29f2d3212786116c7449365a786084c2f592591c624d9427053d98dfa1be47358ec31d294f4e205870d0ab20e8c2a7854704263a442f5939b0d8a14149e8cedf0df23b6a9e5c213264234ac2f5854f0816151c386855907461b146a193c31a66111c9cd93c98a0a4f1637c8d3ea643115499053c19a7634841d08397056a4f0469253ad8d4201843e045a5a5a6072418d4241841e1afc19885a50f360902990d3c3088e115c6998071275a4f0c22b8d33088e01c4021809f08161c342ac870b0746153c1cb8547073a084c92c86c50b863b14307924b0392379c1a78e7306564c829e1c2130bbe39a29e0c293171d4c6e30a8e6f26363a824ccce731cd639f46da86a513314eee0199368a4b31c34385840b24b14e7e9798e76a73339ac74486ff1d294e5e355930ca4533b0c71e85170df239026ecc54f0812084c2f585470e1a15641d186c51c823b0c37c8e3c8a073b0c71e85c908a6017497f80510cf21b240968e39101e205430691ad249a390428180870116376401781a11b620c3428392289bcb1c3438480091af609f46f2530b88b6187c355930aa7273ab437c8eb0a71f1c349874ec38e161c247615383a5fe016c38587091c9e4e0c7618e5ea707172437c8e630c1a19e472d52e98c3e4ba4401537fa55a1d5a761c30f1d85495e7188e530e1a0e841cb82b31b361a5492b93778c1e3a829bac4511d414dc66e081d31ad51a7634e87c0a6cb099497f805b1ca6183c75e93651ad609f475c936d8d3a04b43e05365a5fe183c75e826500b6394c08f8790a6c31c2c37b935b86464c72878c58521e14c7698e88349cd31c34385840b1cd14d5e38685590746153c2a38e991d0a102c3625353805a00bc6a64699a5fe17ac204870d0ab20e8c2a7854704261b1430786fd1dbe1a640044c558cf631529a0c5050dbd116622984591d094cde74e844d1a8d4cd61c783970e120fd439d4d498e163522970c5090dbd39fe9708e7f0dfe3b92970c6fd25c14cce74c91878dfa39aa76cd1451db227b40f68a3c906f461c41b81e903f62d62998ce810dfa3bb2995c44f08aa3a12994c5e90dbd4c867298e3107420e5c15a8ebd05264c82992c4a918754c867298e73071e0e5c1fa83ed186d4c6e37e8eb0a61f183c34a530d8d3e396a985c69f1c9e183c72d52ff8e1a1c2c10984090bd6170a97bc28d0d2947e638692f71c4a39ac2fb92f1264639ec34b91f8a5ef102c38685590e160e8c2a7854704264bdc36285c30c1e4bfc37e8e98a5ff4bc437e8edea5ef17942f492f70bee1bfc71e52f7904a4bce37f8ed0a5df17d42fb8e2ca5cb1bf472052e18df239f296dcea11d12113469952d98b96172474a528788fa173c94384dca5430f0495052d780d202d2964c061052202d2528d2c914c6193c52852c98c92191c52940b58bee02d2963c1e328594b162c492bd87c6078a715c30f1c5506de0368041036d1e4635187c085a701a4149925f0f220b4a95dc06b0135207601880869007016c0434483890600dc40e880289470a3425152b9909620ec910400ba4b6002a20ec7dd0839384600c8e10a54f032c1424b8d8c922e32178c3e305e14a8639a8720a1f70dcc87d51b185c20dbca034d19a362346294ac3bf27014a4616583ee82eb0f043998174a51f1634942c74102a1485e12992170c5148de1ee81da82fb018c0be49ff875a48da0afc15f13fd31fe1ed8c7e9be30e7c001863d071a0a1a410c5851041088e6f8822286070f5c181528387ae516a419c06910654a061eb8c36a4f307bc0fe888aa4ef07bc0fe8a648cab102c10a8654a4df0c649f08316a4bb163492e5261870e0d3a91bc3b7246d467e101919e830f05740c3525d8f62080c46c525b802e003406752598c2e170a440c491110149060a3816ca3ff084c8ff523787763052272c45b25ed058627281609003073440052358cc638328ebc29323ad48ae20785bf0b6a482637b851ea3ff085c14151f78bca19ca8f7d39b093147ae31e8002830f13a40c346558c2e19528f3d46326f24f328f1d17908521d2c2f3831ca3c3176c2ef8318a3af17f48eb51dd8bba10ba8ecc1ef0b1a48440fe89c49ddf04ac092812f1ddd0b9617286dea37f388406b42e3819200a20b0c2e302c146ee2d785bd0ce5061e1718186a357169ca5d49f9840608044fc51978406465a8cfc1ef11a9465e0f78b12a31f080c942518783de080c0fe8a6ca30b178c21448818bc622028bdc391070e0c7a0e1c1c3037a4dd2184c07127810c1e1848306a2e70804516516794fe0d8454051618b1a080c1ff81fd13a1457e2f8861ea2a30e641c5831ea29301cc03a8d68a28b) (ReplayFast.packedGroup 6 0x12843354229809208a47468d3503a6358a114c14f0092362c0d8870d0e161c2431e85d31d1217d42e386a50c3e203c320890317962f045e4864f17061adc11491f3255a38a2114c1b10a8e1c242aa85e90452143491f8e948c8301242e98e890bea06c421984710c82169c2f488551d3224149b08e28920b3a54744814f260a1bfc4cc48558092174c8ec46418ba6012474486410d9b4f6474c46418092174c74485c70e1a1c2c10986410b8618543068e2901ba3a42320c5d300923a242e385f503621a9430f880f1b16100c3858709123e215448486410e8e148c36686df1d29174e0248d8b03621c3438587090426177c37884a10ba63a6430385c3123e2424322891a8de31c3438589030b861814748863f894a2f0a2e9c213036201242ef84a129ce1bbc98e8e2889431c3438586211d3a170c3598e91045f129448640499b16100c0d8870d0e161c241098049007612842e7822f0bbe11f45e08bd51212241420c85c30fae17bc30286070c422f4c34d863f1dbe1bac3a3422f8942012401d814f1b1606c42a38555045e17a428685d326d2452c68b45d39d8211f42798bce845f12842e780490076362c20181b10e1a1c2c3848213045e174c23e8bd51212241420c8bd30c7e170c3eb869b0bde1a4475e874723e618347188ec50de249fa2e9c22f0942362c23e86a517a508be25085cf009200ec0d88697045e17d430f881122aa4da2117c6970942173c31e80490076362c21981b10e1a0e84385838f08fa2f04484841908e21f5c3ed8043103608bc13292b11d7a47cc1439257255238c2250c0491b1606c4250892117422ebc76d85d309e62f144878d4d1d7239f47724d4d8e1a1c2c38482131a6a17946b585c30c4219aa5d7c47f179e13cc7688baf26d63b025d0cd8b0942248402485f5174211fc05f8bcf0d5613cc72f4ba18092362c25089210bea053c0d8838f0e120e7476d814309e61be43eb8be1179e4cbc8d686d10d2e1aac2598ba51bca47f418d81651c4524863858709265112866c581b10a4614845e08bc709622f0a024cd8b03622e84024847f124101260248ba11b1606c46e484a09a2f17d4352932289434fa42508d4d09d606c43868d1723860c342d385e5107a3ae41328e570d561b24408880f102645548d687ad083610540008679264e3b3425a92d50d29345e9f48edb0942473469a8d16a39b39dc37f8eb89db73b4469a8d769a9b172c2e98ec0894313ac9f484331db612846a68ee51a6a174c76844a18bbe153c2aa846f27721282772c1b11a9a34d469b8e5700ba00cc949812d296d3b6e0d88dc988fa24825e6c3f507da2efc5dc864f05b12e860248d8b0e1a1c245d0847d08fe2f342ef8dc91cfa34d433586b51afd39f62ef81b10e1a1c2c1098e571cfa170c30586051c6a3b0e4248ecc9cfb11bc4814dc98bbe4fa40d8870d0e161c241098d4d1a6a3b4469b8e570ba60174019812d010e1d648aa841b0b3a3b3430285c30d9e247a6a6c5df03621c343848d0f1ade00cc3358d5b0d5e04b42ce8d72979b11fc23e93e9179a345c9f48d351cee4bcc75c4d179abe35dc37f8d6a974301246c58bcf17422f3618693ee9743362c3848bd50d9e01246c5870903624fa43868ba11d8217d45e68ed11a6a17943358d770d2e02fa5e6c5cb0bea1a9430f8811101e45548d69369000210ea5d7cedb094a2f325d0ce7d12121c343858397073a084c2ef85c30c16181c1a68e3d1dca0ca45d740499b162e8468b8049179e1c245ea8ec32399345e5d08d8b036224825d0c47d08fe371469a8d4c9243148c5e040499b16248438587090dbe10cc0d8870d0e160e3c384839d0426373418d923f0462005402180490b86345c2388d4d05a218146e44921871e151c384839d0aaa17942f489211b8a3734286847d179e2f5436a8ba082cb1c2c30a8164a47f500c5e552118a9e0e5c96351d9a7b23a228e1c04d27a912ae76486f91dd10c26341867d19cd06c622384ab036245e41848dab88a2112469543098956111c0d891790612169669784571d0906c62d284ab0612111c1d0838f0a9e0e5c6c584e125fe099430586050c5a06c49fa8665056a27ec08091c31b5638b28e1c3a1072e0ad42288d3b1a4a34846898293144136ae6978ea91c9e3a9402d936c9b1715642a384971a6a12520d8c5590a8e06c4270849683630e841c781b08b4b1694255830913b74dd469945a5861212ac8e9445988b234bc2258d2a8aa348448ec923f13b50ffe1ff916113b607ec51e44ab8612010c25585511c7e16949958ea08b4b12ac71f80430aa20c2499591c289571694035830900da01bc00e84470e1a0e843858397073a084c15984ab2656362c6cb8e2d1bc6393c75082910bbe4d342e183551d62181419893251d51362e2d2830909564cac036801d088e1c34385854f0aaa084c8e185df0b86169c25044ab8b4a0c24223838f073a138497f9179273612ac0508167039236aa510c4a702362882255c397074201ac03782b300da0e3c9fa81030956365c7168e4f1d5212a46c544ab889e12aa6c5c6a30522318a255c54f072e0e84159855509564c8472944ab820612ac6c58e39094e1a8c14a8c628957040c2558da30d460a4c2528c628957040c2a7855509563af4990c6070a3d12ae14884ab0d46318a6d5d251063516960218309088e)) (q (ReplayFast.packedGroup 6 0x40422180fe8203153c463948c809b000497f80510812153c1098617009a01d413c948c81d7000427080490ab2151c31e849b018a032c97f80510812153c2aa821308ba03ac10381010c2a01d428f8279a91e03f2080c3a10a9e0e5c15a80ff1aca0402103c60d0a3e523c039920681d7000402485270a56117423484e10ab2151c31e849b018a032c97f80510812153c2aa8213009a03ac306851f291e1542075c54f072e186428d81e70aa1013600092ff0bd6102438683a10e16153c1cb855523e6185415c851f00f245fc0ca8246809345e429185a28003084c02680eb24b2171402493c3000206c41038e891ca600cc23e8419025a1f7c3b085191bce016494b42078426013407592590bd235441468049000206c413c82071cbe1be428b8e62840f4eec3ef87610fb61eb401986a5025a0b5c0458207250d09e6109804d01d649642f493c32732013407592c106861b32075c049009a4f0c00081b101d61a942e382791c9638a402d891b10560a349c78e9084f301240d88001009a4f0c07586a52776455440887671c4648a48fc40eb9d12394c71880330b9e11f409687d90831012602693c3000206c40248e8d1d7200cc2e580eb1c6a395c0a1c5f7025a1aac97440eb8092084c385870d009a102c0758ecd0c1e170c2f48ed100023a3401993c31d7206c46a8805f051a395c6cf812d0d56015c04387590eb645543d6814305ae1be46e283eb00124e7c0e392f881d7012402693c31d72084c07583ed1c6903ae0248e8d009a4f0c75c85cb000206c402d882b1cad012613c804d2786102c0008d8b03621c2c1098d350bca128442a865724b2183c024847f1ad635cc6ad8d570b9603aa024c213009a17949e1804912063a2213cc04d1b160e841cb821304f23a345d785e50cee496472582b51c520a4c5ca427984f201349e1840b0002362c0d8870b042600cc2418eb90bca128442a86571a9a496472985ef0c1e38c475e86418526047a241c001006601346c581b10b96464c3eb91550d22204424184a117721a5c8af4483809a00042418e350bee016c11f86ef1209120e026821307db49642f4890884f3362c0d88bc0849345bc71a404d800202046c5804903623a14026847104923a9469a82791acd09260248e85009a000404084711b1606c4086c47d1781013600080491d0a00cc6c581b10426177c1248ea50b9e11f420c87db10360134132810d1d520fb434b91b8821b1a6c958404d80923a141248ea508fa000401981b10b9e10643eb86910bbe1004386870b0426202c9d080150b86181c305891f1d6238b47569203061e39ba000cd8b009206c438683a10e160e3c10980010bbe4f0c7428d2f0ed604341248ea5050e11f41f68ea9009a1bc421f43ed8e1a1c2c30285c3134e1acc75a424980924f0c6c584a10d6a3ad2086c04900024f0c7278d8b0d2e1aa42508ea4800301240008d2f00923a1475082491d4a010c6c581b11c9e04346b383ed1c5a197c3208d96887f12a46cb43ed80923a1475082491d4a393c23e8d8b071e0e5c21f83ed1cdd10fe024890c821b1a942e58483021a10fc754805f1b2d09260248e851b1606c469a84a110aa359c727869704ca00dc23f93190fb645543b288110492365c21f805f25e23aa221fd2ef017d00066c58001087e248469b8d2b1a6a12845dc8d0f0d2e17c405f4bb98816362c386870b042634d42f284a10b861a5c2f7860f017e35ca5d7c40b0e1a1c2c1098e8d1d22179430785c29243010c0d8854f072e119492592c6887f00042058d8b03621c341d0870b072e084c75c8e891a6a17946b592590b86394c23f8e310c1e3af415a8293087e3132000c1b112422ebc0008ebd0a9e0e5c5dc40018362153c1cb80011d222ee6232899981ce08ca000c043072e0e7400092c100e2119428b809f249607241a743ed87ea0fb45dc400188fa1a9431e840b1b1606c4386870b0426266430785c30bd2000471e80710a8e155423292d31b6214346704bcd8392027a000c5f70c1e1a942e3870d0c3e20448aa936900024bdc05a4baf9242102c386870b042634cc69d860f0b8617a469f8ba18df2145c6a14921924234ac23e869b0cee18f46c589998d6e2f4a490c69b0cee18f46c581b10086266449086b7174211f45e94ba18b8e1a6c33b83a1072e2e8432082b91b2635449648e28974318f41d0838f050e358c240826f184924860d88d8b0d3619dc31e8e4b0d6e11f449049998d3618f4744847d0cee362c0d886b712431194671491f8bde1814303860b1d523ac471686310d7e083c3a3491b80b602d2487cbc30cee1a0c8b782b51725243698283fd27251f663ec8802823f047c02d93b492133b4437c89058a2e0022481d3d926ad2156386870923ed20f638683a1072e1a2c08186110565203e30886948de3010c320c13124150266098809889431c343848d06845335dc37c8d7a80ab26bc3518e56809b33cc66f899d0c42170a024cd8b03621c3402482291b724fa42508e890bea4b640268d631a6a3a34352861f101e204c8d687ad1c9604bc32091c3061a169c41e826505aa0a3402a84a50d2a3a4202ad1fd264e38a402a824a8c83392c1c783970e122f3473545d380c6129c993404d8166128402482291b724fa40269333061a4e62250c0491b1606c438687090426177c2e986f11d1a) (q (ReplayFast.packedGroup 6 0x13cc4bd81ed11c505ce3109119071a1c842048e9b081e05cc6e7850d09e626f4368895682e7102474d840b1d660e540138015038a06ec0b98d450a6211349634621873a0e3c00087670f621f640008e1f08123a742078dd10a1a18823ecc40b1d6a0e5c20481c503764cdc29592c68f630c7c0e383188ecf1d9c2758027002a102474e84f302da37423b3c001071e0e7401380150f621d9c4ab816d063d1ec629187918f2214843b5479188163ad4204801d002a027c99b476b914a07f44ca47678002387c013801505da0bec0b88dd08ecb10342078ee71dd215723b0c20110b11976206840928e5195e32b81eb0dfa025c32e46fd83da07a4450465791b2195c0fd8097111519462ba8709081a103c32846f192ea07ec4574651839a1942366c6cd134e193c49d46cd8c8a191c49546c587c64fea34cc7090e7519e6833901b04e63d9a337c3e123a1197e94a916a8caf07fc0f6885c8c1f1294318860e8ca316242ae460f8bf6183a145d279051519062da85ad0c55188627982fb12ad18661f490f28c2b15cca3f460f80d20a4c413925e8b9343bc63f45a38b26164488c45a1877a0fea2cfc6cf1341140e45484b1115d1386270899d098e26ba270c4b1097a269a103c4a5040d03a607480fe867b0cf498044a38b4e16c433743298b32167c328423b86520a4c11d44a1974a055453e448380de4b4202bc057022a4c52044c059011104fe02e8031027d06ae2e6861e811300c40d58088888707b40fd8a64810711fc041441b8d6e0a1460e43ed8c3a2c7a1d1d19724e90b5e05183f507821ce213cc7b111cd081e22492691b2906c6319920f0cd505865f1861d178d031601e841a809b15d49504001800238fc2708051071e0e7402680c508d6494428391790636072404f80a100d6032c09c40c5809a00042f591c4809b013400085eb02c203148e1820704f24d9400092ff0bde06c47528ea11b7a34d4302860b005e359c7278ea90c8238b213cc207000217ac06291c31c7e0c3c0b0804d25fe17bc2708265081206c4386870b04f23a947568dbd1a6a17240178d670886393c3558143261638b4409881523e61eb49268ea905aa52fc2dc828d1b2e378c1a0946284f3084c00085eb24b203146ec800125fe183c9cb8e3f040e084c2f584430a9e10242a3870d0ab20e8c36280c5061e01342f784e104ca10440d8805b05ae021c92688150c3e11742e493d30f82397a103c0011c7e031418781611a5e34fc9e18ba11a6503160b0800125fe17ac204870d0ab20e8c2a783970a8e0e7410980c51a5e349c92c86c50c1e34841a68d4306524f02062c16100024bfc062860b0c2e4c6a062c44302c20004270826525fe03149b28ea11c9e38b4302805b0f223aa2062c44302c2013400092ff0bde06c413c8d35018a359c7278e6f1c5a00b408f86fd05263ac43068ea8818b186c221800125fe17bc27082650bd610240d8870d0ab20e8c2a7854704261b143079397018a081c1f68e471cf6190471243eda5ca016c37e8e630f823b7a13cc00109c2099497f8ea51cae39dc71a860f0d32016c3e08ecc82c309e400092ff02c2185438684090e1617ac8f9860b090612841f68edf0dfa39ea1f6c4a1272e110c00081b1094a0fb42ce8bd927d214149a988810d6d12860268eb91d7a34d41688d6a890700042f591c31c7e0c3c13c870d08121c2c0b091f325fe182c241804d1d723af46e08d35035a16846b5448384f2000497f81610c2a1c34204870b0bd647cc9e883ed80ba013416886790b923b6a13cc70d0002102438585eb02c247cc97f86150c1601342708d371a4a34cc69d8d431a6a4e5c2528d0f024e09e433293c90b4509e609e8a5682c3000497f816104f2349435586a31a66181469d427982c21a5c026800125fe06c422182790d561a8c2418ebd1d9a0fb471c448380024bfc2f781b10c0a3ae47188d351ad600b452e811e84f3110c02e81610d2e013400092ff0362395c7118d350942356c23d802d04f2394c9cb80870eae1a44251810284f3388c34b87090c0a396c2528e6726ce163439c4161809a000497f81b102c2120c13c8e571ca634d43028d5b05a2396a13cc1b100024bfc0b084830886013413c86050c1a3ae47188ec51a6a081c419427984f2110c026800125fe06c44248ecd1d7a0fb669a860707da3b7c016883289070e841cb8d251a4234cc30282b51a7612941498c4f0c42318a0b0c1b102c2120c6928d21109234ea241c04d0362017413c937f0886021c01683ed1a6a3b0c72b4443809a04b40908e571a6a356a1f6cd5b109235ca13cc04d1c6a38e469a82d11aad058600092ff0c1a058413c8e231c82140c37e8e2484f3000497f860d0866013416b82791cc61bf49c18e4684f306c4096827910050b5e30d80010bd600bc1038d350012371437e91c31ced09e60d8937e840f00042f5802d26a6470c062416180024bfc3068e3f1a861bf4693830f2789040625384a51b4503ae9988ec8818b35ac6bd86fd1abd013631e800125fe13840288409036215642a783970a8e155410980490936032c06280eb27360584026820704650136000804909c215642a3863d09360314075939b0a42149406581b10a9e0e5c026851b258d013600092ff03620e842a78397009a0ad4080823282c3000497f8e3f088614640b0917e8203) (ReplayFast.packedGroup 6 0x9e42058ea5045e3b32013c2790b7616b420580270e6e1cd42c98591030219b430a86cd000e44647528ecd094a01520c0c181077e09e401385910b261cdc2da80230b3e18f40019119072e4cd42ea92c511e61b8c89f45d5803a005429387650b6a16b420584090c4a1164a16459f9142185422f843f223106061df80270b22164c39a87370b7616b445080cb0cd610fc2d181cd072a06041fa443f874220aa0c0c02707e21cdc39a85bb0b5a164c2c888a1019619ac13c840b081210fc413913f2436168ca7385d5030245a221fc01d002a008c082813b0392149c04f40278b6a102c013801d0b7e103c01194370a8210fc2cf83bf280239c41fd810501460f7c09d86f70392067c28f459fa86e15d42b885ad0b7e1b7c13c840b0ae616ec00a8409004619cc06b86b90d9a430c7c090db2162437c252847f0b3e26ca21fd4370ae6008c00a80d10aea15c42d685bf0dbe150421f852910c910fe2da801d0b7e008c1df940107f603fc1ef8f570dee21e443586ef087d219613c85bb0b5a19cc35c86cd038e437a419c44f08b63ca23b2c1c9013510fe13c840b21ca12948664101820209e4205843f1d51127e2058409093e4b3c69445a59b56169220bd1310e4505ce0b9876484f309e448b84171aea185435888178ae650da20bc81710ca20cc6ba8279122e1cdc2dd85b5002a008c43d84171172035a20bcd7504f2245c39b80a30b7616b409e8417039219cc4548e7103d2236a43dc81710ca21d4011801501a235d413c89170e6e028c77781c903f222a2432cd7504f2245c40b87370b7616d445c8279122e23142b88833102e16ec2d680150046035c33984171aea09e448b87370b5a16fc05186bd24761b7c777888510ca21ec05e864f0d9e3df220bcd7504f2245c39b85b50b5a04f420b86bc918b35d413c891728b2205a45cd4010d2920ce6ba8279122e205c39b85bb0b6a0f04462481784f2245c40b88330a522122419c279122e22e429486fc902f205c45c8279122e1bf42998832914300740299119071e0e840008280906750b452684af03da236a40bc279122e07fc0fd852910b109e645088331142204c22088a104f207f440b48a184f2238c2dd85b5002a008c10188a124f207341f18695118e03d42a781390276035c126c3bf0499228647181fd11411e8607a87a091c716d42dd869511c603d442a48e38b6a16ec34a82790272238c48183e124b9240e13c85b50b761a5409c80150046035c09c88e3003a09646eb925d11df0dc498948e7802a008c06b48e3803a005401183e9290a375c12c80d691b323644ce84c31321236625884b7131d234e9708316919b0ef49b743f7877a0fda462d2a50d29222e20990b48b1f172c01e93b684f335d420684090cba163c24a8d8d0932222c2a085bb0b6a080c0fe827924f2231445042798a8207bc059858d0b7616d434a88cd04f2186607a8618919b0f84a1e88c711de238c4668e871d5d231e07a90f2918b0f8c87980f50d29222e10081fd102620cc220885890bb42bc87c458f9aea1ac431e865d0cee217444592210b1e08040fe883921de231441988590e5a028c1eb837110d5231642e88b98b7616d434a88b581ea0fa49fd489387160d04159488b8b7616d400e8203040207f44c4888511820f8c051837107f61a541c580f51bad21766ba86b10c7a197442e81ef11dd21762c6922103de4974145883901460dc4877942b11a51f663ec942c8d9b1b344e1893f0c9226aa42ac1ef11891e260848788909321c40fc88a090670804101887090570004141424d8cde093498947899aba1e2222cc45925b5209e00083a1071e0a0a409c1ef1025205e42c88a9096a22ba409c20110b9202e2bb850c90070db41fc47df8816162c0c6948924551c7e1e386630e3d19762bd865c8f2b198c3ca47db8e720fea1fbc36d07ed1f6604b84708f631d044b04767a25e10da2a4c40d081219a4065914e8a030ebc88641c782e604942b885790aee151c2a4840d0a02071a310c2e106da13ce1ef834a838f16ec2d680150046071c27981d30ece035c3398f810c4207f4449864f118118864df864f126d13ce0e3801500461d9c3ec80d703fa18847ac41c7934607f4454412582e6102c0138015081205b40e38fcb1f8613cc3b3857308920494293942c8dfb1bf446c81fb11150496092876708163f2c2dd85b51ce2434437884a50d2a3f72092c4091f86005401180d11eb211fc09288748ecf0a2c3b388b903f639c44bf4767840607f473888a089e7071c013801502da008c27987670fb6224c36788c10af61ec445447db83fa1f642bd86cf137d1f6649b80150046268c3d8c0d7017a3d623b3c4091f8616ec2d685750ae619cc7ec847d0d9e26aa279c4091f8616ec2d688b503fa26d42ba85730ce6268423e8fd8838f16ec2d6801500461d9c0e981c709e622d449981fd136a15d42b98673137a268406b8816838f074c00a840900463dc406b85730af6071c0fe87b111691d9e3b381550fb6228410187d911711f6e738828b0fb315d43d8c6cf11811d9e45a81fb03d225ec73888e28c4302f444941c7936a055445c41738c4244640b981cd0b2a0a2a0b9c4090c42446474d840b1d660e341ca81cd02e61d9c0e281c71a8a0fe422682790a6650b23b3c4091d360e341cd81cd081e0c6c6e7850d06e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac22980011c3e00c42fa85cd0806083438486ed068e1f8c3f39177253e2054112864303560bb476b86971cc10d2638486ef195504760758eb51cce005422985f50002387c30d870b069206ac25586a10d4e3b8c08e8ed68693114c0008e1f00ba00c440a924d25d5044677680eb1d6a17d47338111081e0d2474e440f8c36103a088c0eb1d6a186c225840f1d3903ae075811125363b22088c0eb0a2e3bb430d811108b6351c207d251095504462a783970a324b1a075c0eb1a8e04440008e1f1d3a399c096840f1d9214646f98059037209b476b85d92765103e0758d471cce04b408880011c3e3a7401e85171dda17cc3559323102a493428c808700b237ca075c1111d3a145c77680eb1d9217cc73383498002387c2a783970d56020c6bf8133a70e08ca088ce9d0222115476441238526048c14541119d3a03ac22b8d4681d7182474e80011c3e0e3c2a3839d0aaa01c496992471ba20c7c774850d29b102260448e8101d6352477686fb093e3ba2075ce8100021c2c1c78709073a3b2437f93311dd21bdc6e385a7081d02260448eb5072e0e7428b8519069d022600a84c9042a03ac74080011c3e1c341d0870b071e0e740448ec90c16170c2ed85dd0bb2478477493371dae399c14182f704da2fd2044ce810002387c0758d470062114c2e681331be602243ac917702220892099c4c906924cc2075ce8107420e5c1ce8e6701d601ac037806d1b4e0acc7218df306960a4409940eb9d0203ac250849300020e3c2a38709073a155424f8ee90632132495a92d3175214348e544c9872e0e741a6851b0695127e000870b071e1c241ce849e8943000470f870b0e120bb417b8e3b1dd1124e0758001071e1c2c384839d0926127e2ed88d31c75124e6a48eed1d021bec77440eb9d020444075440fa462142418b41118002387c38482ed05ee0bd47748f4d1ba103ae76480eb0a2e3ad42fa80011c3e17347338709081e494474e803d089608943c691770fba204406284190c3e2094275847b0d2e044476b440f9d923a0437f8ee8881b0e5c1ce86e9069a46a2205c01507ca096417087c701f207446f88e210052452472e4409877602f4a2542e387320e2c18b428b84d61ffa080c10129ca07b45964279802a030c17142719f4a3bf40d18f06845f08bc540836714f908be1b4836b1739071e0a984a082e729940f68a80824b00542f28270822700540898052814b463c0528b62820307bc1018b2680ab07bc0fe8a66804f0dbc9d74015804e245c2948014804f009c00a87df24b9008e07a9484802b008c00a802703fe2122011c015004e21c40fd8858803b0fa48604015804e01540928493122e009c20780150b5a124c48b81010b7e007436f858700450406013873a804705cc2b980230972040200ec493122e015400a80270e7600742c486fc820312bc4d3401d845e15c43c89118802b132402a8015038e040400e849f0b45071e013812592da07ec4524023804e1bc200ec40b0812169200ac1c70d2e0054011828b003a19749fe80d6803b09e42c68107004e16d42d6840b003a16fc37e90d10b1216542b886df291204948b58f5321c6432c82b845123bd0a2e09e81c780aa040600e8015013d015602a828b099211bc13c86bb04f208bc2d18397081a47b408081c6881b1cc42c8859308de09e42dd85ad081a102409886b71142456c339405589920a2c02a80270e76009c328865685171324013828b081f194437e428b88161024238828b00ab009c02a86fc8517009c00a8023045e168c1c7873b0d6a04f421f861501ad08be01381cd0df9071e0138b5680ab09e401385ad081616fc29685890ca21b7c37881c721c612948654027845e165c02a802704f2486c2ea80f50cbe0a2a117c027122e2154220859700aa009c48b8409081e212c41d85030a924ea4a07822e8c830eec0ea4597804e245c320859689c30f7c27046298afe18a232fc05504f216d432f83e104b223bc47b465f80aa16d400e865e8c83009c48b8441102518967cb8ebb20f917561f0913e8a07245c0fe85028b3f0fd4a4483768b2f07f43b044e186da4f32267c3db242d015602a852b004e132648b849383fa223a207c1fd115e31fc44b422f83fa2302074d1550b2d01561178055004e245c25b84cd135d015613c80550c821ada02ac40f045e009c48b80e9096e01540138917081a102424b854103de07f409e88df115e06fc95e40558c7a009c48b822f096e000c074805509264464013891703de162c46f440f845e009c48b840f096e21e2207c027099e245a117c0270ed60606220942c81d3009c48b88d9004e245c074818110f213244ce40e9804e245c27080e908de239c09e40e984f216ec2d686bb0d6e1ccc33940558e1216ec2d685470812103402a84950cda09e41d0838f0a9e0e5c01389170b6a00742df8023045e12dc2cf840f01fa03a40f182b50dc60fd2207c409081a151c24b840f0929167e13c8100881f0e3c1cb8027081610241fa83fb0d6a103c3ec828a881f153c1cb840b081243cc5f5813108e21daa117c38f0a9e0e5c013891707ea07bc0fe88df17d622ba0c0c4b1097e21d202ac027122e16ec38485ad0ce609e42058055030212c4495822f04da393c2528e5a845f00042a7854704f2102c206840f1c26129499c418193662674327892e80ab) (ReplayFast.packedGroup 6 0x39402b8059238234ea02cc0011a3a00f42e5870d0e1217c4978858f102211ec8aa9177018a051411282650ce617843698d3e80af019c01d809d01ca115435580010ab2153c2a38555006604b402b81570d62384c978859d102a4ce4926808700b214646ea415788aa0004386854f149250b430c91fb0612384a02bc12d00ce039422a86ab0e1a4f3c02b8a4902ae47ec157813a82af45bc6738ea909520c246cb80f52859015e00a86ab025a4f3c019821508aa172c358816525e2204440a915522ee4934062822500ae022c043815700b245bc6cb8de31b7a029c02384ee82cb45bc75440e588aa1aac00083a1072e03946fb8d21025a2f249e786b11c5a243c71c40e588aa172c355800107420e5c5e486b1056a2e4c1498e131a7600f40a1409d8d56000470185cd01ca09941358d6302ca38a404e8d2b068f116c0188142813b38a40008e030b9a00fc04e92c91b2604c4919409d807e38a4384932b00e2145c04e8e99020e04c46c9939d07d6488c37c8e9522ea148489641658002380c072826b1ac60594695803f041b01bc5e641658002380c355812d279e0832072c0011c06173435580e51a56116c096803102864f3c1068e2881cb0e841c7800101ca0a0470185cd0d5600fc0b28e91044238a406e8e8500e202740838131275a364a110c015007e0e742aa8215090601bc9a293a5029a50920b2c01507420e3c0008281007e1554358810302ca1844371848300de4d14060934282cb38a40008e030b9a0e841cb828d0566039c742932b25ad039635580e51a562e0c995812f02ca1ac45c54165a2de3a440008e0307420e5c71482b505264eb4504828b1b2604c46b140e58002380c22d8031183a1f2c35891771d2220442f881aa80770224033800107420e3c141803b1c063a341368b8301ca169c744845b2656111469540e59d1200047018e8d04da1744355870b0e1205940728e950dbe1b8409782ed04421e2c3d682d907d6083e290922282cb00047018e8d04da0e841c782831705039699585170df23a6201dc5470ab21254044800101ca00ec2f68165002a0d1c35380010e1a1c2c23e845519c6083c4c686b71c2e170c30686f91c350d1e00a800107420e3c141870d0e16382c136847d0d52305c612892908921adc9bb85c282cb00542a38559092a00041d0838f05061c3438585ef0b860594705826d08fa24a20b2c45508fa263201dc08901ca151c2ac849500020e841c78283068e00ec2f985f708aa11f460b826d1c3605946fb43478d9600041d0838f050602241ab854f072e382c136847d0d52305c61284490d6e1c1c750867701ce20bc87990ef21f22ca201dc4550075090601f809e80771a9c2e7820f08fa0004384861f276e204401d91551b5a105418884eb0ce9083e35385cf007a09b49c540e580021c247078eb90d5600f42eb8455041e0904991881122aa45dc062822509d60392120c5f30bee00240b28e34841f005475c80010e1a1c2c2f68ed1041e17bc2fb85c3042a38d2107c0011c1e175c01e9323102245548bb80c50da60892106d16f1d0903ae1378d52811302248b7820c8113019c38683a1072e0224075860901ce1acc8ce40eb8a2e0e741cb851906aa182400083a1071e4a6c28592470c5623dc14185c501d604447098df71c1e386c6ea8e031c2e0a4c2fe863100ca100412041118a8e156424a839d072e0d540888e411c6a38a4136847d0dde3012088c20f0222019419880091dbe04bc136869c822337bc0888dea841f2e3c5c08293068903ae2a38559092a0e741cb835500021c247118e571bf6396c7318e4b1bba397c10785fd0c6211f401e840106621afc65887fd0d9e1072044c06700020e841c783970112047431686970d661ad415a8283068e0d242078207089638a474880eb05262e5a225c493089638d422484a504da3062249c34508922e0a225c29308922e4a103ce231cae396c1038e4a881f0724000838f072e0e743df925125fa0c7c1aa8376869300041d0838f05060e5c15a84030e1237ec7098df71c1e386c2fd84a5041e0a4c3188bed18ca1a14375864b10110d1e00083a1071e0a0c1cb82b5068e11445c98bc317061a0c1a28e5a868f34846928d3b0c1e34da184c30918aa313a1a2c0011c2609b4766411d9c5a000470383a1071e0e5c3168e4f0d661ad415a8ea905063a94088c29304da2df2044c001074215641c785470c0e0224703850b278e12541418ea51c9e3a1423e826d170902266a483450646181c90880890c0601a493f87990fce10f431693c70d661124075c4a51d21022622884491a424acc714406780ce044476480eb1d6a022430383468113019c0758eb50a9e155428f811d25fa02221a3d3c7023b112474e408988a2351a033c1111d9203ac75a8089023a3b8c2fd80670fd21e6c1068e4300d2497c733420d8a9e15541064067906a10ec721806724fa37ca08ec01502223b240758eb50112000470f870d0e16153c38485550c0a24045e592470b863ba42e285dd1d3a04743f188351c86083693e81650a3d047601e915522ee031436a8224822303ac75a844f011204440b28e430002387c2e680eb1d6a4d843068ee329b6399a088c0eb1d6a04446a384531dda0474721935b01d63ad422980011c3e00c42fa85cd06924c741068347235e469a106c2650c36)) (q (ReplayFast.packedGroup 6 0xec02c808900fa015c06f8e2301362054926805b000237ec095881c813717dc986861e80c3018401d8d2480c3037c02b80890076016403e809b0002388c6fd8e5b1b1e4e5c2e6829d00c202d204dc3970a9e4b1c0358001013604c47118dfb1cb6356c2e6823901ba392c7278045285a005403580ed22ea064c955409b837a026c7118e5b008a00fc72582391ab5037e044803b1ca5015e044803b1ca600ec0448056818b1c2c38485e7268101f6729807d00af015c22d84551a4a392c28b925123a901f6711807d1c9e4c743858323226a1bbc731407d8a9e0e5c4cc40598076022402c854f072e394c062823300ae115422d807d1c96039469240c58a9e0e5c073831300ae0d049634059811200ec02c8e5b018a18fc72740c580b2153c1cb9153258d02fe99591e6810f474c4ed4059a2de015e729844f1c9d00ee04480670e1a1c2401d803d00ae011402c85e322225084973866d08f61a5c35880bf041a021c6b580c50a2e49441144087800215642a785470aaa037c0748e0b089e021a074c03504d603a4718812705261f0416a80050ec61eaa074c1230a0e074c6d840df9d7a113c754851724a24f42062cd6b089e359a05fc0570a9e0e5c05f803b00ae011404f83970a9e06f496340598076015c02c80c501be01142a783971dc2026c8798015008a00f42a78397026203b404181e3124e523a06fc0592859031602c80570a9e0e5c05fc06d258d016603380890076015c02c803d0742153c1cb80eb00de01c4036806b01d2079c15980bf018a0a4406f826d14423a9206fcbed1412037c59140c5818a366a05fc07100de03a40478059074201bc1cb806b056601c40368045007a0004386838f073a49b405f86950b4e183421783550a0e0c7c1bb40eb8076039402b40c5889e365a05fc3a1072e1c2435b82b50e760fac07580c5272e04c405f40eb9d723a8475e826d0d520b4a074ce31089e38b2072c0451799031635b9397018a2fc4631834504da12a46cf40c58ab2153c2a38555052252c205fc5590a8e126c0418c2517e20a4c76684811ae5016602280010ab2153c2a385551c160164043d3390a2e494470d86f91c2d01662a78397089e4e949634057807600f404480670002015c02c80bf010e382c68e845b1705021e0438eb91a663a8409685d108a204fa05fc059007a1c3438485e3222219b435880871a6635ac75082d11d79021e8e98b8280b300f4000870d0e1201642f191110cda1a5c35880871a3a381c6a982d11c25021e1358d6b1a1e359c09693ce80b3000404e812d00b2383c75c874d1d49016604e800104da382c703845b0b8e1b242fa805d2379015e01d808900ce000402b8059013a021c705826d1d7102760008d1d04da34da043c067011200ec02b80590002116c0438e0f0b9a00c40a18248810f116c35580010b8e09b48b78df717924b2435b80e71b0d016602c803d00ae1aac04380e70d6e2e2a043c059007a015c043916f1a260e841cb82b30ebe3482043c6ab08b604b460e8a110d6e039c09d405980b2015c000870d1c163ae469986a90ba204b401891a70f16206c3d682d905aa0fac146808708f64ac49878ebc810f012c107842a80b3015c01e85590a8e126c04180591d7234cc6b586a9090204b46128a1304ae1ada02cc0570106151c2ac849b007a000402c8d371a1e12045c240598d56116c09680588107000404180eb1c1d020e136826b1add016620d82571421015e01e870d0e161c242f191110cda19cc34b86b10caa015c1d08397056a01640008d211bee38e42728d5680b300042fb8059010634747098d5308b60a4c016811e8107173413583471a1d01665c18b7d08b60a4c69d40578002382c6998d6b1d7a38c4096826b297100f600083a1071e0a04888843e8077022400080571c163a242eb803b04ca00f46998457025a06e409f805b1d4245bc718403d87420e3c000828104ca382c2eb803d044238c48d387870d22020c75081c900b1020e8d68449262e4aa46cd4059807e01c404d81311b36166430085171d8900ee04480571d120004705803b00ce15642a783970a8e1c24041844908ae3a8469981c900b2021c04e851903c635040988d6b092e09ac23f8a98813b3af42a783971b3643cc254829503e22ab2043c6b119f901661d08397013a0ae4a4886b1010e016204ec3a1072e039c15a86171059020e04480571d1200ec033870d0e12020c34b86a30cda44ec75e4083872e153c9638233285a04bc0008e0b010635ac01e8709018a3af404e80bf08f603a43f840c58d6233f430c8a48817f027423d859b0a323a8204ed2250a3234cc2ce8ea080b300041d08559071e151c38480be80af00ec0338001074215641c785470e121aac04e845500ae01643588997010e02fe24b94f6810f021c41e8015007e0e742aa8131014e070c04d408780d620f202cc45500b20314043405980b217c422a86ab000202fc6a980c5807e153c1cb8233277e4b1a02cc5f108aa1aac386854f072e1c24041858f035611ec4089177028a099433985e10266172c01e9177044a455406286d31aed015e033803b013a11542e586ab00020e842ac838f0a8e1c2402b8497050219c43588059006604b40a180870be2167405f8d6722de355a043c0011c26020c6b9405980b234ea02bc0670076027422a86ab0e1a) (q (ReplayFast.packedGroup 6 0x40f211dc3fb041f088410b821904760e940e688c3123a23c40f7864712261cdc48c4207841e1b44103423b87e60ef410a821911f2247447886471232494c489911b0afe20e40fe90ef111a489c47d81ef047a230a110c003224e0ef411083f3047508861de83a7074223e411080a306e2247447d856f0e3220e4877924512150e861d083bd11f22474478840d1119103e07a82b287430e84489440d83d2054c2b786d1118610240dc8906874307f4446439da05241641358f6e847708ec05185bd0b5e085410b85c111f2247437086d120864174849866d0d620ad484b829311e908ee47c836906ba223447d818f04750e5e10b8219077e47fc8f583a486bf256c36889c0869319a41e391fe868f0f8c1e09126868b467ca56432b82b22262189c1fd03f625f203dc3bf0026085c109802100f647fa17bc2bd05e331fc169d0e923650b460fd8984859307ec43642b98b12006c010933d03c60fa407f425783f207fc44f4249820e08cc0ff88d4848f0b241678938847f07ac474423b842a086427942398026008406781511c4d08ce0f681eb10d908a6114835b06b2227a114c89906be2542111c8f904431b4448e420f92ba1b4c4dc42078d9e2552102ca511426286c3228a1c83e307c426984bd13ad07c64ee84bf15f5079e2c681e727be2bca0f3c4bd098e2bb20e1c001074210fc14086b101bd06f61f19466837316240934097812e04f20d5c3e901ea077a0cbc2bd236505962ed915c82af1b4c27c405b84b2016a092c25922ca016e1599125024a0a02018c03100b6118411f414386560c9c81f413f814e011c00a41338dba370c70641278ae61652091c5f90475047e02588810862179c39240ab8c6a02ac23c4015802a13ba08ec01505e1044600a8a14821b00544a440f7802a065a075c015140103a600a80f681cb005449140df802a088a062c0150d0d02fe00a948e816f0054a12409b802a4812041c0150b8500a600a802880cf45d42d88478807b113c98f85d28077019c01d803d0106026c05b8517017e031406f84551d31037e22a80c5230d02fe05b85171cfd02de1ce838f23a6186c05f92510e160e5c1fa92fd24460d2c73f86f70b4e14848e240b5a2162b540fc8a348137153c1cb92c70a3200ec1cb838f07ea2edc04d809d83f62a0a04dc3970a9e4b1c0df809c810745bc05a809d016a026c01e854f072e4b1c05b808281bb00fc9df408380de092c92592fd007e0e841c780010502186c2ac85470e12125c8d58083272e106a05ac09b007600f405a861b22de02fc022806f072e0e7404f806f037e022205bc70d101d02d601e916f23a5026e01e916f0136474c04d916f013b00f401d800100ce4cd434b838f072e0fd49118bb70a522a0c1b58dff1cde349c10293ce8137019c01d803d071e153c1cb809b07ea488c04e80a1037e4b1a04ed0d12859026e8b78397071e0fd4911861b017e01140378529013d0236022842a81134de41a78246810f172441c407da26210da01ec03d0076019c00083a10ab21c2c1c785470e1201f40468e3b266a1ad414180890136027404387bf092a02d405b84571cd60bdc74a40b78e122f2c5c186d104da3b4205ac0011c06383c22b810c813b00041d0838f05062e7c5bf845708a202741368e032536381a04ece8d25363a92044c0891a4a2e7c22b84511c964a6c727409b8002349c68e809d016e34fa046c001071e0e74046407d807a00ec000838f073a01f4046c49f063101f6033803b007a02341cb838f07ea00041d0807d037e1a6435a8283249600fc0418bf303f62a4203ec3970e12019c01d838f07ea1cf403e85dd008a1484217407d80ce0e5c01d838f07ea1a6496f809b0c0e182c03e409b80ce00ec0468397071e0fd434c86b50a8e156424a86b325be026c384870b1c761554286800107420a0c63e873d073a02d41a5834f00de4dcc37482b90a5248940418a9117fe2fec5f9836b13f902d66a48d2300f9026e1cb838f07ea1a643df80610992352496f807d87420e5c35982b50d6a00041c782830d2e04741a4811100f90236385870905da38ec0438041038a4fb49698086811300047238dfb05ee397a043c001010e37fc70b82f91b59021e8e782f705f636d202cc5d900b1020e00080831bf6356c1398e5680fb081c727406180de4b4a02cc6b50cd900f601d80590002382c739854f072e00f47448061010e2e7c17a807d1b81021e01e8e8900c20164000838f0a9e0e5c1ce831700fb06dc963403d800239cc1c7839d00fa49bc01e407d8002382c17b82f51d824f846e0406180c2104405f406180b200047058e731ca60e3c1cb839d00fa018417a8dc1036e379c8b783f51c620d2c9e5407d80e200047398e53071e0e5c1ce8317008206dc04f8de7225245bc7188d69279501863858397073a45bc0308e311ce60e5c1ce8ec5069a2e6a02cc0011c1639cc1c7839d1a6600c404483191d820bdc93d8b9f0f0e1a4403e803d22de116201ece530002382c01e8b7f04da09ac02c407d9a6639cc718805b011a3b1403e8086811334cc739809b011245bc718807d081a3b1204dce731ca60e3c1cb809b07ea4e9a04dc0c508b1022622b80c51d1101f63858397073a018628e861306961bda02ccd6b22223ae202ac05521d9015e0008dfa8077000401d80df00ae17346fd405780c2) (ReplayFast.packedGroup 6 0xcaa111c07b04460f1c1e182070e7a05e44c28971047f021c88d422380f647fc104863d0e7a05e44c29221107243bc16640fb91fa080c489407b877e47fc03d866501f61cdc48589070962244a07dc3bf23fe01ec331863d1ce20fec48e92b907be03ec46781ef03d2259c294889a81f70f7c05180fb06e6251c11f40fb8b5e170437083df0b6e1bdc051835704460fc203dc3bf23fe18f407d82cf00f6488441c90ef06920b1c48c434998fe21da14ac2951f460a4482a407b80f6220c16389c0868f0b0c162887e86571c247514319842a175403d8e96859f16f42d7821704260a0404891fe83ef00d48c891a6819f0b3c07d81f7019d0b3e07d80cf059e08a411c43138a520b22167c8f501f616f42db868d0b6e170448c82390cfa0f9c37b82cf11f50b4e098828085a323f448c82c511e90b262488d60848f23f40fd888c8473124c47e41f791fa246416281ed11ea08a446141d9848e0c4c44f40fb81f61cd40fb840c833f0e5c0a140fb87820fec48c93db0b7a16dc34683df0b8223d447d867d05a1033e06780fb10da067c43f81d907a20eb4067845907d20f9c433886906c20b4c88141d9819e03ec43682c908b2520442b40fb819e07dc42d80fb03de21f207dc7350472033c0fb885b07821c242db82170b82086418c885728d221a437b86ef1dd60e941f080fb03b2219a18cc0cf03ee07a442d41d9851a21fc2de85b70cfa1a347c18fa303a607a40ec8fdd10ae06ec80742d18dee4cea167c6ef20f50b3663f8970841f0d6416e8eb68413198c8ff40cf841e033c81d8107041251da15cc3c70f290a4e1f0839684930b3c1638940847f221c195843683eb085410c86e90dde08fc4af419f8026008414981f5033d08fe0c783e506a9083e2ba820f0e62033c1d08248819f033c11f4293842e084c11f819f078e0a0211fc21704260f041408142841f083c11f81eb09822372107c0cf020e1c2410b8219039a0ae410783a503ba3d5a107c1070b1200841c38e9f11e507de0e68709068d033e08380130042033c0fac34901a107ce0f988d510b6082447241f383e607dc0fa886c83e725f40f9887c838307041bc420792a20a4c0bcc529059a05e429085af002600942e0821302da27d20bcc2d1059a14a41f585af002600942e086e102d60f24230852102f2081c1078dcb1b9a449c1f3849085a314a41f582d1063205e4a44849086330b341e185211ab10b4616882cd0a520c64230c5af002600942e086e102d61484103848285a314a41f582d111790b361ab852907d616bc00980250b8207ec0ff8491291222f444d88570ade0f3445a88950a420dd40b686df1162118436782cd057a1402249c1ed118500f6253803c892307ec0f688868907083c7dc44618432084c965445983da07fc42d444ba3d647fa222ce9705690c662b783ad042e086410983c306320c5c365814f0e2a210c3a8938905010d962c481e286571bbc44d42cd83f62242149c20312b1091e1898203116d08a610a821707d2103a110c2530cfa0cba107c20f065622c2107c15502a625520cfc19f048e218c165887e833f21b44c082cd124905e6114894f12be0d9444d41438b82083c1ef85b70dee111411083e107c60f2c10a801b004a050c1b9819f0896230c2c288f5111a1bbc0bc8fe705220a4ca29444b9186223437781791fd9050e2e0820f07be16dc37b844504420e1c10c8213062e112c10a86ef20be050c1b18fed03762232225c213041e0e1c1108219062e0c641f083e3118623d447882c1123251142d785c10dbe059c4a24445841e0f7c47d435f8d5e4082110c20f07be23ec1af820f07c20f8c47a88c311e223e42c283b904410fc6377909907e2439a1afc20f07c60d7c461443f86b61dbc3d9843e86bf083c1f0835f11e910fe0a9830086bf0d7c10783df0796111422c843f0b8216bc22544598b5e17044ae844b809a14843724445888a07bc4ac4445841e0f7c1e588fb05ba347c478443f927a41dc4b4435f8b0a083c1ef83cb10960d7c4a786ef0e5e1a0c4a9435f841e0f7c1e5835f087e11140f4889a888b1eec42585850dde1cbc6858683115510fe10783df087e212c2c2820f079647c221fc5af0b8225a4026852f0dc90d7e2c281ef126a0d7c4b342958cee189414a82931f2510763bd90e088370ec4941441585ba133a1c7c4ff25450d7e1d8822184a64a0a107c20f082a16bc2e087090dc223c41c783fb04421ce434b835f0e12088a1afc03b088e1c242de82150426385c71e8e5f04d609b46bb8ed12376016423d84911d823a542fb858e8443083c1c783fb11e210542d785c1041e1c2437085590a8e16f439b803b0cda106c110835f1382125420f86a9040e397a20dc5af0b821c243708ed10a5a081a1afc5af0b821c2437082130c8e0d7c70b826d1cbd105610784151f420e3c38482190426106c18c83170a12356220dc8fb0b8216dc37b86ef06e62234776873703fa244a20ac20f071e0864109841506320c7c1b9820f0e120e3c009802507f61ce401d852d02d91056107838f07f600ec38485af0b821b7c2968738841f083c10b821907820e94001863d091a0734206c8c303de244a1d0c5890b2908f610089608477080443042218442270432489a88443193c32389a4841f0884107823b077a088c2d785c104261b84478907f04da)))) (q (q (ReplayFast.packedGroup 6 0x132688789d0898f0dac87f44ab8c6e1286057847884f312ac13c84a0897f30dc1ae8c32895709e4255419d833a065401444ab86d60d9c55b44a1958e0da4637449f86c62eaa24bca3b14824fac512449585c20d52249c4e70a3d12461e883db2501120e8b780e7227d118600f84e91fad009e0c7802688b3198c892444b85ce0caa222c58b07d243cc0f1819301d10fe60f7820107f22782221d26320b5103615686630e661c7c1c9828301460c3c717440b8da650ac377835d260d102604393ea880f31fc51c4405896a2bea201c62918fe2bea200c6ef242a50aa150c683054231fa1fcc9f9088208040fe89c685d30cf417480c5056905c600c800d02e10bce3cf83a9079e094c1798d1e87e319d47c243d5a26243da1e4c36108410e8689893ea85d31c2c1744295852a1d1a1cbc2950e910d2606d817726790d1e30e870486730f841df825906724c4a1a2c6cf20a64d1a18cc2e11a9d0c4e05e914286134d7c898942a860f15cc13d42c98d9e222a14ac2950ac6101c202820304020c1c189886f0f8622d4184884b12860f9ca1582c912c50c4e18383e306130c1ca408295080e10143e1884b28560c1c0fe948911390c1e14a81fd040607bc2b18407080a235c444857f0f861f1442588432856234418388ed0776446c884935f11961b2c47083bd23610c1e14a81ef03fa222410188d7080e10143e1884b285623441b883df07820fe49008733119218a447542ef87d206ac07a802304b206246eb4295852a245216cc15306d2445a168c25301f50b360af82c701d6077a163c0f101da00a2161c0f128f50a5629384010806148414a82d908f60b449629489059a146428d8e710586259449886ef017a42849ae8f7485870b642b685290802101c16382ef02aa13dc3fa8407080a1fec2c082c313610b4629482d1060e0b1c0aa82ee860f14a4290830685a314a429082d1060f22cc0f488e085a30b642b68401080e13dc3fa82c705a20b0c47642ef858622fa163c2c70b0e15d42ca42d185b215b420382d085b314a429085870802101c20282cd024e267c453856902aa13dc3fa830713350b4620282d0859b148414a8737058e26dc29382ef13250b1e29082950e6a0b1c203840505860b343fa87fb0b0226c2166c569052a14a4200840709ee13d40aa86cb009a22fa14ac2950a4225e416682c3130d0b362c385750b2a0a54293896b0e62260c25c8972852b161c1668529052a0b62183c5810ff50b3616681fb0a5222b2166c4b905990bbe25c89ac85b307ec29088b2859b149c29482cc859f012c3e942c9880e101416442cd83f6228a14ac2cf24720a5416642d18b0a1fea167c1fb11750b360fd88be859331fc2c092cc858f15bc2b489ba858715bc2008407268e1b3c8e44297905e1c0a14ac401080e1b3c2b391c9043d0a4e27d853709f900c6198803084f30d841b1835d1571091e2ba872481ef162407b81e284770eac94842398ac24e8ca15421983560c22092c12502a60564572412595760554640408b88b6022a009c0130249085e0098218827f004c09f42138026102a0cfc01304f100560098014823b004c08e4179802639a207bc01301ed03ae00980ea81d3004c07440c58026031205fc013017d02de00980b68107004c0414029802600a20a1c065251103ee1ed9100819f162491c4013802608e400980fb0b12050c91c80cf2902091a0a1c0fb002605e447e401381f616f42db814304ca0efc10983e3033e0fec39b80131d3e246434688f50cfa396a109c0fb128e14a444640fb81f6244c11d82130286032c48584b1120d084e10b8213257e050a12bc253054509262bd872484871aec31986bc84670b9ca354229808a11ac106408b8256022a10cc1cf016e37c210ace3f093105ce0b981e908862c4a092c3e504b20acc1218709078e049405b81cf1cb104961e3870907ca09646f882e9024904ce2bc8132841715b4204406188de0182104c44f0ba5081e2c292368157122c05541f5876e0bba0f9c29d052d07661f2904083870ec438940d187b6369203dc001060d00961ea8d0a80430f7c156401b878e19a49f8401391e2004c104820a8027006c4788215042e08640098387077e0f0c03d8207056a19dc010802504520d140bc898511aa15bc9d190f8804b52040f940218592076412b822902f221b2009d1ff0cca18f410b82130502004c01080d1004a01ec1148345059205e44c288d5244207d403e40258026009447a92a507c2070c14942238e6e39c210cc01b11e2088c1678219063223d210cc21900f5088e10a8217070e0efc222807a84333a7c0f9407b9282080c0bc894c803723c4146807b00360b42105c3c70896086200dc8f100f6006c07d4209878e08220a2c0cb1a19006e478807b062623c411193fd02f2163434b85af0026075c2c48595243215c4478807b12ee084c00d81070446004c01282d90f561ebc8bb8785041606840aa816d1f5a05147e1401b84460a342de85b7042a006c01080ff0d2a0a52111c07b044608cc12482c3040621f49fe8178849301ec111812f10d908ce14683471302092443641f383e608cc0bc88d4844701ec10b821304460d1416393fd02f22614166884b1076488488d863d21d62542163c2c723fe0b3c31e800304310b1e1e3873a844701ec0e682230e76086610b8219019e) (ReplayFast.packedGroup 6 0x172495283bd08e62c0c2098b030cea05bc56286d302b23f02121d12d248e090a239c473090712bc57b4473895e2a6c3be8abc810f0794545858709da148458085f1161211cc8688ab315f6021c9a344738b0e17c45848af30a422c042b28a770b0a2bec23985a3268e20e487787fb18fe43e421b924509be2acc33b86e915a20f8498985d52436149c241859a8b472c2455085c3107243bc9228ad11f421df456144ed83ca2a2c34490d1037a15542768aab15da2bd41ed85810c621cb2276d0d1037a075c27685a3077616043ea8aad107243bc319468983ca2a2c3448a6f0c5e2bd457690f70c63212c41d91090d9e18c2344ca8b0a4e1314a16462f8b0e17c62ba87350b29168e27683bb21ba18ba276c4b315f90d262b5885c83cb0d2456b81e5151615b42d18ae10776161c2908adb09da4d7c54a88390efe43bc56c84730b02491463f87fb158e2a9c26f948907ca29b487c84370cee1ba489f916501b6081c0bb852722de147a276c64f017a148456d856d0d9e1c8c105883910821fac56c84730b0213b21a4c1e515160d2429088730be21acc10f883921de522434492450d3117c635080cf10e50d260f28a8b06921a342f886318a422bba2f8c0cf15ea434455585f1043d167612982bd28f90d265458521151607941a48a8902e652242ce90d1043e20e48778631155a49145524631843e20e48778c7f150d16769fe8a8e869307945458173019e43441a48ab529121484552859d155e1bbc3679456869305cc06783490c621a3c63f884b1076087c2908a9c8d1f021c3914631879e0eb455185810d0631fc12982bd01f6213c42980db0f4a1d4c8f6829f032e0f9c0f98ad286932a6c1a48afc8b47161c91c43498c9e1c8c05e87e11081079654283490d1e2b7a0ccd1ed03ca4cf41c981990326168a1a4c6310c7e1a72151c3611af2214c3a9884f0f4a21343de86ef08420dfc1be82a306920cd2344c1ff139d18c6545863115f6149c2578ae88c632a2c34490d1291229ec1d6863110a61d4c210836114fd18c670c86308d6707fc4ec46a183fe277a34ec1ff13b91a660ff89d68d1f12cc56c46898d122b5c346c1ed14dd1a2654081ed0d1116ae34685ab15bd1a3616282c115291a2653b84b314e10cb619682068d0f053c9c44685a91220da1d7c58b075d0a3e2c08c7f24260a3a339c8b5106d19be6a581d4851f1bbc1ae865705ba0a3a31bcb050c6e2bc2335c9df096a2bf22e4c5c90cd61ae43028e830c5519ae8d58bf68cbf46148c486bc8cbb3a2c3e6465787664a0a32ac2e1063d19463778f868c970f1c3928e0d1c5d190e8ba8321226d112e12c83e5089518fe25984cb13ad18e6566836115b116762ce8aa68c6f12cc57c40bb817602f44e445558cfa1552319ca71258a066c318cd79159918be2598aac849b093490d4625877a200a30bc25f0051185612f80d6854b0a0c15287248c230db49bd460f8b6223da300c3e304b217de07a8ddb035501e60d586190a9e03d41f481cd0cde459419c80790d124a7204ac1fd0abe02542fb88b50c010ee61dc83088c0308044ea405ba2ca02dc1e3913d00b5157e1fc855f0b16186404a45fd816e1162277c0ef01e600a206bc139027600fc06b400184b245f46f884ef00020ba22fbc1fd0bed17e616080fa812b02540fe8a848bef07bc53745f1907243bc63f8aec83cf07f40f78a68812b02540fe81e68bdb1ce47384095812a07f42588aac8b5f08044e640958b5e02543bc855e8bcb08044e4455f83fa17b220bc4c32859025604a81fd0abe12c454d8afd082e165a04ac1fd07f216bc2f683e30b1635940f186c503260b1c05b813d012a17922f6c1ef096229c22afc5af29123e842af81ef14d629e48a3883921de31fc53845c98b921af22f3c17125a1179626184b115c5176e12990f48ba70f6c83b45cf96ca12f45af45c9a356090a2e3c1fd14e1170e550872316111706544815914f916fe33d8b3488030f5c20042d987660b6212bc2c104ad03de1f380f688b30f1c22c409980d60262140d31304b20f846f883bf050116f64138804838f06840e342138786084a2ddc0db01f516de1e386630e4916d6063813c8b5f080c2d742bb8576331c25b8cba8577130c15d45af83fa2b5c2588ad88b5b1914755425d84b6097423c45ab857a2a8220ec25308390ebe05f81e285e30ebc17841978756065a2d2c0b70271168e05b8286883b0edc16e841c8b3f19f4669459d86c22a92211c4230bd9117e001845f1be1166e1a0851e88630114218457b8af61a3a018c601006113ae37986f509d51666301843c8b2f50ac566457b84ba25ba272c4e5025a046c77d4337a43619bc19b857a84670914119458f8e3a19647eb457b87c20964195857b0d121ce22bdc3e104b20efc6f083a50d161ac441345698cca487a22fc63d08bd15863698b74850301ec14045558cf62ab2275c33b09d515265479347151115062a092648a8f37f411845378732053404d451d87c611042cf450b86ee0fd2284c5ab0c5d140e2d585a7241108ce37a8350832b065411945019c9a0a1a27dcdd3023b0f8c2c581cd03c60474057851489ef09641df9413229913ce2d3863884871aec121869489df0a1c2f2828089d7281404144e787864452272cf97022a3c7a269c04525cd133e0e78dba82b7056c4ec81531451)) (q (ReplayFast.packedGroup 6 0x5dc66586cb0b16078c1c3866083e720dc01081fb03e508761d8865d032d07ce45a84b4832330f417b8cb280430194010868482f707ec5604101857a2e6206ac3e7058606440ef40d181aa15b40ea406580ca2f8a012c2dd289e0092032cb89020203441e0920106ae088c9c083e1287a06845d38bb3054a1bbc1eb817b109621343da87bd066a01940bb81ab07e21b5c369852517b905ee21b8441163901965d983d70dde0a944888ba706660cd411a817700ca06ac58e83f102f6094415982b5227644f489a822d043a4092068cb891732040411180d106e60aac1e083f507c60f2c160867d04a62ecc58e86ef1af20edc2c281f281a32e245cc81010446106c1b8825301a20fc220dc22302020f049c083f507c62e245cc825307e32c745d38bb30b0a106a152cba705ba2eca111c3c9116a04041e4822301a32e245cc8bb301a22f5a133cbd109662f5a0f9c0fb109e1e9414f81f30886417a12ac1e9169d088e0808fa1079204041f883c124020ddc1f881ab01ea0a9416181918322067c09c421d84aa041c10e826704d2088c7b481311e390fc608083f1153e2ff45f7805507c60f6ca448c0705ba0d6c2c581e302ee1bbc86c43f182020f041f8849d07c6142a068c2c104a61bbc16f80d0896b2ac4567823b15f112761b383f1093a07a459c8b6b169e08ee129823a893b0ec453a8ab1159e161420a43f1a9120f261ac8a8a86cf0d9c560437d83d22ce21b3c1e916890d660f48b1c863346e481042a5854a522408082a507c60f0428542df81b61b12152cb1d03d218da080c10117750a5e2c082d08477160432b421186fa1d52080c101042207b445a8b768443160434190ef0f4652543b74211820230bc635825304220eac0f68b7707e207ec5824101844208ec0808edd052904061108100847708841d68bef079e08ec6038c29079244e211dc22104750a560fd8a9e82030fac080426184c24502110c221116a0a5a110c299075a27c416594350f9a43bc14a90ef0596088470c8cb28533522414bc3eb074502162238084852b38646304211858a0af461741e5842202ec01c83c700b6198c0f6829503c909d63da82750e890a562bc85b70d960bb46c48663052a192c1cc839304b60b340639432852b0ea45a78b39051f1bbc745829683cb0bb46c481e529020e4c14385010506031c2a386b683cb0ea45a78b3916e23a2c3d981e484eb0944152421183da13b201cc03903da02ec76e8b1c83eb3b745a241b18f761ef43a2884d04a21cbc33b801c80732e645c481b103ea0a3c1b082bd017a094c1d6856d032e1f343e78299065e1dd43cf821105be1a0433f81d5228609d43268039052a1e1c112428f98e20f1405e8253057a0eb42b683cf06260d5c6598c7f10961dd43cf828f0e890c4e0cb87cd21de31fc659428f85b619ba0fac1b103ea301c1ac82dd07520f3c14c87cd23660a3c61441f583620ea41b381970f9a43bc63f8e8e836302ec0fa823b03da094c15e81b106de0c4a0d8cb4503621a0c64241f583ea08ee0f69489165907d62b683cf057a094c05e81f504761f3c0cb42f387ce353a11dc2bd075a1dd417981d480b7016c5e841b1a20e52142be85ba80b702ec02d81b119b2336c1dd823b16b220c486e8edd189108ee02d81b119b633641dd86450ad635c442e41b180b61cfc05d81ed03620c6411d82ef16f215ac2d684cb107108ee338894b047615ac2d6883921de386483c82cb185108ee2598d0483632f8c02d873f047615ac32285ad107243bc70c8c61058a12d40d8907884771274636405b977602ec5f1823b09f6016c9354313963a0c4c5d344fb83da13b45cc8bb3075a35e41e4d0e9079113b6a448b1c86333b745bb423b84762f8a189c3e7063108ee11d81ed075a0c4c4f8802316390c4e76e831307a213b41f7431385962e2211dc1ed047604bc3a084fb13e20c4a27dd107290a15f406d810309f639d483e449d820612d21f8c3d107e232dc1b0849c87e3441ca428d030afa036ca3e4313875a0f441f887cd21de386463087cf0f3e1f3487783d10cfa1ca46888649062508ee1d683d116722cb4162867d0c9202f4a1f879d0f3e43bc3e788290e521ab411d44fb858a19f407d84b304a630a2276c7cd099743bc70c8b6a896b19f4162907c89070ecc736440587663abc3698e3687e308ec1f782c517dd016e0d583e901ea06140c4805a872f07943bb8eae854b0f1c15241e582b20792111c39726a1083e0ae816300510796369820e825f0b145cc40d5817a304205dca8b03ca021c1f89489080a148405d8acb15de2bb4241938515e902ee1f884050446035439b8521291202ec241866b096a1cdc0978f6a896b02ec4ec86cf096a371c7c244b58ca2273a241c4f10e1238742ba84fa880b2a1424184cb0809120e31f89dc87e313b425a859b0e6e14842c389d70be215944e284830d9e4d1c41c90ef18fe507c4e589cf28023e8406a80bb07e1166e27684730c5e1594322856b096a27144eb83bb0b35168e1ae8ea6896b07ac25a8a708b3719ec42e456593be07ac53c44ed93aa07ac537448394e607ac4ec4473a43a2772121c9c703d62992043c1e51516021c39b80a304860b261f1948926220fea121c527285a2a1439b85870a42149c32f923908e6500454782430592120a239c7370b0e1484293865f2472) (q (ReplayFast.packedGroup 6 0x110461941f59b0614ac62284b7188104ce04381fd14f5021e1108441012a088404381f5043a088c1df83e307ea39c42c680cb0e7215a48908133254d088e2bf86c501b6088c25e81fd1585088e6438bf90cfa094c2fc4221810e080c10e8c7b097a31da10ec22108820872110c21d010e080c63b84b70a5631d210ec1f5043a1de41f180870b16025436281e31aca03b40c980bf033e04f4022851d09320e9c2b1863d174631fc425883b0e2e2ea210ec087040607f455c41f5840207d40438203088228920fac08703e908566e992ba83eb07f42d740878406021c1fc8d8303e9083e341859e83eb061c012852b001a024c15d819f027907961b19428810f080c0f2808703fa2a043bc84bd1519077ea448ad0810f07940ef820303fa158c0438ae1077631fc425877510764d1c38b871515b618f436584b715aa02542bb8823083e27ac2a986870a19021e04a8a8f18fe214c425883b03ea158c1dd87170c7a152425b83bd07c60f6c0e68087041e148c54b420f84a61f2416d820f10462a0a107c55904c507d61f183bd0b1a1f6a0f2c1fd150d077e10181df012a07940fe916102ea07c20f2c0950ac6080463f884b107607f44ef89d107761c5c1f1863d268e276425b89d313d6107c2a089fa83bf08040fe89d68323032c33291ef028905ee1f5836b0c7100e606583c30cca00e2043c3c30cca4fd40628393010d057e01f9232825f032c3328215028903ee16e83d305f901469f586d502b20c12010c00f2519004e010805102f6004a032c0cb0cd20a1471f93a880a3004c028877900c903ae16f80fa818b031c406408784b60eba009c08700250226044834a810f07ec5dd405b977604bc5f1405186b2004e010805b0cc6004c0a293a900a248d49cd852b1515014602d80210026051433193a900a24ec489040138042016c1e3840d1776008402d80870026198c1e381ed163a00e4063802480730a1414382270726096c07581e303be152c078820f0a6d004e010808700b6198c06282b90436004c6c482ef007215e40af8c79193a2d6437783b307ae0b740fa843682bf016c01085b70d9607b45a78b6b168a16041d486ef05fe211ca1740398042021c06282ef00b6004c22c80b3007207b45a28b4f072e2dc2009c01301e617f410b844a818b2eec010805b0cc60794062825b07260e6404383c703da06440af82cd0446003405b41e59776008402d8087043a06441108663078e088c05981e5174d088e143839329010886a448191043b07b45dd41e583ca32b41cb8cf683eb09d4425419196b22d8c0f28b4480b7016c032802102f719a4065828522424e54099c3fd027903462d3913b11ed03162bc864a80cb099c5f1405b80424a1402d4039993a335c6c4823518f10096a418187058d008601c81a100ca00841e280250cc21b2c0ba80d113e6031470a40d1a91204ca062c1fb00730084032802502ea03146088a9f030e07b401c8b2c818b0084032802502ea04cc06280d115b90316099802100ca0f1401286610db21b6c36583ab07a205ec0fa80c513e204040c887d107dd065e3a79428818b03d41f481ab018a04eca45809301d505ee1e883ab026600940328175291222d456789f31562094c15e819715f208843e640e387ba094c34180e30e8a0cb4153413380ca00940ba83a281a3061c01cd483058e024c064813c804b01940128039034203443bc805481a3009460881fb00730094611802100ca021c0528039182102963999442804b0194012877900421ccca218359017500960bd8065004202940128ccb039a1c2410e8c9d07ae1bbc2c583b7044603440a7815519ae15e470684e30266194c2ae84a10271088e3b990ef10621caa10ed489014905ee0fd80a500420f14043803903ea05ec1b0821d1dba316a10ec3d10756094c15e81970f9a088467841f585c252140c582c306de03b410781b0814b029441b8ccb19a212bc2958cc0836337a40e540a5814a20da010cb89174e07d42bc802100ca1a5c0d883eb0ef21ccc1e080a302ea0ab4952915727020d5c1e58bb30c7a041c5cc86ef05ba0ec412985d30ede212c3dd8b1d17a21e741998585017a09dc11b91d70e5d06c61118d8924ea087464e82dd07620f5c41886ef052a31240d5817703620cd214ac6ef10620f5c2e9884b1a710956077948a845b1be481240a5834202920fac02100ca07d439983c1014605d415692a527020d5c1e58ba7045a316c61e8c67017a08d616e8404845b094c1d88bb305ba1dbc3d9848317b907d60108223045a31e411a8c3503da07d211acc7918e20f341d58d8904a60af40cb87cd04423212116c2231b1200841d89275043a335c64e86d302b20b7418087b3290222d41e58c4904a61dba10ec02124ea087476e8b98843b088c6c4821d0625088ea44927483e7133c0cf40a5807202920bdcc9d007232b2012cbbb00722f42010c06502f61de402a802100ca05ec0ba83c10e661de401285790e421b2c1b380bb07620b741eb92a506fa094c21f402582ea0f04399877906ce0f5c05d83b106b60b7495286ef06fa094c3b780250f66120c5b8402180ca05ec0ba80bb0ef2008412a417b82f60a54608417b83e605ec63c41f383e62b740108c9d106e019411188b51891088e37783d702a60b741ad83b104a6174c3b787bb0ee61ecc19a80d105b2) (ReplayFast.packedGroup 6 0x1b4c5d441ef804636020bac1191f2905461d08436828b008c5dd40eb86ba5152052c2c5054502561ae8e8a810f008c3d840659766008e10183f900ca22d4011927680cb008c0fe808707f2025403283bb0ac6029407581450d8a093c0768193017e067c09e8045093218f438b883921de0bf453d40eb804601940fe8238814b008c0fe808700ca1c3c0f7856314d20c2417f406580460fe404a806501d622d401183f9012a019407581fd014a021c0a8812f02ea0ba455a4151804607f404383b3014a0fe404a806501d62b8455383db15b2522463f8ac710960b743a2821304a20f1c9fa40eb8b1a20dc0ba825680cb008c1fc8065116a49da032c02307f249dc0a8948900ca07f4075820115a103ae0fe855501d608060fe8087040205dc12740eb8afe2a945498253058203aa032c0a5012a163473880650e7105460fe802307f249dc05280950b1a2b84553874107b6100c0a894891096084c563402380460fe2184c83921de31fc2e34239a91208e45634305a9123262181c1ab0c32153c0e683390c010bfe8a38a7885fb31fca44859685d32bf45518c7f2912212c2e98ad285770ddc051425b8c160d42127c3e3049d095e0f7825a846f0e249304213954e2ae483b8a94841f19a49d441f181ea0352043c1ef010d06462a7861503b10516078934900da04ea04ac0230129021e052808714d500e60c8820f1675008e295821300460514109942d088200e41098237285a008c0f882130072080c6208629109620ec88d8257057508de1018cc28427084c01c844103de133411b42138072080c25b84cd19a50516177942c807300e40a2942c8073008c0a2803903de0bf20a2c203004607c4176812f08820aea04bc36f042500e6332814505d2025c06582ff230600e409c813d08ee5032180c5a70b5248ba17fc665028a0ba406593aa843b159c10e40518766014217bd27707910ba609790fc83eb031c0fa42d9839e112a099c1331869029617680a485731c242c7428f87ca0ba2134c33f09d5047608e86c484cf073c23042578406095c66e84bd19a9095e947802283e30bbc043402383de07c42988023285a008c25b8b1883e307bc01181f11615083e0c885be83e3008c134820f04ae0f7c0c783710a564e041c4834f0dd207bc2b181f1161e50b459086d128da20fc3a78b1b0e02056422a821c84af008c13481ef03e2095c1db82b904cd09a6107802303e20f049c0828f03de09a458d428f83de2c3a134c40b1621099e5ba840b16a1095e5a48b4307722cfa10ec6d527d6471c27e420f8046465a0c2c7330309008e292802284030d7416e8400830b0f043d34023804606141018441199212c466741858046080c2208184831335b441c41859dba099ca448491030a12c46068c99083a31120c2ccc7192e302c11d8c428047061401181890882080c10081f1092e283c51289ff1072522476e8a2d0922176c50f4189840608040f88175141e289476e8a1f080e212c2e9948922e506160118441040608040f88a0f144a28fc2bf83b729123b745168415143d008e2208022826b0f8c1b893810712353a011c023026a080c5c894890406021c0c48ccf030a08720c4c087040615fc0c482ff081230320c4c20f010d04d60118203291204d42bf808707660624a4083870cc21b2c1078c0106ba0a3a107c253041e195c64c420f98fe212c2e9852b096e32520c4c57f010e0ecc0f88c3717d2311c16e815929020e1c33086cb097e0c0c20282690cad04d6a44857f010e04d4a41948101b60f2c107872d1096213c3d28189182612f460641898ba6095c64f4185981e174c64d4135988a12f46254023804606ac07a8189030a04d20f8c1f105ee0b648b042f785da0b6405281f10b1a19ca09ac19f02690b6617682f7010e0b6407a802302750bfe1018c1485fb130c25b8b5e85ef07c48cb42d985da07c48a282679dba021a0f8c2ed014a07c445a82f683e30b640f882f703fa0bb40528095088a38041ab858d1c3a099c2bf82fd02d210942bb91630d9608049fc89ce85fb179410083b7139e276418489de83e30b640fe81f085ef0b6493b42df8dde1c1216cc2ed287a0292166d131268d0ae658883091635099e1f0836d04ce1892153c63d000604a214ac4ff0251099e700873c804706ac0c48185004603d41f4809304cd091624986de8187091424a40b184be03bc23b80c3016109de2a1941c84eb026470242678c2e375a131c6ef176907d612c83c329b90296052847b0abe021c2958416814b07bc05241e7827604e4047819e814b07d41de808704c60dcc1fc81e70b9e02945b38fa107ea2d2c1c8942b109620ec88493470d96501c5b041e786e60ef40f380a51f420fd42958393285a4fd42928267096e2cac5a683b916d1099e25b8b6e83cf14aca1681e7046d098e043927684b707f453c4237896e2db20c8c6830cfa2db2071cc7f1096213c42887a50f06038a04bc0cb012e064211ac13d044f04e4111c06b013d088609c93ff027908764258c7e83eb021c8cb41e7897a13345ae41338266021c0f78b2e8267079c043813303ea07bc1b983bd27022cc4894839107760c24a158b371096059c41d9431063504ce0f3808703ea04cc0f78b3c826702940f7813283eb021c0f782031665079e04381e682672cec25e8b34810f080c043813303ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac29782bb83f62772150c2bb05fe1b4415089dd06d2054c2b782d1283628ca168c219291227ba15dc2bb14b608644f782a113ba13ac96281771f42042451942c5a48a295a15dc52109d50a8610c844113dd086627581e90a5227720c6c73905ae224c1fd4189892207ec21240d98e7e016c83e40a589721314663401ba91206240da80d9079e006c0c68219014a2b2210cc1fb01b306241188bb680370b1415d81890b12078406d81e307ce0f2c0da82a1096638642c088531b321d4c1bf83ef00360d84650401b831206d42c481e307960f9c16282a1057607841c986970432036411881b900361cea150c0a51945006e06d8e190b020a84429859d1b321d4c1bf83ef1fd6006c1938c02858b0aec0c4858903c2036c0f183930d2e086411881b5197a160425982d119760bbc60442bb831216240f18393046206d434b82c5057632f42598cbb05df06e400d873a83130c34196818906260bbc20f830303f6120a0c4c30d065a06243d084ca8313004c1a5833f0312444a186c01306961a5c186833f18fe212c41d91130bda0c4a186c483058a004c34b873f0cfa0a3473c42bf879e029215dc2c505823022156c6a720f9090e2d082ba84631484a4492c50882149c0bb81bd036a08c425c8a83178a2eb40848bca84632a1c5e18bb106c60afa108c04b027906d6290852921a208c40da8243042205545564243846206d429490d102aa522455242118462084416688068463434462f8527097231420dac2110a5243440da8aad268e1b3c41f94890e9e079461d41b5842214a486881b5268e20e4a4490ef100e2a920dac67b04220eec2b3820509e2036c9628177268e1b3c41c883f10861fb43b887f90ea213e46c881d50a7a14e425684b904620d8c1a281b500ba196a118d0d12912149c61c4211840a06f496281770a52434434b8c69156a31940aa81030cf6522461f8363100e1bbc42687710e9e149c28d8519036a1c1462b84532189081629490d1040a52241088aa50a4e2aa430e83610dde1c1441790ef100e2ab2108c1fb040b522429490d1154e30dc6228807109a1d3c2938c4106c61bbc1a3410986c604220b5c1fb0a5202ea089c6cf0ace3462084c6ef07ae1b3c0f289fd042220ba07ec6d10d9e2fea066c1eb082d01d60f5812c808f07ac1b3402b855a073c1c681cd07c201d408384ef01e601fc015805307ea011c025819f0176466c0668d9d06da071c0e6852105ed03360018db31a2a36dc354830880eb0e341f083f5000618f4156839f071a03f422f8df105060264715811300e601d403b80cd061a07348cd8242819b37c406680030c7a0e7c1c68283039e155c1468e551c7e08c40b5880b0b8a0424085c1c70b8104260018daf1b6636fc68a86a70212246a07ec1d1039a03f415680030c7a0e3492d8541091a158408580030c7a156c102455f8c8e281a2a0c1cd0aa10ab62af83710a560e7c0e683e1055a0ad447b80752582316430580530096158ca1642ad871a000c31e85290abe0dcc295839f039a039ca1682ad0c5a05842b18e511c7e0a0c704826d08050ab62af852907c20dc41b982ad039a15022b1c1c90f11158639b92a48513014c089839f071a000c31e82830511157e1f0838d07e9153e2a483cc8597051420182cb07e1152e2ee85e30d7915260ff81448a8f16e43ae92ae8a871aa435186ab219d15060968401080e3914032446d819612649cd92a68497023c125444588da0114217430988ae1502061c3e50dea030a17fc44506122d1c2a18c9305fe06f463d42ff888a07ec17f45438a862b0c1848b47088a52246398c870a4216049fb8c8c8a8714a42224023804634f2152c0230549016e011805a8203008c08040138046004a05dc023017500f6011803c82c3008c0b0454180464a1a29bc0230d8d14c6011885e8a3b008c4f2450d804627c20bec02302f914060118bee89fb008c59c44fb80462ac2276c02318d9135601184d489d7008c52f44dd8046137226dc02309b5138e0118c3c89b3008c63844cd804632b2265c023194d130e0118cb8897f008c67444bd804633da25bc02315fd12d60118cb48963008c63344a180462d8a24ec023169d125e0118b448927008c4f644918046336a241c023198111de0118bfc88c3008c641445980462b02225c023191511160118c8e8887008c648443f80462b3a212c023160d107e0118ae6883b008c603441b804630c220bc023165910560118c28881b008c611440b804630b2204c0231515101e0118ba6880b008c5cc440380462e22200c02317c90ff60118bdc87f3008c5e843f180462f8a1e6c02314050f260118bc68773008c26c43b3804634121d8c0231a010ebe0118cb28757008c5eb43a9804629821d0c02318c10e760118c48872f008c67d437d80462be21b3c02316d50d660118b788697008c676433f8046339219cc023148d0cb60118c528627008c60d43098046323c0f482ff8a522b0a17ec023017607ec0f48b5716aa12cc5ad419582de0652174c02303f602ea15fc6ef0c3a3b4a15ec00f001a07d408240838e161c3404142a380463e3212bc0231d9d08e61ce826d04de3d82109c0b70279080e1018b430d9e2d22101c6d10ac108061008023057d04b60118b1c8237046c0968ef48403008c51e8a19057a288a0fec1fd17c21b445d241fd8d9e) (ReplayFast.packedGroup 6 0x741f0946721a200043748fa12626494c17f807901ae06345ff8437109620ec884852f01f9063617f86e9086e493c5d440799f42007492982ff07c24c4ca3390d100021ba403c80d796922c94889883921de1c9c5a040799f42007492982ff26260f84a3380010dd207a456282031521007600e8fa1080d0076103801d00020f8403c8e65035645b4207407d88ee1c8c230401d80fa035c00e407d803a0004374840307e20eec2b7818d0c8e1c5c03e812c840f007400086e90ece04b2101c07d2225035620383690811007600984008003035400083e128ce434400e837103e32a3c0f48b2083b341b434d906e8003148400040f58aea004a06ac01d03b201e41b882f680f303d40f8807901aa18520ecc371074d035e3878e9280031c3c00e83711f4205bc33a800101ae076429b82070406112a103cfa10e1e14dc33a837102de05547ef41f187ca03d49a48341081d076606b80011f421c3c00e867506e205bc86881d903e2080e0a98fde83e31c3c33a8fdf02aa0aba0ecd0d101ae3e84387819183d2080a06bc0011f4200741b880bb102e1c3c33a816f0a6e11649de84b6800300741b882070812081c00081f1019307a409640018002073c1cf802b01ae12b42d24001803a1c3c10387391f420dc40b786750a6e03240ec83f307ca064412c8001095a0e9417380b683b337340a984f081af074401580d683233e8400e8207033a1c3c39c83710cea0fcc29a83e50322076419e83a5051e0ad417386230d62108c27741919f42007410380c907ca0e6412f80d701b60aa41aa8255080d03261f981cd01ea186416180c90321081e00e80518e6e43447d0870f0cea0dc40b7856f06ae0a34083820705fe1b448a388430ea24cb402881591d5e3ec41458344840f43447d0870f0cea0dc40b7856f06ae081c115833783d22c6a157c1e9168508ae8688a73157e451c1ea8af6840f43449a3883921de081c53290f7150d081e367834502aa1aac7d8419d84561b9c021813c8193085c19b401d855e48041c583e507120d3c00e83c101460674064820706b2063c0f48424840f1cdc5bd818f201903260ce80c9055e48041c5924901b60f941c4834f02ee007405183490e6e446c41c877f040e2c7a1a4c2af24020e2c00e83e507120d3c92480db019209560bb911b10721dfc103812c833b032415792010716492406d83e507120d3c0bb801d07823e840ce82551c92081a12ac12d0d2e1b440c785270a42299496e8b150cea0da41f6908e833b2f6c12a8b2081930abc900838b2492036c1f28389069e05dc00e83c101463e84064873705fe06745a48255191106767d082af24020e2c00e8b0f1f42028c064873705fe0abc900838b2492036c1f28389069e05dc989819d17f2095687890f6833b3e8405180c90e6e0bfc15792010716492406d83e50712444c41c877f21de2082064c2af24020e2c92480db07ca0e241a78177003a0f0498982551f42110c24b8477040e1e043c1883b10a244249108723086e1bec29b863d08c2119c11c80c903390abe15780a2847308e46f642af87ca48041c4834d069e0abc1a480b109b913c60f4849689bb04ec09c803f03390e9e1f8818d05ed0d2690083bf07820e9c33b84dd0e6e0d24275c4eb09e22e345ea44f18c8e19145c244eb85762e2c3278be68693434427582bb17ce0d2458f44eba1a213ac58b84b3163113ae87c884b107648845ea84b317b5137690083c1077e3e842008403080e0fe4368877d04160ff40a98525017512b61f29416893f1ac4338449180460d62246c47f091a4c6201bc03708fe115c0908419091b4cfc26e445f835a069c7d444539e0a068c788441582a60bfa156c2ad0d361a7c869432f949628bc0848a44858319d40b7815b14563ee2081c1f9084903660fc8408810f1a5c0434023831a004c34b88b50046040c06c418d8026100434b818d0206008c20a80130e7241f41608404831b0cbc1f180130d2e063220ac453082a0cbe45a832e882b1a5c00983e3082a14040c6c0f5031a06aa229c28d29120cba20ac0130bd90cbe34b870f0e7239c434b810300460cbc20a850118fe212c41d92210d5241f2197c32f222620e48778c7f100e138a197c32f29120eba197c8b50742094c16083bb0d2e008c197898a87df05bc1bd8fb6872f0e5c1bc41a5a0163d1c0d28fd4879f07a40fd8b5487870dac24f4397878619521bfc31f05c20de21a3c50725d90cfe00d8ae8865b494489042d785ae11544194327a85a131418bc1fb03d22d6a189d08508fe3dba186c379062d0c0e0fd814485df12e42628b5e85af0b5c22b84491e690b5e795845121350ab686d82ad21a90b46163933c8493508421587d304910b162a2935485770aec05d839705ae33fc1628caf07760d8c37789fd0a4233e2162c2c5199a0f7c7bf82d085af0b14666862f072d0b4617f82c5199a0e5c168873519fe1b4415d80bb06d2054c2b7941b03d232bca448b6485a30aec05d909505fe0b1466682bb01760e5c2c48153037a33fc168821921a21654679810318ba15c43418cf902de1b5433a8fda85a30aec0fc80ba858b0ba415dc529072d0a8639a9436843313ac1508a63043227bc15d81bd147d0aee15d852909d50a861508a3f09d608644f782d114b6087c41c90ef05ae27749ee82c514650b5e15091a285a3)) (q (ReplayFast.packedGroup 6 0x1dc150811f010e004c9fe80c700264ff408f820f05f9031e299862c816f047c107801301ea0f1c38481cd037a162407680f1027a165405b80c701ee052c0a4839103ba051c392865904cd082e0e580bb04f209c20a3c0f5078e1c2438d82830bd205342ae86c3028e1b9418781cb01760354138414d8aa611e40a68315030505260e68013065605241b2414b872609740a5411f840e04f407a83c70196047a103c5210025007e00f82b88407131400d418b88de18b20c0c36b1779058e22a8fb282bb146404340478026011a09ac5e32389049609a84ec81ff19d40e381fd1f7103a633c80e91ec609b47b940e984d609bc81640e18e1e034206ac3c322cd03367918f2108a2420205ac4c7099102b62a5842e81230c4c23e8f6c810f11c416b801a808f0f3406c83c50e12011c043836f07ce2004a42818b015a452404880fe810f1c3c06880b5010e0f3205acd83008f0f3476c80cd06e602d407080468173104c00d40b59c02095a04ec075016a0d5c10d80e901aa086c1ab80e90312100c05c938107820272074c10305c203640ae816305e603a4a4240b580ca0d742038d8301b102761db84010ade101c17a94492235006e00d809d0906049429480b4824b08ac0928107013a006c241934b16a6080c0678521198a32fc9a3883921de491465e401b879250b41f1858b258e05dca448181037a081c18385210036082c57489d309822b8a105c1f9065d006ea1683e30b164b1c0bb9489024a060400d820b067d081ea1681bd07c6162c9638177291204940c080bb03f21484197801b040e082e675810919dd081ea1683e30302522439b8242813b081c294809c840f082ca16820729120492103c013040d08aea44942c841707fc19c4207840e082c0fd841e84171bbc1b085250696044c25f420783f614a4377836115d6044c2908ae48407330c00d8a3483eb4e6c93741f182ee0422092c1f1099650b48688c39024a31fc6514125824a32540fa8cab0996212c41d821f194a14bc0fd8ac883eb07c4265942d0036033c65441258996049465581bd28590496a1684cb0406494c39b81f5194216241f1827b1ce22fac2d085711806500c092820a840707c4654801b285907d6a1681f1099608c41838ca883e328bc0f88c95285a07e42208ac883e307fc51741c38a4210aa0a8c0130e7904d688d883921de07c4271813509f607a4a4484fc826b070c88d883921de07c427183df06e24e041c4813502a213f20f8d2450741070e88d883921de0e740f684fd29120e8492284e2819b041c0668551031306241e6844100e9065604a8380831b0d9c63f84fc8313004c0c48739031a44a41c983bf27ea0eac1fc852b095e0f220c6c01303121ce40ca83bf24024a5434b80d10ade06320d5ce45025906560098189032a1ce20cbc84b107644242928536832b4a5434b80d100260d5c2928537221220fc0cb8064831b01940ca8404831306241e683bf0f4e004c73892a501460dcc0c6813309fa138c72284ec831b028c1b98013077e1e9c0d5818d098506ae0518373002610042b781958b46101a0c6c4d9047e0eba0c4ce7100e9025637783d706ba0b7487787b9012a1dbc394833309fa0944a374151a89a10da081c3bd0c2102c605882fe81a303e41f880d10a920f04399936f00e9034607c80d1084a0a8c22081eb06b103e620080df80260f32068c0d101be004c0d083fe81cb162c0788d1a81bf03440d0818881a30fc40688733080103460f480d106b2130c0d088cd08860f8c0818e710752106c9b783b3071608ec2fb84ec81a307a41e0801303f24dbc24940918732377a041c52900f3149c048813d01a2027c293852100f204f4048816f01760f84a33802b0e6e4344022862d010650b2068c00107c235f41c5850a812304f429080790e6e50f4700813901e602ec86885270c5a027c968804501220aeca1681e916e60fb40aa84131f790246a1681e905dd00ae989825900f21cdc1f0946700020344015837701be0a043868091104d00ae299825900020f8401d80df287a00ac0728d2c805701e401d80df287a0f840008259077e04ec01583a505d603bc12c85910b2604f42ae80cb0956183c23c40df87c2000412c80790e6e0344989852128ce0ddc07c81f5050205b427780cb01be34b46ed80bb245a466c2de40fd842e09641df824d215a0b4a072c093026213da03cc52900f1020e33881c709d63efc22a8fcc80f30f84000824280a3069c781401da6fa4072000c3e1003a020c028807928ce434400092530dd2148406bcb1f17be05445f340b18da21b4c684408380f2020c368835700021ba4a2b4083803a0dc41f0946721a207c2028c01d00a20f84a3390d1164214a40f48a8e80a30f8400e800100f21b4406b80b106861a5c2b9833b01fa00ac04182b507160fec290805081070f84306913b227a50dc04183f301c903f61598261056d02c61f0801d07ea0e2c2568389016201e486880010dd23e842948521032a00a40cf813d0272036c13a863d233220e43bf90ef104203f206bc69700020f8406b83bf04b24c4c2568343042e0ad489d826881af007400086e921a201e406b843701fb1c9c58c40d7876a212c41d87d503862e1203ccfa101ae0074868807906ae0f84a338b4900021ba41dd89fd0a422d0a06bc07906e23e840f48a7c80f3) (q (ReplayFast.packedGroup 6 0x1ac07f8157043a2bec6e684df0822058c63f855d09323f4455980fd08ea0162089c52107e103fe290816e81af02ec07f8aa10196035a07fcadf03da29dc45a8ab307e216241d680ff07a2094c57d8c7f0d0609c4425884f10a6036c3a287a50ea643cc14f91b307ce0c9456840d795be07b453b88b515660fc405d81b901fe04e406d8afb04e2035a07fcadf07e202ec0f68a77037222d4559825f0b55035e12f8aa0819f0e1c95b409982de03fa045c38f23b9021606b82fe80bb44ec2174037806e01d202bc1eb04a9011e0cc8f38806f14a476e8037031214c201ec125026500de76e810708820802019c6c122ba011c372401d810a149c02e9019010a00f480d84651e2600cc01b901d003a204440a9155249a464c23d80570342022a02bc08508ca3c4c02b85191fc1015e0d380ba803b00f480d801d0a2e409200ec037203a017480c85cb010a17cc12386f9003a1a948ca403d80ba00dc2198087203a406404c8f8f019e041c02b937d0079033e08c83cc80af017401b8433010e406480e80991f1e018c32d8f5f04121f943f984a7010a015c6fc8107002600f411f86970d4a11ec0679027203e127c279827f049a15ea04cc0850a5600dc80e85f501323d7c98c865b0fae01a48d69015044e017c252902080bb02142358f130226017480b81b308110176089808508d63c4c22e901b00ba00dc80e85f50a4608c43f4879b027e0454789805f202a10241fe927f06460ddc02384010d9e408c188812a822b3c4c7c78115079a00f409b86a51102407a09fc08508d63c4c22e901b00ba00dc80e85f504621f943f9852326fa40841f884a50d6e08f444081211ebd04ae0d68faa822714ac042c085006e40740c08f12810b00dc80e82050376406480d92510a2e08b48114037827e406c01b8f1308de02140cc90190a42051a042c0371e2611bc09f901b0332406408981c90109044e01b8f1308de04fc80d81992032494481187bf1f56051c0899017063a0be42928458822700dc789846f027e406c08981992031044e0d08085806e3c4c95a9015008a11bc09f901b278e027c302806b20420adc7c78f91053a0e8201bc0851ebe048409f901b03b211a480c847f02be00dc8dc8627204217bc252842d23b608fa01bc13f203607640428f5f08d240640af85c50bb200dc80f869b22764082042c13f20360764089852d0a66057c2349019025602140d381ad1fc249c47d540858066076402e808501761d643ad847b22aa1fcc11d823f0b8a129418c411382be04fc80d81d908d24064019805d01020fc409583cd0276044c13c80850eb21d5c8aa91ad045612cc252823b26c640820afc13f2036076423490190256057a13cc5fb0c06408402f901482bf1a5c0af8279203e17ec1af42798d2e07640af901f0d5e4084252823d23b610b209fc46325863c4c103929b2031044e789813b027a06b40d38fab027e3f82067c0130e86409a011c02303fe284a011c2e9004609e46024023881a008c15d836103da1bbc59480cf0a5e309c0898c2084f309f4206402384f207ec05d840d10a61d4c0118361180a09f69ee81ed1651008e1f583ad084207b40118b2884f3386460f42759e86076485d42718d060a5a134c1530811099e009849101a10986286814484bf005439d425d8a4207f212cc01f0431095e12b81eb170d095e4f081ff1625095600f8b1e84a30a640a24247888e187a11fc44709a908f622384da8477111c20c4231888e10ea115c4470871089e2238434803712ec00d421b8972006a10bc4af0035083e268801a840f115c00d420588aa006a0ecc451003506ee227801a836b113400d41998892006a0c0c45b0035007681a801c82eb117c229416d857a3b520b1c4550919057e0198308829b04c40af414b83760d1a011c2050045052691c8012828f1774222411f8462008a08dc1b50045033e067801282030404201411182563bda086c23d079903863a0873d0d2e038207bc3bb0ade07a424e8497228e025441c40f584da174414882d50f561ea440c8691065103ce35b821901df150c0ec869f0d4a41d2060c11b02e9029604380e70d75026e90681fb03d2279a00cc4ef056d005607b80f500260a8400a40118022006404f401581de004c00a8527003602ec0fd80a4803f187400d401581de03dc05d801f002a004c9fe80f5078e1c242c394370be21c6c18b819901e204c414282870086052c04d401f81ea0f1c392863d00061c8410380ef002a004c2c880c1008207140b69241003d0306009852701e6004c1e380f5040e005407787250cce10c402693fd0a52006c05d810d0182089c02191511a6104360c0841506f6058c1f740f3802600549fe818a81df0054196820e818309f41cb831c816f02bc09c402ba90e45d200ac13b002616d42948015016e03cc07780130056047c107802905b203041ba82790416149c28c80cd819a006a060c0b701e603bc01480c1042e0f1c12c811f041e03d4384810d02220ac413380b7040e03bc12c811f041e004c9fe83c70b5216c432c8247050618ec0a6862702b900560608207016e03cc10b80ef04b222d408f820f002603d41e3870901ee05bc15e811100520054920855d08f218d4123814d050503de29480128183161c00940b78026148405b80c10279031e3168086816f02dc00980f5020a) (ReplayFast.packedGroup 6 0x16c068802701ee01ec00e8e45087d007634b805b01a2007403d911b107243bc0ac941f0a4a12d203dc0250d2e016c068802701ee004c06f845909b2065ca0f401d84ca0f7434b80d10ade004c1e6807b09b2507c425877510761904910827304de067400e407b8ade0eec368911b107e210c42287b70ea2190403d82a50f9101ee1c191b480eb11ec02d8027004a01d441c90ef00fa062405d81e900f6127203ec07510861d4441c90ef0d2e016c068856f0776009c012808f0c82053c03e8093093a025424b409380b601d441c90ef283e0192047c47b004a089c05e941f083901f602d8027077a01d442087eb107e1d3c41c90ef08f61a5c0688013079a01f404780bb06e644a41c881b1037e04ec09e80a7237d023e01281e9093a08240f2407d88f61a5c068856f004a149405d805503d202f4327849d244e0d8c377853b0e0a1214291820480eb11ec02d80270d2e0344012911b22124d1c39186cb00ea015403e840b077a0dcca054089a1de01ee922836680eb009c0c480bb004a032202dc2511f42101c012801301be09441e6800100ea0d6402d911a80eb101c00980df04a20f34000803d00be004c06f80ff18fe212c0f4883b2236109202fc52b0015016e898818c804f0e8c012c013079a22d4202948907b6009436280db07c65204013805b00260f340eb82670ade0eec03283ab080e0a9420182690812094c341835b070a034c07d877304d61902013c05b004a0624013405b80260f34a4481d704ce009445a840500ca0f4c1d5868303de1ca4425883b244218f488486cb109a1ef46c28357077627f41fe83bd049e1b140bb8193066a0b1c16d8169018a0c7c00983cd004a36141f188b5039a01ec02d8139027a207c2d4876880b7004c1e688b51a6a23fc05481ec804b004c1e6948903ae099c13088b5080a0514032805b0ade168c2038025039204ec1d580f105e24914080884b042620ec521821f07f90096a4480e104c2016c00983cd0a560094049815680b70c0c2044047a3ba00ce0228210804f52241f183772255004e03a854908820362005c52929120e8c765818f0a525224019802700260f7c005808f000202249c0400b8a5200cc01394890016004a019c3710065009e29494890026011c292818f004e025c8b7808724aa10ba01bc517010d009e29480470a4a009c04b916f010e4e6c2f181ed00be16a42d3913b0d2a1ccc000805b079a14dc01b80c1013a408a04bc529291214940c7862106a21ba428b808708220ff40968407086e1b4c42587f702b20a4a023c5250a52009c0c7862d00660dc4399810d021e169c04b8537008e145c97a410f8c564d3412d410d8f7e072a019c1510a9d002e0e4818929120f3488f800b00b600dc087938d013a0072009c73d00263b62013c529004e00cc00985250cea0aac39e403380b61494019405ba9123e8476c4033804e19d40c194870e36153c39983f1220a1a2c07740278a52522401383711db2009c1b785290026149433a40278a525224292810d002619d401d805b0a4a14a408680130cea0b84896818f0066009c1a88237049645bc0fa8136806700cc0b285e10d790436086854f07be16840c2867481d703ac05d815303d227a20a9c153291228c20a9c22d144e08ac05d835b05ba05ac51b8153079a06f47198a52845b05ac51b83cd1f4228c411580bb037a294c962817702121484527422b82d6110451b416b82d60f32101cf3d026e060485f821123b901360268a0f045603ae29483cc809b03ac50e804d078251941e640eb84060f3450b80eb13c607a429489c883e30b34a0f40eb879a522422092c5141a07c44e4404d879a148450b83df141a1bbc1f189e30b0a0f2c0268a0b045a03aa026c3e313c60f34026925306e6135a026c3e313c60f84504821907b2212c41d804d268e2872026c3e313c60f8450483d9109a1d3c1ef8a0d079a013429486cb03ca2722116c3cd0d961b440268a1c845707ec4e44227882e02f425040898712022210ed4210a9a1d2a104c6cf1635080e29083cc821f3d940878f9484030dec0af41f3891e07ca0f6c6b701de0fc20f5c1eb040a066485c41eba14a06ec84e406980d216620efc5a70c8507561368c2a8047008c60541b9837206640ec8f2c837342741038f3683670dfc1bd415782ae3c9c0ec8181211a4a6c84841619e0206ec77f415f82be081c1028f2482bf3c840c0908282af3c9c1039086827f081c7fa4137826e06640ec8f32826f3cf410390a28267081c79f412b9bea0c74896862a808f011c84f81d91e5d011e103804681230c4c2408090824b086c1018cc680a301440d681a31e1d01460288fa6820b0e1c8c040c38186041208cc6090c8504566fa862a82274d74046813c812f0b8439e862b077a0db48f0405b87ee044c3168161212241cc28e805b012e0b2a089c36d06de20da080c101028903fe0f4837c81fb083c4eb40d783a63f2a02cc0590432469402c847303be0fc402c8473037a2c242908b01268e20e4877924515f501661f8858707e201642908b0080b3035c1f8805905fe3e8456886ef077a17c458493470d9e20e4a2b90ef06ae507c1fa83e314ed01660898b0102b202ec1f880d70be22c24093911b107243bc0898b010a4e0bb433a88430ea220fc3fc86d10ade0eec083857303aa02cc09e813900fe)))) (q (q (ReplayFast.packedGroup 6 0x81c787876d1e9100ae1038ef8802f00241038f4e801300d400b80510056038c07c916f209a001c04e85190a2e400c004833102861e4c3cb9177247a02f4287801d255e4a8c9cd8fcd1ef240cc2c1802d0b8a169c112917505da05c207cc0e3001b1e3c006801d23b9038e8b780170056429482293d71fee038c7df802f01f217142ef853f20560bec11287870a2e1a440a1800881f3182431540e3802e42943c7809d003a384201ac01701c642949eb803481c7038c00691750b4e007421440519d723a342ee8178806b027407c80ba8057005c796929b1e7d005e0c08f2d0a3200ac9f18051002d00ae00e939b1e2a173428c8f0f0a2e002428780bd1a6e001c9518ef322de00d478b81430f2645dc11282ed0df23d2c936802a81f33fdc0d38f2c81e303c40dd82051f7503c67e281991f7903b61bd822f07de06ec7da40cb819603b410281bb214103b607680cb034249440788117219203e437f908a81f30114a10808d273608a4817904920d20024352847b01f2088c7cd41178376032a07cc11701e903c6065850701e203b40d181bb25fa3ffa078c1bb1f9103b606581bb03023cea065d0bd01963d140da90a9034e06b4804814b1fa5032e85e80cb033242a4022801d2841032e0d080a1217a032c0cc90a9008a00240d0810720e21aa40768fd30a0e4f8c9cd847b206e4d3c82780f51f3e04c410e82770a3d03b606581a32011032e0cc92fd2151031e18b8026815718b400e80c7227600740438113019602ac10140c7a736177c04340b7a17e060479e40ab855a06ec05590d320e6075481c40ab8376129486a409986d60d8c64c409586f612541bc4081812a017c9ae404983323fea014c08103020692010c22f0401005601d863d00ea0054010800301561452010c0150a3200a400a91a100424b9c0634029802a01d401d863d0006003ca2085148043005403a863d00761ad40018021003a14548c280870156468400794408043146400ac0170042005404986b5011202cc03a8049003a03e40fd8bbf00523324367810d0bc24a2c122402980920054044809300ea02cc35a802103f62efc07c8087003a068431e803b016e4e440f180f1291202ac0768391070e133c0148da100860de406a830d013104360868205033242ea086d09f0376429a05bc56b066e1b3c08680b9107e21043fc87eb052613d40a7853d016e121207cc63d000600ec055817e816f03e40d1847f016d03e623f80a99fe606ec7fa4049802a1ad4010803b00ea02cc044804881073c241028f0c80b73d0c1028f2e8093068404d939103c60fa40938215010d008600a808901664f8c024918509a6048c05485050136078c01083e722f6082a010d1e903c5005600a8017813a02ea00ac62d034202cc00a801700ea00ec050808727c64614973919b09fe003c0414015802e02cc03a803b0246046c04380ab099e007404e8da1013a02ec00e80b30236005401081e1024a01f48b88671243600e60f48039163609540aa8fce8043046c00b8123010e01ac03a80b3007602ac26780f9005204c4010809d017607ec02d40f98236005c091808700d60274007809e816f3ef40dd8fba815702ac05b9440802f03e401d80750166049c00e809d017604b400b8071288205fc708919a825b02748ba84f300fa026a093c1cd2722078c03b83e925f605fa092c327079d048e01992e682371ad4316410f8036085c075409b813621ca086c5670e21040614d86930245015e12b80c100ae096207fc21b0036086207dc05f03a2448a041d4410ab900861278083004103e600a86428027456400940f784ba004a071c1c3002501e603c80128107020c00940e1837a004a06fd4370025036e168801281b30b1400940d38be2004a068c307002503260938012818b09ec00940c1a4a6004a05ec587002502ce2c88012815314bc009409d8a52004a04bc527002502562b8801281271cc4009408f8b12004a044c737002501f639a801280f7165400940758b26004a032c5750025017e2b9801280b7049415d821719a5009e0138058802b128c00a84f280ab0a54a10403d802614842b9852722b6126c0199420804f004c2c385270a42086c01e8ad916ae046ca448026807b004c2f8811f15ee29c457e9347107243bca0f90f9159a00042aa4027857e2b32012c025040e08147a24025a1520604798401d8a42004e012812d03d2102400e801301be009c87d8407004e00f400983cd0002019402a80250355015600980f8807b009c02f81890806004c06f803d04a6004c06f840700ca46dc200401d8d2e016c0688013079a009c03a801d00aa07a41ee807d099a02eca0f85850312212c03d883b268e12f203ec07d0a4a009417b407d80aa07a434b805b01a201f425b81f1087d01f602d805507ba009c00e83bd0d2e03442b783bb00260f340c4943d06e644a40c3839103ce036c2c2807d268e20e4421877f0ea2076c0bb81b1029e190405981c5027901f620584b1096a038c1d8407ba2520e441b983bd02ce0c6c0d886cb02ee06fc884813b1072036ca11405580b61a5c0688055004a4424104852505ed0156012805b093a022441c401d8d2e016c06883bb004e009400e849d032a125a00ec0250d2e016c068802701ee007402a8189083a391423b4055804a004c1e680bb025e015200ec0250d2e) (q (ReplayFast.packedGroup 6 0xac0388029001a18b40d192d31f8608147ea4031800e00ac0388139007e027a017d2c30d7500ae04e8007001a02f400e802b017202740d1802f1f9500ae05e801d013a00a4003800d019202ec0d1802b01e200be70892d2805718b4015806b033200b69698fc2805702640cc84a71f3100a6003801b817a0074064808c8027028c003c007002606041028f330c36024428b8f5522ea49b400d4013800e060430d80910c2600ec6a28f55040a3ccc009801b8df23d4a009c5a70b661414a4386df08520194009848702fd001e006801b1e8e00a400d8f47005600bc79e832100363d1c31680070d5e3d440188efa800f006c7a3802b005e3cf40168f33000e11f402480e709ca04ec075404980363d1c35c862c805f10cc01681368057006c7a38049253204da014c60b0c0a18243038f191ea23cf40688331094a01a200dc00d005200ac316802f00360262017c137013a081c8b7878f0a2e411c00e90b70662151c7088fc280570274015802f004e0132017c1d90f7e01ec7e5802f0132006c05490c720d64b8c825860b253102a6302929880f700b4024c05f0a2601ea018c4a9013100ae3df81748053081c04e80c5005602ec9f180288057081c062800d1d8e024401d80bd003a145c28792a32736435c0948f7b207245bc01590510ba209cc018400d80923fec04b80a9001a40040ec80f31e2100360548097009200347fd40a9812e01247fd900b030206ec788900124a2145c80886f92025012605580a908de012405180aa8153025c05440498156104407e80a92586012207ecfef020e11942379001201605f43558f8b02c604c47ae40ab9e22025c10340a3813a0282028c519024d01061ab80430082027405180ab01aa08bc028810526f501a693f926700d103e609a83012389033e35186ab200901160228011013e0834277801d24da033c6d0939b036503ce00e8146818301c4021809e80ef0c8403b80c2812b002c1f2809480a7073c029819f0511027e04e809e8173032405d4099813203cc00e80f7013203f405c8ccf066e030404e82c8817303f407c801d01ee027404b80b906ae0d8c060830516ad02e60aa8099013a197c0818cd519ea030405c8fc303d205bc185936f16dd040e0aa86cf268e0d1441f87f9040a0a4a07ec1fb01ed03e604c806501bd03de04e8099017603ce02f80de813303cc044809d01322b6400e8af70d9e087c41f874f01ee52245ab40f782f650a4566409981e6022404e8b5703f60074a4483bb199e326404c8da881e7024c044809d15fa07ec66a4023850a008a076d0c3033242c2011c2390045038e0fe81c71fa23ec47c4817d1f8d034686681d91ea9013607f80fd00b1012e02681a30095032e85f8205214502b604081a301e1012e056804a818b3ccc0c090aa816706a40af40a9840a402a040c0810151012e0258f0a815b07640c08ffc809301248004081840a06647fe4057807605fa027c1ff03f22a02025c1bb1e19000600092fd0a320074025814b009a066c04e80ab2736095c081810a809b058402681d91f8901360c081608097000497e85190122144428c809d017a00ec02580ab00024bf400e939b009a10ac3e99421085e03ec05f804f02960c7405980c10102447402b8110810302ac00092fd003a4e6c06980cb02960c72027c1c1011244ec040404d80ea146404e80bd0076012c055800125fa00749cd9243039a14540688007009e070406980c51dde0a1410c855f0099013e02780bd015a02cc06980c11dde032a068c4872309032e33a8a2b04b209d2059c0d501da3bc40ad40ad839a013c9cd91e3063a0b8c213848709ce02b406a8ef104720132056c0d307c60ef417240819dde03ca025c0ab00020074040804b26ba0b3c244803b003a4e6c04e8515039a0e6c1c68b0d04920c7c1bb80f700ae3afa055c00125fa007409e8079809610bc288935d0a3204ec01d807302824a8c0599111009602b4055400182ba038c00e81bf06a606dc01f8001017601e409c851903ba03c40d7801701a2047c0e38fa10b42022428d80ca81a306fc0744079837e00041a980e3007e05cc0078079044100060df8353007e003c00880e301a2355407c8001044103e60df817301a306fc28c80f901a2522402e40f9837e146407181b701e2009c0d7801701d2047c28d94890197098c06540e9a9120de2071d18b02b9020e0418181027d02de1bc80d502ad024605b809103b23d1a048c1bb016d022e85181bb2155018609d813900e20902011c091004501761bc80d5002f005c0cc820521110146030860b022900d6019842e802f420c0dd90808013025c004803501de04ec0738087012e00d4077869700660172004c0170012025c01a81eb261203ba01ac697012e18b2004c009002f051c0778097008a10bc34b913a8013025c00480ef0d521a94830819926124192004c6970c59001e0158009037200748c4805f23ba012c2a6807b005600240dc801d2312017c8ee804b093615649cd8017000e00d40ec8f7302420a14074804c806b02cc023813d006613fc9519358802f00240dc802b0f7e34dc00380351e9e02cc00b804b011500d600481b9005600b600e9188805700240158f3703763cfa015c18103b242e200bcef303a63c0a004c017001208140994017801218249eb8321002e00ac93993910276) (ReplayFast.packedGroup 5 0x2400181a90346005c04e8011003a005400cc0e906f60de46d0800d00ea00ec0008009013a02b46df806100e205fc05780c30641005600480030352068c00b8001003a02f404e80d3049e005433a85e70025005e00b8fb700e24b4a00acfa10002000c04e8011003a002400a80191b424c240564019813a36847e786a31f5d0056001800100120054056851704c63f4a00ac09d002200746d040038002007400480bd013a020c09d808701ce145c0128003004e069c05981a3002a034c00c8f011e363d049f386a300b602c47d082628033000400a824f013a009c0f48254802b00240008083013a009c0598087027a04ec053802106f2522403b40038012021c09d80e7027a029435b80750c7a0054001848b00ad0026004801d0225002604e8009017a00cc274851101b6032400c8027004702240b940198046027400484ff017a154c01d80330aae015413b81f300de4904274851101b600a401586b7003200e2015c0090066027427f803b017a155c02a82772482008c236814d23ca17ac2d485a724a20324015802922761a540a48089008a0c7407140098076008c05e80330052027400e800901f208d424492a303e60e541cf8d7c801302f401d802b006603ec00e8035001202f4a4480bf0a05002601d80bd054e00740048029007602f4015803300460a9c00e8035005a0274063402d8b52169c05e805f023a034c34580ef2496147c37485091f420212011c0bd019200ec04e813d0046009c044802d254607340b9402d805204f4888809d0046009c35b813b006613fc274803509de37f2011c13d017a00ec015802900660274011838f254601e4920804a804704ec04e8b0d0046014a015c01d03be00d2014c01d008d008e039919a8037126401140138322004c0d18fc1040a3f42009d007040a3fe2006c097000e146400d8199013a146c009800d269e412a006c0070a36004c28c801b0332104406593b920620074866802b0d2e41ac04e8107001a431c35780ed08fa03d40148f9c8027001c28c801b08220664065803f0082004c7bb400d8332001c9dc9031082201b45e6918d001a04047e5402b8332104431680ca8037001c28c802b0036022a015c01b000e14640158029020e428c8318f9900c6129c01683b90fde46b428d843d0bfe42da016c6970d4644cc859402b842e02640c54029803a001c06e809d01b200f405d851b005208140cc90bf1eee004c0d78041231a3f2a014c01d000e037406c803d011a3dc4003806d03a600b2009c41108de001c006819900da4b4406b400da11a066484340078026001c015803101ce00bc04e800700620364098803d0176))) (q (ReplayFast.packedGroup 4 0x24c04e80a1003a1464000948903260de406a80cd058247d49cd812a800f000c04e80a1000e066c05b400580060264002805f012e043a002c0110112037a001c097000618b4002800d013a008c001862d000a003404486b500120274a4480e501d2035404f8043007e006a002c009000a04dc002800f000618b40448011813a05ca007c0030c5a0224004809d291203a406a80cc800b0464001c009013a000c0068005004e0224007864300ba52240b9400f800a0274013800901ee1604001800d011202f40a48001003a44b45448a8f1502087c3678839021a43bc28b916f18fe489c53d8a7f012a08ca002c003001a01d401d8001003a002405e809d000a0044040806100e2143c098807f013e4b4c8ba855d001e16cc2d385b100ce12640098173002a522406a82051fe1004600680750076000400e8009017a02740d481a300220184038850f026201fc04f92d322ea157400785b30b4e16c4033849900320054009c0d3049e005c3728012803308147d940178112034c127816d0cd9005604e80e902e500460d1809d002200740048da101e10016001800100120274083801501023fd47f4930900c203048b780cf200a04c47f18fe51eb6175c23f826b03ee00143e04015813a000c008800d003a00240d481a3002e00540448018802b) (q (ReplayFast.packedGroup 3 0xdb427081f5006d004e001809d02b6004a000c097000e0002009c003013a28ac33a816f1fa100460018005003a025c04e83f702de056c3168fd4801b0024008800313ee025c070824f02ee027400e801300060032009c005000603fa006ca59001a275a007c0050006003c10c4011813a00140018a2d012e086451c8807109a1d3c0028003145a086405a800f803e0b7a006c10914a9002604e8097000a000c07f892d0099001e3168005800a0274003808907c652241214007800e02740274007812e000c002808f013a028401d80070126002400e807503c652240288391070e0de406a80cd03ea0b02004c0050006) (ReplayFast.packedGroup 2 0x6027400280970001001600280588003083c000400383f200060008009013a025ca4481fb000a000c1f580b50432275c4e78e192606003a000c097001a5224001800d0002002c04d4001800a000c10c8097003e004403e80010006007404b809d000e028400983bd05c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36016 : (runProg 6 (evenMask 217) (s36016,get4 s36016 0) p36016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h80 h84 h88 h103 h104 h107 h108 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7369 u64 64),(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z792 14) 16),(R (R Z4792 u20 20) u84 84),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6362,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z141,Z4036,Z7688,Z141⟩,⟨(R Z1142 u88 88),(R (R Z4941 u20 20) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1940 40),Z5610,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2805 63),(R Z6532 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4274 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1330,Z5038,Z1330,Z1330⟩,⟨(R u108 Z2166 108),(R Z5818 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6758,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z536 u43 43),Z4538,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1474 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6102,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3462,(R Z7030 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R Z7508 u88 88),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),(R Z4818 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1751,Z5474,Z1751,Z1751⟩,⟨Z2660,(R Z6402 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z192 u84 84),Z4080,Z7739,(R Z192 u84 84)⟩,⟨Z1171,Z4962,Z1171,Z1171⟩,⟨(R u40 Z1978 40),Z5663,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2847,Z6580,Z2847,Z2847⟩⟩,⟨⟨(R u40 Z366 40),Z4314,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1359,(R (R Z5206 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5980,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3207,Z6829,Z3207,Z3207⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u93 Z1497 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),Z6154,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,Z7165,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R (R Z7577 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z962,Z4857,Z962,Z962⟩,⟨(R u107 Z1800 107),Z5532,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2742,Z6444,Z2742,Z2742⟩⟩,⟨⟨Z276,Z4116,Z7789,Z276⟩,⟨Z1205,Z4986,Z1205,Z1205⟩,⟨(R u40 Z2040 40),Z5712,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2921 113),Z6664,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6870,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4714,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1530 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z7254,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3986 u20 20) u84 84),(R Z7646 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z4896,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R Z5561 u103 103),Z1848,Z1848⟩,⟨Z2774,(R Z6486 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z310,Z4227,(R Z7848 u64 64),Z310⟩,⟨(R u93 Z1281 93),Z5010,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),Z5754,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2994 u124 124),(R Z6698 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z495,Z4474,Z495,Z495⟩,⟨(R u60 Z1420 60),Z5278,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),Z6062,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,Z6948,Z3359,Z3359⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4768 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z6258,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7308 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,Z7386,(R u1 Z12 1)⟩,⟨(R u16 Z797 16),Z4799,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4055,Z7699,(R Z165 u20 20)⟩,⟨Z1146,(R (R Z4945 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1957,(R Z5630 u103 103),Z1957,Z1957⟩,⟨Z2820,Z6548,Z2820,Z2820⟩⟩,⟨⟨Z354,(R (R Z4280 u20 20) u84 84),Z354,Z354⟩,⟨Z1344,Z5052,Z1344,Z1344⟩,⟨(R u108 Z2178 108),Z5848,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6769,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z543,Z4548,Z543,Z543⟩,⟨(R u93 Z1485 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,Z7050,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7517,(R u65 Z34 65)⟩,⟨Z927,Z4831,Z927,Z927⟩,⟨Z1759,(R Z5483 u103 103),Z1759,Z1759⟩,⟨(R Z2677 u84 84),Z6412,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,Z7757,(R u65 Z226 65)⟩,⟨Z1186,Z4969,Z1186,Z1186⟩,⟨(R u40 Z1987 40),Z5668,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u40 Z2856 40),Z6588,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u16 Z370 16),Z4334,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1369,Z5213,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5990,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4614,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1501 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6170,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R Z7187 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,Z7603,(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z4864,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z1819 40),Z5537,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2750,(R Z6454 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z286,Z4199,Z7794,Z286⟩,⟨Z1215,Z4992,Z1215,Z1215⟩,⟨(R u40 Z2045 40),Z5718,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2942,(R Z6672 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4390 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,Z5245,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z6874,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z611 108),Z4736,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1552 u78 78),(R (R Z5378 u20 20) u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7263,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R Z7658 u88 88),(R u1 Z104 1)⟩,⟨Z1101,Z4923,Z1101,Z1101⟩,⟨(R u108 Z1858 108),Z5570,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2780,Z6494,Z2780,Z2780⟩⟩,⟨⟨Z323,Z4238,Z323,Z323⟩,⟨(R u93 Z1293 93),Z5017,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2122 107) 109),Z5769,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z505,Z4506,Z505,Z505⟩,⟨(R u60 Z1429 60),(R Z5285 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6078,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3385,(R Z6980 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4775,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6274,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z7337 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7396 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4803,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z174,Z4062,(R Z7722 u64 64),Z174⟩,⟨Z1154,Z4953,Z1154,Z1154⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u127 127),Z6556,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4293 u20 20) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1349,(R (R Z5196 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5958,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6778 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R Z4560 u103 103),Z550,Z550⟩,⟨(R u93 Z1489 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2467 108),Z6130,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3498,Z7091,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7538 u64 64),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),Z4840,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4094,(R Z7762 u64 64),Z244⟩,⟨Z1194,Z4974,Z1194,Z1194⟩,⟨(R u40 Z2032 40),Z5678,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2868,Z6596,Z2868,Z2868⟩⟩,⟨⟨Z380,Z4343,Z380,Z380⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨(R u108 Z2283 108),Z6006,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3304,Z6846,Z3304,Z3304⟩⟩,⟨⟨Z579,(R Z4643 u103 103),Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R (R Z5355 u20 20) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6184,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,(R Z7235 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨Z1042,Z4872,Z1042,Z1042⟩,⟨(R u40 Z1825 40),Z5544,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2757,(R Z6470 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u78 78),Z4207,Z7835,(R Z295 u78 78)⟩,⟨(R Z1222 u20 20),Z4998,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u40 Z2049 40),(R Z5727 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u60 Z2959 60),Z6680,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4426,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1410,Z5256,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R Z6880 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4740,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5385 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2529 49),(R Z6232 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,Z7280,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R Z7676 u88 88),(R u65 Z118 65)⟩,⟨Z1112,(R Z4929 u103 103),Z1112,Z1112⟩,⟨(R Z1867 u104 104),Z5593,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2784,Z6510,Z2784,Z2784⟩⟩,⟨⟨Z331,(R (R Z4254 u20 20) u84 84),Z331,Z331⟩,⟨Z1310,Z5024,Z1310,Z1310⟩,⟨Z2155,(R Z5791 u103 103),Z2155,Z2155⟩,⟨(R u63 Z3012 63),Z6720,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z509,(R Z4522 u103 103),Z509,Z509⟩,⟨Z1445,Z5293,Z1445,Z1445⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z7000 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4784 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1639,Z5427,Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z6286,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3690,Z7343,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7502 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5465 u103 103),Z1735,Z1735⟩,⟨Z2626,Z6394,Z2626,Z2626⟩⟩,⟨⟨(R Z188 u84 84),Z4070,Z7730,(R Z188 u84 84)⟩,⟨Z1161,Z4957,Z1161,Z1161⟩,⟨(R Z1973 u104 104),(R Z5655 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6564,Z2841,Z2841⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R (R Z4298 u20 20) u84 84),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1355,(R (R (R Z5200 u20 20) u84 84) u103 103),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5966,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3183 u61 61),(R Z6817 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4590 u103 103),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1493 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z6146,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R Z7136 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7556 u64 64),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),(R Z4851 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4104,Z7782,(R u14 Z261 14)⟩,⟨(R Z1198 u88 88),Z4980,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2036 40),Z5700,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6656,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4354,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6853,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4666,Z594,Z594⟩,⟨(R u29 Z1509 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6196,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3976,(R Z7638 u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4881 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5551 u103 103),Z1834,Z1834⟩,⟨Z2769,(R Z6478 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u78 78),Z4212,Z7844,(R Z299 u78 78)⟩,⟨(R Z1227 u20 20),(R Z5004 u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2054 40),Z5743,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2979,Z6690,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z478 14),Z4450,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1414,Z5263,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z6054 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R Z6916 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z729 16),Z4744,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z6244,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,(R Z7286 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u103 103),(R (R Z7681 u64 64) u88 88),(R u65 Z128 65)⟩,⟨Z1127,Z4935,Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2792 63),Z6518,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z343,(R (R Z4262 u20 20) u84 84),Z343,Z343⟩,⟨Z1323,(R Z5031 u103 103),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z5798,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),Z6743,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z518,Z4527,Z518,Z518⟩,⟨(R (R Z1464 u84 84) u124 124),Z5305,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2361 109),Z6094,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3455,Z7022,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4788 u20 20) u84 84),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5435 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),(R Z6354 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3710,Z7359,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7383,(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z793 14) 16),(R (R Z4794 u20 20) u84 84),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6364,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4042,Z7691,(R Z162 u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z4942 u20 20) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5620,Z1943,Z1943⟩,⟨(R u63 Z2807 63),Z6534,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4276 u20 20) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1332,Z5040,Z1332,Z1332⟩,⟨(R u108 Z2175 108),(R Z5828 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6759,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z538 u43 43),Z4539,(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R u29 Z1477 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6106,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3465,(R Z7033 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R Z7509 u88 88),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,Z5476,Z1754,Z1754⟩,⟨Z2666,(R Z6404 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z193 u84 84),Z4083,(R Z7740 u64 64),(R Z193 u84 84)⟩,⟨Z1172,Z4964,Z1172,Z1172⟩,⟨(R u40 Z1982 40),(R Z5664 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u40 Z2850 40),Z6582,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u16 Z367 16),Z4318,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5982 u88 88),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3208,Z6830,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z566 16),Z4604,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5344 u20 20) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),Z6156,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3536,(R Z7169 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7585,(R u65 Z64 65)⟩,⟨Z979,Z4859,Z979,Z979⟩,⟨(R u107 Z1811 107),Z5533,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2743,(R Z6448 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z277,(R (R Z4190 u20 20) u84 84),(R Z7790 u64 64),Z277⟩,⟨Z1209,Z4987,Z1209,Z1209⟩,⟨(R u40 Z2041 40),Z5713,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u113 Z2927 113),Z6666,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4379,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5240,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3316 u124 124),Z6871,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z605,Z4716,Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R (R Z5374 u20 20) u84 84) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6214,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7256 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R (R Z7651 u64 64) u88 88),(R u1 Z101 1)⟩,⟨Z1091,Z4899,Z1091,Z1091⟩,⟨(R u108 Z1852 108),(R Z5562 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2775,(R Z6488 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z320,Z4228,(R Z7850 u64 64),Z320⟩,⟨(R u93 Z1286 93),(R Z5013 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z5757,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R Z2995 u124 124),(R Z6700 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z499,(R Z4483 u103 103),Z499,Z499⟩,⟨(R u60 Z1423 60),Z5280,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6064,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3373,Z6950,Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),Z4769,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z6260,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7314,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨(R u16 Z802 16),Z4800,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5455,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6380,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4056,Z7703,(R Z166 u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z4947 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,Z5633,Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),Z6550,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1345,(R (R Z5193 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2182,Z5864,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z544,Z4553,Z544,Z544⟩,⟨(R u93 Z1486 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6120,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3491,(R Z7067 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7526,Z35⟩,⟨(R Z930 u84 84),Z4836,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1760,(R Z5484 u103 103),Z1760,Z1760⟩,⟨(R (R Z2678 u84 84) u124 124),Z6414,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4090 u103 103),(R Z7758 u64 64),(R u65 Z227 65)⟩,⟨Z1187,Z4970,Z1187,Z1187⟩,⟨Z1996,Z5670,Z1996,Z1996⟩,⟨(R u40 Z2859 40),Z6590,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4336,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1370,(R Z5214 u103 103),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5992,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6842,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4616,Z573,Z573⟩,⟨(R u29 Z1502 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6178,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,(R Z7203 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7604 u64 64),(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z4866,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z5538,Z1821,Z1821⟩,⟨Z2752,(R Z6456 u88 88),Z2752,Z2752⟩⟩,⟨⟨Z289,Z4203,(R Z7795 u64 64),Z289⟩,⟨Z1216,Z4993,Z1216,Z1216⟩,⟨(R u40 Z2046 40),Z5720,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4392 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z6875,Z3320,Z3320⟩⟩,⟨⟨(R Z612 u80 80),Z4737,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R (R Z5380 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z6222,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,(R Z7264 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R (R Z7659 u64 64) u88 88),(R u65 Z115 65)⟩,⟨Z1107,Z4924,Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z5577,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2781,Z6496,Z2781,Z2781⟩⟩,⟨⟨Z325,Z4239,Z325,Z325⟩,⟨Z1304,Z5019,Z1304,Z1304⟩,⟨Z2136,Z5770,Z2136,Z2136⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6710 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4515,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5287 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3413,(R (R Z6981 u64 64) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4776 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,(R Z7339 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7397 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4804,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5460,Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z6388,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z178,Z4064,Z7724,Z178⟩,⟨Z1155,Z4954,Z1155,Z1155⟩,⟨Z1970,Z5648,Z1970,Z1970⟩,⟨(R (R Z2838 u103 103) u127 127),Z6558,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z359,(R (R Z4294 u20 20) u84 84),Z359,Z359⟩,⟨Z1350,(R (R Z5197 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5960,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6794 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4563,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1490 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2473 108),Z6132,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3500,(R Z7106 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7552,(R u1 Z39 1)⟩,⟨Z934,Z4845,Z934,Z934⟩,⟨Z1765,Z5510,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4095,(R Z7765 u64 64),Z247⟩,⟨(R Z1195 u88 88),Z4975,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2033 40),(R Z5682 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2871,(R Z6598 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4344,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5224,Z1382,Z1382⟩,⟨(R u108 Z2286 108),Z6008,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3305,(R Z6847 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z582 16),(R Z4644 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5358 u20 20) u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6186 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7238,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z7625,Z87⟩,⟨(R u29 Z1044 29),Z4874,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨Z2762,(R Z6472 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z296,Z4208,(R Z7836 u64 64),Z296⟩,⟨(R Z1223 u20 20),Z5000,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2050 40),(R Z5728 u103 103),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u60 Z2962 60),Z6682,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4438 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6048,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z6882 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4741,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5386 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z6238,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,Z7281,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R (R Z7677 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5594,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,Z6512,Z2785,Z2785⟩⟩,⟨⟨Z332,(R (R Z4256 u20 20) u84 84),Z332,Z332⟩,⟨Z1315,Z5025,Z1315,Z1315⟩,⟨Z2156,(R Z5792 u103 103),Z2156,Z2156⟩,⟨(R u107 Z3041 107),Z6726,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4523 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1451,Z5294,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6088,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4785 u20 20) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R Z6292 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3691,Z7353,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7503 u88 88),(R u65 Z26 65)⟩,⟨Z883,Z4809,Z883,Z883⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨Z2628,Z6396,Z2628,Z2628⟩⟩,⟨⟨Z189,Z4074,Z7735,Z189⟩,⟨Z1165,(R Z4958 u103 103),Z1165,Z1165⟩,⟨(R Z1974 u104 104),Z5656,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2843 40),(R Z6566 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4300 u20 20) u84 84),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1356,(R (R Z5201 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5974,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3195,(R Z6823 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u107 Z557 107),(R Z4591 u103 103),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1494 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z6148,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3506,Z7143,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7559,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),Z4852,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1789 u43 43),(R Z5524 u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2731,Z6438,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z262 14),Z4107,Z7784,(R u14 Z262 14)⟩,⟨(R Z1199 u88 88),Z4981,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2037 40),Z5708,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6658,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4356,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1390,Z5231,Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z6016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6854,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4667,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5368 u20 20) u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2516 113),Z6198,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,Z7248,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R Z7639 u88 88),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4885,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1837 40),Z5554,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2770,(R Z6480 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z300,Z4220,(R Z7845 u64 64),Z300⟩,⟨Z1254,Z5005,Z1254,Z1254⟩,⟨(R u40 Z2055 40),Z5745,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2990,Z6692,Z2990,Z2990⟩⟩,⟨⟨Z483,Z4454,Z483,Z483⟩,⟨Z1416,Z5264,Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z6056 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,Z6926,Z3353,Z3353⟩⟩,⟨⟨(R Z750 u13 13),Z4746,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),(R Z6246 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R Z7683 u88 88),(R u65 Z129 65)⟩,⟨Z1138,(R (R Z4938 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨(R u63 Z2795 63),Z6520,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z347,(R (R Z4266 u20 20) u84 84),Z347,Z347⟩,⟨Z1327,(R Z5032 u103 103),Z1327,Z1327⟩,⟨(R Z2160 u44 44),Z5807,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),(R Z6747 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z524,Z4528,Z524,Z524⟩,⟨(R (R Z1465 u84 84) u124 124),Z5308,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),Z6096,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3456,(R Z7026 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4789 u20 20) u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5436,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z6356 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,(R Z7361 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7384,(R u1 Z8 1)⟩,⟨(R u16 Z794 16),(R (R Z4795 u20 20) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6366,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z163,Z4044,Z7692,Z163⟩,⟨(R Z1144 u88 88),(R (R Z4943 u20 20) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R Z5627 u103 103),Z1949,Z1949⟩,⟨Z2810,Z6536,Z2810,Z2810⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4277 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,Z5047,Z1333,Z1333⟩,⟨(R u108 Z2176 108),(R Z5830 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6763 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z539,Z4546,Z539,Z539⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5318 u20 20) u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6114,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3472,(R Z7035 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7510 u88 88),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4827,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5477,Z1756,Z1756⟩,⟨(R Z2675 u124 124),Z6408,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,Z7754,(R u1 Z195 1)⟩,⟨Z1173,Z4967,Z1173,Z1173⟩,⟨(R u40 Z1983 40),Z5665,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2852 40),Z6584,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4326,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1362,Z5209,Z1362,Z1362⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5984 u88 88),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3209,Z6833,Z3209,Z3209⟩⟩,⟨⟨Z567,Z4606,Z567,Z567⟩,⟨(R u93 Z1499 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6162,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,Z7177,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7592,(R u65 Z65 65)⟩,⟨Z980,Z4861,Z980,Z980⟩,⟨(R Z1814 u103 103),(R Z5534 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,(R Z6450 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z283,(R (R Z4192 u20 20) u84 84),Z7792,Z283⟩,⟨Z1210,Z4989,Z1210,Z1210⟩,⟨(R u40 Z2042 40),Z5715,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5242,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z6872,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z606 108),Z4734,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1533 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6216,Z2522,Z2522⟩,⟨Z3594,Z7259,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R Z7654 u88 88),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z4921 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R Z5564 u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2776,(R (R Z6490 u64 64) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z321,Z4234,(R Z7851 u64 64),Z321⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5763 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z6704,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,Z4487,Z500,Z500⟩,⟨Z1425,Z5281,Z1425,Z1425⟩,⟨(R u45 Z2334 45),Z6066,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R Z6971 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),Z4770,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),Z6270,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,Z7326,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7390,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4058 u20 20) u84 84),(R Z7704 u64 64),(R Z167 u20 20)⟩,⟨Z1148,(R (R Z4948 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1967,Z5634,Z1967,Z1967⟩,⟨(R Z2835 u127 127),Z6552,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z356,(R (R (R Z4284 u20 20) u84 84) u103 103),Z356,Z356⟩,⟨Z1347,(R (R Z5194 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6773,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4554,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1487 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z6122 u88 88),Z2435,Z2435⟩,⟨Z3495,Z7082,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7534,(R u1 Z36 1)⟩,⟨(R Z931 u84 84),Z4838,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,Z5489,Z1761,Z1761⟩,⟨(R (R Z2679 u84 84) u124 124),Z6416,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4091 u103 103),Z7760,(R u65 Z232 65)⟩,⟨Z1192,(R Z4971 u103 103),Z1192,Z1192⟩,⟨Z2003,Z5675,Z2003,Z2003⟩,⟨(R Z2862 u64 64),Z6592,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4338 u103 103),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨(R u108 Z2279 108),Z5994,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6843,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4623 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5353 u20 20) u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3547,(R Z7214 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7618,(R u65 Z69 65)⟩,⟨(R Z986 u84 84),(R Z4868 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨Z2753,(R Z6458 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z292,Z4204,(R Z7796 u64 64),Z292⟩,⟨Z1217,(R Z4994 u103 103),Z1217,Z1217⟩,⟨(R u40 Z2047 40),Z5721,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u60 Z2947 60),Z6676,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨Z1408,(R Z5250 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z6876,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4738,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5382 u20 20) u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R Z7673 u88 88),(R u65 Z116 65)⟩,⟨Z1108,Z4926,Z1108,Z1108⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨Z2782,Z6498,Z2782,Z2782⟩⟩,⟨⟨Z328,Z4247,Z328,Z328⟩,⟨Z1307,(R Z5021 u103 103),Z1307,Z1307⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,⟨(R u60 Z3003 60),(R Z6712 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4516,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1440,(R Z5288 u103 103),Z1440,Z1440⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6082,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3422,Z6982,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4779,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u16 Z1623 16),(R Z5423 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2574,Z6278,Z2574,Z2574⟩,⟨Z3680,(R Z7341 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7489 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5462,Z1733,Z1733⟩,⟨(R u113 Z2616 113),Z6390,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z180,Z4066,Z7725,Z180⟩,⟨Z1158,Z4955,Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z5653,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6560,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4295 u20 20) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1353,(R (R Z5198 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5962,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6801,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1491 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6134,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3501,(R Z7107 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7553,(R u1 Z41 1)⟩,⟨Z936,Z4849,Z936,Z936⟩,⟨(R Z1786 u43 43),Z5516,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4096,(R Z7767 u64 64),(R u14 Z255 14)⟩,⟨(R Z1196 u88 88),Z4977,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2034 40),Z5688,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2877,(R Z6600 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4350,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1383,(R Z5227 u103 103),Z1383,Z1383⟩,⟨(R (R u108 Z2294 108) u124 124),Z6010,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3306,Z6850,Z3306,Z3306⟩⟩,⟨⟨(R Z589 u44 44),Z4656,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1507 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6192,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,Z7239,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3910 u20 20) u84 84),(R Z7629 u64 64),Z88⟩,⟨(R u29 Z1050 29),(R Z4876 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1830 40),Z5547,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2763,(R Z6474 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z297 u78 78),Z4210,(R Z7839 u64 64),(R Z297 u78 78)⟩,⟨(R Z1224 u20 20),Z5002,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2052 40),(R Z5730 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z472 14),Z4442,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,(R Z6883 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4742,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),(R (R Z5388 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z6240,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,(R Z7282 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R Z7678 u88 88),(R u65 Z126 65)⟩,⟨Z1116,Z4932,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5598,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2786,Z6514,Z2786,Z2786⟩⟩,⟨⟨Z334,(R (R Z4258 u20 20) u84 84),Z334,Z334⟩,⟨Z1321,Z5027,Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R Z5794 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u107 Z3045 107),Z6737,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4524 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1462 u124 124),Z5296,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),Z6090,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,Z7007,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4786 u20 20) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5433,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,Z7356,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7506 u88 88),(R u65 Z27 65)⟩,⟨Z900,Z4811,Z900,Z900⟩,⟨Z1737,Z5469,Z1737,Z1737⟩,⟨(R u60 Z2645 60),(R Z6398 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z190 u84 84),Z4075,Z7736,(R Z190 u84 84)⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨Z2844,(R Z6568 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4306 u20 20) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1357,(R (R Z5203 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u107 Z2235 107),Z5976,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3198,(R Z6827 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u107 Z558 107),(R Z4592 u103 103),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1495 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),Z6150,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,(R Z7144 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z7565 u64 64),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z4854,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1791 u43 43),Z5527,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z4114,Z7785,(R u14 Z267 14)⟩,⟨Z1203,(R Z4983 u103 103),Z1203,Z1203⟩,⟨(R u40 Z2038 40),(R Z5709 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6660,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4362,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1391,Z5233,Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z6018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨(R u93 Z1527 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7251,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R Z7640 u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4887,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),Z5555,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2772,(R Z6482 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z308,(R Z4222 u103 103),Z7846,Z308⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2056 40),Z5748,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2991,Z6694,Z2991,Z2991⟩⟩,⟨⟨Z488,Z4462,Z488,Z488⟩,⟨(R u60 Z1417 60),(R Z5269 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6058,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(R Z6931 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z767,Z4747,Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5398 u20 20) u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R Z6248 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R Z7289 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R (R Z7684 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z4939 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u40 Z1936 40),Z5606,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2796 63),Z6524,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4270 u20 20) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1328,(R Z5034 u103 103),Z1328,Z1328⟩,⟨(R Z2162 u44 44),Z5809,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3061 60),Z6753,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z533,Z4534,Z533,Z533⟩,⟨(R u29 Z1469 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z6098 u64 64),Z2382,Z2382⟩,⟨Z3458,Z7028,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z4790 u20 20) u84 84),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5438,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z6358,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3735,Z7364,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,Z7385,(R u1 Z11 1)⟩,⟨(R u16 Z796 16),(R (R Z4797 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6368,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4054,(R Z7696 u64 64),(R Z164 u20 20)⟩,⟨(R Z1145 u88 88),(R (R (R Z4944 u20 20) u84 84) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R Z5628 u103 103),Z1956,Z1956⟩,⟨Z2817,Z6546,Z2817,Z2817⟩⟩,⟨⟨Z353,(R (R Z4278 u20 20) u84 84),Z353,Z353⟩,⟨Z1335,Z5049,Z1335,Z1335⟩,⟨(R u108 Z2177 108),Z5845,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6768,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4547,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1484 93),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6116,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3488,(R Z7036 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R (R Z7511 u64 64) u88 88),(R u65 Z32 65)⟩,⟨Z926,Z4829,Z926,Z926⟩,⟨Z1757,Z5479,Z1757,Z1757⟩,⟨(R (R Z2676 u84 84) u124 124),Z6410,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4087,Z7756,(R u65 Z221 65)⟩,⟨Z1174,Z4968,Z1174,Z1174⟩,⟨(R u40 Z1984 40),Z5667,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2853,Z6586,Z2853,Z2853⟩⟩,⟨⟨(R u40 Z369 40),Z4330,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5988,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6838 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4608,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1500,(R (R Z5347 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6168 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3543,Z7183,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7596 u64 64),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),Z4863,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨Z2749,(R Z6452 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z285,Z4198,(R Z7793 u64 64),Z285⟩,⟨Z1211,Z4991,Z1211,Z1211⟩,⟨(R u40 Z2044 40),(R Z5717 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2939 113),(R Z6670 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z6028 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z6873 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4735 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1535 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6218,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3994,(R Z7655 u88 88),(R u1 Z103 1)⟩,⟨Z1096,Z4922,Z1096,Z1096⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨Z2778,(R (R Z6492 u64 64) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z322,Z4236,(R Z7852 u64 64),Z322⟩,⟨(R u93 Z1292 93),Z5016,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5764 u103 103),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2998 u124 124),(R Z6706 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z501,Z4494,Z501,Z501⟩,⟨(R u60 Z1426 60),Z5283,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),Z6068,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,(R Z6973 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z776,Z4773,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5413 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,Z7330,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7394 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z6384,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z172,(R (R Z4060 u20 20) u84 84),Z7720,Z172⟩,⟨Z1149,(R (R Z4950 u20 20) u84 84),Z1149,Z1149⟩,⟨Z1968,Z5643,Z1968,Z1968⟩,⟨(R Z2836 u103 103),Z6554,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4288 u20 20) u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1348,(R (R Z5195 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5956,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨(R u107 Z548 107),Z4556,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1488 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u40 (R u16 Z2444 16) 40),(R Z6124 u88 88),(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,⟨Z3496,(R Z7083 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7537,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),Z4839,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,Z5499,Z1762,Z1762⟩,⟨(R (R Z2680 u84 84) u124 124),Z6426,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4092 u103 103),Z7761,(R u65 Z233 65)⟩,⟨Z1193,Z4972,Z1193,Z1193⟩,⟨(R u40 Z2031 40),Z5676,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2867,Z6594,Z2867,Z2867⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4340 u103 103),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1375,Z5222,Z1375,Z1375⟩,⟨(R u108 Z2281 108),Z5996,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6845,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4636 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1504 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6182,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3548,(R Z7232 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7621,(R u65 Z70 65)⟩,⟨Z988,Z4869,Z988,Z988⟩,⟨(R u40 Z1824 40),(R Z5543 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2754,(R Z6460 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z294 u78 78),Z4206,Z7833,(R Z294 u78 78)⟩,⟨Z1221,Z4997,Z1221,Z1221⟩,⟨(R u40 Z2048 40),(R Z5725 u103 103),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u60 Z2958 60),Z6678,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6038,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z6877 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4739,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5383 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6230 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z7279,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R Z7674 u88 88),(R u65 Z117 65)⟩,⟨Z1111,Z4928,Z1111,Z1111⟩,⟨(R u108 Z1864 108),Z5587,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2783,Z6500,Z2783,Z2783⟩⟩,⟨⟨Z329,Z4248,Z329,Z329⟩,⟨Z1309,Z5022,Z1309,Z1309⟩,⟨Z2146,Z5784,Z2146,Z2146⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6719 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z508 u78 78),Z4520,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1442,(R Z5290 u103 103),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6084,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3427,Z6987,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4780,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R Z1628 u64 64),Z5426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2575,Z6280,Z2575,Z2575⟩,⟨Z3689,(R (R Z7342 u64 64) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R Z7501 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z4068,Z7727,Z185⟩,⟨Z1160,Z4956,Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z5654,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6562,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4296 u20 20) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,(R (R Z5199 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5964,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6813,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨(R u93 Z1492 93),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6136,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R (R Z7117 u64 64) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7555,(R u1 Z42 1)⟩,⟨Z953,Z4850,Z953,Z953⟩,⟨(R Z1787 u43 43),Z5521,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2719 113),Z6434,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4102,(R Z7768 u64 64),(R u14 Z256 14)⟩,⟨(R Z1197 u88 88),Z4979,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2035 40),Z5698,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6654,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4352,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,Z5228,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,Z6851,Z3310,Z3310⟩⟩,⟨⟨Z593,Z4659,Z593,Z593⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5363 u20 20) u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2514 113),Z6194,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7242,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3974,(R Z7631 u64 64),(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),(R Z4879 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z1831 40),Z5549,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2764,(R Z6476 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z298 u78 78),Z4211,(R Z7842 u64 64),(R Z298 u78 78)⟩,⟨(R Z1226 u20 20),Z5003,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2053 40),Z5733,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2978,(R Z6688 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z475,Z4444,Z475,Z475⟩,⟨Z1413,(R Z5260 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6052,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R Z6889 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z724,(R Z4743 u103 103),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2532 49),Z6242,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,Z7285,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4018 u103 103),(R Z7680 u88 88),(R u65 Z127 65)⟩,⟨Z1119,Z4933,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨Z340,(R (R Z4260 u20 20) u84 84),Z340,Z340⟩,⟨Z1322,(R Z5029 u103 103),Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z5797,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6742,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨(R (R Z1463 u84 84) u124 124),Z5303,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),Z6092,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,(R Z7008 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4787 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1654 u88 88),Z5434,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,Z7357,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7507 u88 88),(R u65 Z28 65)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1749,(R Z5473 u103 103),Z1749,Z1749⟩,⟨(R Z2651 u20 20),(R Z6400 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z191 u84 84),Z4078,Z7738,(R Z191 u84 84)⟩,⟨Z1170,Z4961,Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z5659,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u40 Z2846 40),Z6578,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z365,(R (R Z4308 u20 20) u84 84),Z365,Z365⟩,⟨Z1358,(R (R Z5204 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u107 Z2241 107),Z5978,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3206,(R (R Z6828 u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z559,Z4595,Z559,Z559⟩,⟨(R u93 Z1496 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),Z6152,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3528,Z7161,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R Z7576 u88 88),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4855,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1799 107),Z5530,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2736,Z6442,Z2736,Z2736⟩⟩,⟨⟨Z270,Z4115,(R Z7786 u64 64),Z270⟩,⟨Z1204,Z4984,Z1204,Z1204⟩,⟨(R u40 Z2039 40),Z5710,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2895 49),Z6662,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1393,Z5235,Z1393,Z1393⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6020,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3314 u127 127),Z6869,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4704,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1528 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,Z7252,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3985 u20 20) u84 84),(R Z7641 u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4894,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5559 u103 103),Z1847,Z1847⟩,⟨Z2773,(R Z6484 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z309,(R Z4224 u103 103),(R Z7847 u64 64),Z309⟩,⟨(R u29 Z1267 29),Z5008,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,(R Z5753 u103 103),Z2083,Z2083⟩,⟨(R Z2993 u124 124),Z6696,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨Z1419,(R Z5277 u103 103),Z1419,Z1419⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R Z6947 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z771 u80 80),Z4749,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z6254,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,(R Z7291 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z4034,(R (R Z7686 u64 64) u88 88),Z139⟩,⟨Z1141,(R (R Z4940 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u40 Z1937 40),Z5608,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2802 63),Z6528,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4272 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,Z5037,Z1329,Z1329⟩,⟨(R u108 Z2164 108),Z5812,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z3067 60),Z6755,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z534 u43 43),Z4536,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u29 Z1470 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6100 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,Z7029,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R (R Z4791 u20 20) u84 84) u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5441,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6360,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3739,Z7368,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36016 ok36016)
