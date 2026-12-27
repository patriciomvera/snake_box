import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 1099009158747635760) (lf 90117)) (node (lf 3154436103) (lf 7527082313574408159256) (lf 3154436103) (lf 3154436103)) (node (lf 7822338331541218279556) (lf 140747891441684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 860261) (lf 140747018207246) (lf 860261) (lf 860261))) (node (node (lf 4899151881) (lf 810737552788455440) (lf 135255768875116) (lf 4899151881)) (node (lf 61026184060967) (lf 112163608428616) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097415308) (lf 130849266073627) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 747680004065984534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175854089) (lf 1008900885470511148) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 7969660047360073564168) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986913369) (lf 1044943972181000224) (lf 7986913369) (lf 7986913369))) (node (node (lf 48930482233367) (lf 6715389541134645952528) (lf 48930482233367) (lf 48930482233367)) (node (lf 2056381) (lf 9298167929425630068808) (lf 2056381) (lf 2056381)) (node (lf 1585320401323098144) (lf 8781695088973470040072) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211543) (lf 1153055656032239652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3490145) (lf 130854232637496) (lf 1597579)) (node (lf 3288653833) (lf 8855446045267516456984) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 16844718112) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 8560262105793049591822) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 11544059948) (lf 1153056759033544792) (lf 9597722763)) (node (lf 131404458745999) (lf 131955623329876) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158293) (lf 13154607172) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363565) (lf 108861718052886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1135001672419491884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 1098953083653980168) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 747687701318516772) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107194376) (lf 9297969740255699828752) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548469) (lf 1130485978969063432) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 140746883858444) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 8560172046994641551398) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 10920940896786848186376) (lf 100067101294636) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119310502109321) (lf 972867689868099620) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 972858889278324756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 819754091852234782) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 16846094424) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1098968476816801824) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 6346364587667236257808) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1135002771931119662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 8707610875103090622472) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 140748494602276) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269899) (lf 9298167898639304491024) (lf 1269899) (lf 1269899)) (node (lf 17248542905) (lf 1130531058946473992) (lf 17248542905) (lf 17248542905)) (node (lf 7852564549) (lf 129751768203276) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 972878680487821360) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 135253218738246) (lf 9597689991)) (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 972868789379727398) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 107762072190996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 16912449571) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 112155421147166) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577716423) (lf 5239505895649074839560) (lf 16577716423) (lf 16577716423)) (node (lf 139104664461525) (lf 134148203610144) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632912558071889926) (lf 9664315408) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107974297) (lf 900819986267308086) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 107761266884616) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 118758262374436) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 819738698689265688) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 738668407435853838) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 15972810800) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7305793459875714990136) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 7527091320773662916632) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 738675561106538518) (lf 1630279) (lf 1630279)) (node (lf 860233) (lf 9002839848374808018958) (lf 860233) (lf 860233))) (node (node (lf 110511187370119) (lf 774708756306296856) (lf 17181868148) (lf 110511187370119)) (node (lf 91276186993368266130636814) (lf 131954818023496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322848423038629232654) (lf 17181138992) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 131407344877742) (lf 1044917583901622294) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612301) (lf 810743601377476654) (lf 26940249612301) (lf 26940249612301)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 82472499068936) (lf 15101272277) (lf 15101272277)) (node (lf 7986683961) (lf 15972810784) (lf 7986683961) (lf 7986683961))) (node (node (lf 18143619751945) (lf 8855211853688846254096) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056383) (lf 9298167931624653324364) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 9003083039456151584776) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 1044926379994775590) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3195235) (lf 8560262128882793775160) (lf 1089541)) (node (lf 7046750217) (lf 11677319198) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 127553751547936) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 8781695092272004923406) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 11678277678) (lf 1153056760107286632) (lf 13624270987)) (node (lf 1071961176664260750) (lf 138554572243056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1044942876092203076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 129752439291926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 1080973874818842696) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 8264952088618760306734) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 6789140484234552836104) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037500) (lf 8560036937906308562980) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119307280507017) (lf 9297978747454954586128) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 747682759421771784) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 8560027917512914272268) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 118758396592166) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 130855037943876) (lf 11074183301)) (node (lf 7181033515) (lf 116559775957036) (lf 7181033515) (lf 7181033515)) (node (lf 972888033719779464) (lf 1098968479434702884) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 90169885884436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7527046280383705464964) (lf 639043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 954862082686615582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 16846258284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 828753594659684384) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 7526956208386795044880) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 8855446057362144362542) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 9127198728) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 8707691955289546227748) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572614550798350) (lf 95667712540696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140750240579768) (lf 1130538755527983112) (lf 140750240579768) (lf 140750240579768)) (node (lf 16443580645) (lf 1153040261258608652) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 1098979471933243440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 127557845188696) (lf 10134610055)) (node (lf 130303739125925) (lf 12080234548) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1130533259983028262) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211051) (lf 127553281785876) (lf 7584211051) (lf 7584211051))) (node (node (lf 96216999387271) (lf 94568939094046) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 123151745400862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621060246) (lf 6051171642093026263048) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1135041812513980628) (lf 972878680487821344) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893319) (lf 138548129792016) (lf 10268893319) (lf 10268893319)) (node (lf 516157) (lf 954863182198456374) (lf 516157) (lf 516157)) (node (lf 794719) (lf 108860778528776) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338053) (lf 954846689523646488) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412128261) (lf 16845488142) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 9076536752677232869390) (lf 16040927463) (lf 16040927463)) (node (lf 3424585) (lf 1062968266563715120) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 8781532985775163473976) (lf 1335429)) (node (lf 1035923583015338118) (lf 8265042148516679974936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 891797948437413910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 8560172033800502018062) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 110511187435657) (lf 819744752580083736) (lf 9003056061838852423768) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 123158993305676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512450370236071954) (lf 12349300792) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 62129856913457) (lf 90170020102166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 1135002774548742190) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 819749695416352812) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272217) (lf 747672307484590088) (lf 15101272217) (lf 15101272217)) (node (lf 7047159865) (lf 1044953867785797664) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945329673) (lf 783705505234534416) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 1135039055815114830) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 8559928838321111941132) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522847) (lf 140748628820006) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 8707908139066776682552) (lf 4630618117)) (node (lf 3825508361) (lf 13690830878) (lf 3825508361) (lf 3825508361)) (node (lf 12101532535098123534404) (lf 17181925408) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129722466349) (lf 1153055654555844622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740152582149) (lf 12080930868) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941189365777) (lf 1008900880973791262) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 140750642962500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663525096) (lf 8781695096670051434518) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9297978763947629002798) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 8707601867903835865096) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 828752495148138532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007049) (lf 8855355968876922372112) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 882790748243132424) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 9395634188) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 9002983976757023670310) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8560262135479863541828) (lf 1105927)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 140754334023716) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057627309) (lf 9002758786880050085908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 918834384642424862) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 16846323828) (lf 14967054535) (lf 14967054535)) (node (lf 8389566517) (lf 1071947978161569824) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 9297843639466133225488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 8265060178308352278580) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1071931485487235080) (lf 6241820749) (lf 6241820749)) (node (lf 17249050849) (lf 107763145932836) (lf 17249050849) (lf 17249050849))) (node (node (lf 53328528793617) (lf 112160387203096) (lf 53328528793617) (lf 53328528793617)) (node (lf 565315) (lf 85221546655756) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 738668406630514702) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1044942872669356080) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 135254426697816) (lf 13355901063)) (node (lf 846771849111306380) (lf 138550545711156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 140748629696550) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 17181081620) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95667176464522) (lf 123156241842206) (lf 95667176464522) (lf 95667176464522)) (node (lf 134702591025331) (lf 1135023662652096542) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 8559928836122088685576) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 1107986671322202144) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 819738705199775878) (lf 819734300642754576) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516139) (lf 8855446061760190873654) (lf 516139) (lf 516139)) (node (lf 778271) (lf 127552476479496) (lf 778271) (lf 778271)) (node (lf 3211529) (lf 9002983975657512042532) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 698140415546802196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 882783596853985294) (lf 16577847527) (lf 16577847527)) (node (lf 3440973) (lf 140751984590896) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 9002902921859335503928) (lf 1335431)) (node (lf 3825524773) (lf 1008889885857792024) (lf 3825524773) (lf 3825524773)) (node (lf 1035937878814244998) (lf 1098963531296833558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033566408) (lf 118756785979406) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 900803497552822404) (lf 1335326) (lf 9003074076237361938520) (lf 900803497552822404)) (node (lf 131403384971407) (lf 15033172046) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990867) (lf 1130537659237564472) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171696) (lf 972859988790083606) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731948684) (lf 1008905283517022260) (lf 9731948684) (lf 9731948684)) (node (lf 93694038668630720082395158) (lf 918828887218683948) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307448473) (lf 9127067656) (lf 119311307448473) (lf 119311307448473)) (node (lf 13872483031964266987576) (lf 1099005860212703264) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 48932092911641) (lf 7527082309176361648144) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548349) (lf 698134917183275016) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9395503116) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 9002839861568947552294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 9003083065844430651448) (lf 78582687194285503361908741)) (node (lf 7046897713) (lf 16107044894) (lf 7046897713) (lf 7046897713)) (node (lf 128107668906183) (lf 137999715532836) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 9002686729286012026900) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 12214362166) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688721) (lf 95662746484766) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307415701) (lf 972886381565771846) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896979) (lf 11006148640) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981044251920580612) (lf 1135023667417153620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322663) (lf 9298059828740921819182) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 1062939679261065252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 972878684850667656) (lf 1080943082922950672) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516127) (lf 10402988040) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 8560172032700990390284) (lf 7047258181) (lf 7047258181)) (node (lf 3522869) (lf 9003083055948826001446) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 127556637229126) (lf 1543626759)) (node (lf 59926403964965) (lf 11677581358) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 882796796832153638) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 101165002326036) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 16107044899) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 1080963973643681822) (lf 1482805) (lf 1482805)) (node (lf 14564253847) (lf 2097403) (lf 14564253847) (lf 14564253847)) (node (lf 112434676543674628493180980) (lf 118753161773088) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 17044108140563) (lf 98965710602256) (lf 17044108140563) (lf 17044108140563)) (node (lf 466997) (lf 8265096207105371308084) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 131951596797976) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 16845471756) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 972855590743441422) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 140750776483888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1140924421) (lf 9664225296) (lf 134155988795496) (lf 1140924421)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1269808) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110620845065368920025317422) (lf 9003074038853966594068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 6715398563727063498796) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 666607513789169672) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 1044942872669356064) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 1008885487810887696) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 1080973869248528456) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 17180983304) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 1153049058962374692) (lf 3457297) (lf 3457297))) (node (node (lf 1026919682161262724) (lf 7822203197156533583896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 882790749048438804) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 1062927584633159694) (lf 16577781927) (lf 16577781927)) (node (lf 3408207) (lf 1108013059601662000) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 1108016358136594480) (lf 155653)) (node (lf 6912598055) (lf 810731501045317656) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 140754333892628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161865) (lf 101164599672846) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760533807327459983364) (lf 878301992559493136) (lf 17181802604) (lf 79791760533807327459983364)) (node (lf 61026184060943) (lf 13422411848) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 130852286480432) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913796782) (lf 82466593570838) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26940249612303) (lf 1080971124496269356) (lf 26940249612303) (lf 26940249612303)) (node (lf 6936804533563976614036) (lf 8855220876281263800364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 8559955857719852957704) (lf 6510288921) (lf 6510288921)) (node (lf 7986913337) (lf 14496235552) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301641) (lf 7527046280379342618640) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 1008918473160114252) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 9003056017858387312648) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 828753594659766310) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3514795) (lf 134152767569976) (lf 1335443)) (node (lf 7046832167) (lf 9298167903037351002136) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745223) (lf 107762541953056) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 8781623034677966864398) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 11543273516) (lf 1153052362060709992) (lf 11476770955)) (node (lf 855780147877691534) (lf 138552693194836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 16845930564) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 8560181045397803286550) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5570224147) (lf 1080963977066709046) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 9298113870836938735660) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 140746615422984) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 6789149506826970382372) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 819734302253563920) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548461) (lf 85221278220296) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 6125057699778824273932) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 108862791794726) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 118760409858116) (lf 10000375941)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1044925283906158628) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 1062930883167911956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835717) (lf 13690830883) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914795126800) (lf 900818886352863262) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 15570526312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 1107975676205760544) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 6420151563962208682000) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 8265096203806836424750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 9002758780282980319240) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 101166076067876) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18144022421519) (lf 9298239956233342550032) (lf 18144022421519) (lf 18144022421519)) (node (lf 17248526521) (lf 1130533257969762312) (lf 17248526521) (lf 17248526521)) (node (lf 7852564517) (lf 130851279847436) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 1044936275599491120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 17181491270) (lf 10134560903)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601153092) (lf 1044926383417786406) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298226494919463764140) (lf 108861583835156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81604190059559036492267526) (lf 16912769148) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 1008918473160097822) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577519767) (lf 630578717843881992) (lf 16577519767) (lf 16577519767)) (node (lf 139104664461493) (lf 135247849455648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615582834835) (lf 116557896908816) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 8265042165009354391606) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232471756) (lf 7969876220142187741192) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 900803493189894168) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 85221681004558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 90169483231246) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 16509747248) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 107764488110136) (lf 1106053)) (node (lf 127005338427527) (lf 819738700300075032) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027628456416746422278) (lf 747682760361295894) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132506789404873) (lf 9076626824669780443150) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84122371432581) (lf 878296495538143256) (lf 17181884534) (lf 84122371432581)) (node (lf 91277957943850287122169894) (lf 138551887888456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879339945998) (lf 882806692436803640) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1062931982679539734) (lf 1974385) (lf 1974385))) (node (node (lf 26940249612297) (lf 819750800632234030) (lf 26940249612297) (lf 26940249612297)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 7969669054559328321544) (lf 14564368585) (lf 14564368585)) (node (lf 7852597337) (lf 16375513120) (lf 7852597337) (lf 7852597337))) (node (node (lf 31338296188949) (lf 9297933711458680799248) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466539) (lf 1080980466318344270) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 6051171644292049518604) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 1071947978161651750) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 8707836081472738623544) (lf 1409359877)) (node (lf 3825606693) (lf 12080021534) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 138004279394336) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 9003056021156922195982) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624500363) (lf 11677491246) (lf 1153055660864077932) (lf 13624500363)) (node (lf 1071961176664227982) (lf 783720896249823262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 1130531062973005892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 130851950936086) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 112155421147171) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 819750794927980590) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (node (lf 1711436585662906428) (lf 9002758795676143108132) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094446217) (lf 7822320286348798918672) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 1130494775062216712) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1153011673955860492) (lf 1925315) (lf 1925315)) (node (lf 3522863) (lf 127554489745446) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 134153572876356) (lf 13221666949)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1130537657895387172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 8707601874500905631764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401546) (lf 1597518) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 1008905279020367902) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 15973179502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566579) (lf 11140382752) (lf 8389566579) (lf 8389566579))) (node (node (lf 810731505810817156) (lf 684626313432203280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 972852292208689160) (lf 6510321749) (lf 6510321749)) (node (lf 1720439936224313406) (lf 9002839860469435924516) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 86441664369572064459407374) (lf 98966247473176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17181425852) (lf 140747891343368) (lf 17181425852) (lf 17181425852)) (node (lf 15638241477) (lf 1153055654421626892) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 1107986671322202160) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 129756868477016) (lf 11208351879)) (node (lf 130303739125901) (lf 116560312827956) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1071947981182058534) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 129752305074196) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 95668450738206) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 131948912164894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108004269683425430) (lf 6124958618387998687240) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1135041812513980596) (lf 1044936275599491104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282175639) (lf 774698303697960976) (lf 12282175639) (lf 12282175639)) (node (lf 499763) (lf 1008906378532208694) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 7969885227341442498568) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 1008889885857398808) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 1044920335231418382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 747675606690611214) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 1071975465952673840) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 108863999754296) (lf 1597573)) (node (lf 1035927981061849222) (lf 9298059816646293913624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 10403102742) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 108861181181966) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 684626317392527492) (lf 89620398850072) (lf 9076843038133824847960) (lf 684626317392527492)) (node (lf 91277957943849737030778894) (lf 131955086458956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1745107) (lf 16845832248) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 9076536757075279380502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724123619464) (lf 819754099167117364) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 74770012176392) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338862825560) (lf 1098997064119549984) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846101) (lf 8264925050528321617936) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 9298167936022699835476) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 738667307118886924) (lf 843811) (lf 843811)) (node (lf 3195173) (lf 101166210285606) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 9003056044246666379320) (lf 2483200005)) (node (lf 7046897701) (lf 639006) (lf 7046897701) (lf 7046897701)) (node (lf 12101460469257547055112) (lf 747687708499165220) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 68726792429613) (lf 675621310113693716) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 12080144436) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 1080958476085461022) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 140754334285892) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 747687700647411744) (lf 1990771) (lf 1990771))) (node (node (lf 46732801122323) (lf 131954482479182) (lf 46732801122323) (lf 46732801122323)) (node (lf 100617327796375) (lf 900815588220796974) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 9002749773083725561864) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 11006246948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828746454143238280) (lf 9298077826646756917264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 1130511267736879112) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1044912086343614476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 8707908129171172032550) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3506553) (lf 8707836088069808390212) (lf 1543577607)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 91269867372582) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 9932505108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17043571204107) (lf 15033172003) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308953267) (lf 100060793061406) (lf 16308953267) (lf 16308953267)) (node (lf 16577716441) (lf 16510050422) (lf 16577716441) (lf 16577716441)) (node (lf 7852564533) (lf 1098969576328445984) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087049461892) (lf 9663922192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466999) (lf 8855355988668131672116) (lf 466999) (lf 466999)) (node (lf 8389369941) (lf 1098953083654111240) (lf 8389369941) (lf 8389369941)) (node (lf 17248952545) (lf 8560172045895129923620) (lf 17248952545) (lf 17248952545))) (node (node (lf 53328528744465) (lf 10201186328) (lf 53328528744465) (lf 53328528744465)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 747675606019473422) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 1098986069003108400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 17181638744) (lf 13356032135)) (node (lf 1062952877763674276) (lf 109963377180726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 140754334040102) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 9002983966861419020308) (lf 7449960527) (lf 7449960527))) (node (node (lf 95667176464518) (lf 138549404860446) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702322573477) (lf 1080987063388209182) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 9002650693891923230728) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 891820483057057824) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 900799095143383056) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 9298167919530025418806) (lf 516123) (lf 516123)) (node (lf 1843423) (lf 129751499767816) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1153040262869221412) (lf 3326217) (lf 3326217))) (node (node (lf 810742502000967812) (lf 9297933715856727310360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 85222083526676) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 9529851918) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 1062977062656868400) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 118759604551736) (lf 1597575)) (node (lf 2617548809) (lf 1080947480969461784) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 90170355646496) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803498022609030) (lf 548894) (lf 1153051261475323992) (lf 900803498022609030)) (node (lf 105015105872015) (lf 16107044942) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1107986671322202139) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138928) (lf 1107967979624464406) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731948680) (lf 1080962877555081268) (lf 9731948680) (lf 9731948680)) (node (lf 93696104730989123407855654) (lf 8265060173910305767468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 972852292208558088) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338057388088) (lf 1099008059235991584) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846089) (lf 810727102998806544) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 1130481580922486792) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 972854491231813644) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 9076626837863919976486) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9076897063737167347768) (lf 9463472261)) (node (lf 7046832137) (lf 16912449566) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125705) (lf 882795697320525860) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 81367081943060) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 1008901980485435422) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771093) (lf 1044943975603830854) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 972867685371379744) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645284720644) (lf 1135039060579942512) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135801968320663) (lf 954858784151945262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1071946878650023972) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878684850651272) (lf 1134986279256702992) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564855) (lf 16845438984) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1153029266142167052) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 1153052357631524902) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 129755660517446) (lf 4764852231)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053954476615417994) (lf 891803996086911014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368016167116) (lf 7969822183543728963604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863553039) (lf 16107462768) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412517) (lf 1135007169977434142) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577667223) (lf 1044953871208480856) (lf 16577667223) (lf 16577667223)) (node (lf 139104664576213) (lf 127550328537120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17044108140551) (lf 100065222246416) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825639449) (lf 8855446060660679245876) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 8560117987306438590472) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1062934733606715404) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1071934784021987342) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 14496235568) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1677860873) (lf 13087408144) (lf 135255500439656) (lf 1677860873)) (node (lf 1062952877763625100) (lf 123157516910646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 2056240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 9076897043945958047764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143082831885) (lf 900827139401121836) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702591025317) (lf 7379481350381815316524) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 666607514862911496) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781943) (lf 140750642249760) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 1080943082922557456) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 1135017065582280776) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517664) (lf 8560262102494514708488) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522833) (lf 9003074047650059616292) (lf 3522833) (lf 3522833))) (node (node (lf 8412526040113556504708) (lf 8264925054926368129048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 10403086356) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1071934784022118414) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 140753058463792) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3342675) (lf 140753461166128) (lf 155659)) (node (lf 88859811120685952352403462) (lf 7822230218754297856024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 85222217744406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 925801) (lf 7969822180245194080270) (lf 925801) (lf 925801))) (node (node (lf 84122371432583) (lf 10201096216) (lf 134156391448686) (lf 84122371432583)) (node (lf 61026049810471) (lf 116561655005256) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 134150821412912) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268718) (lf 10066591766) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 18143082815497) (lf 1135001675037114412) (lf 18143082815497) (lf 18143082815497)) (node (lf 9002857885867424759972) (lf 9297942734051098345516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 8707529810309797806088) (lf 5973286937) (lf 5973286937)) (node (lf 7986815065) (lf 15570108448) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945346057) (lf 774698305979777040) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 1135019264605536332) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 1153049057083326472) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 11140464678) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3539297) (lf 135252279214136) (lf 1597587)) (node (lf 3825524745) (lf 9298239960631389061144) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 1269792) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 9002983963562884136974) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 13087637548) (lf 9076897090125446414440) (lf 13624254603)) (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 972885282054144068) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 118757322850326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 6125057697579801018376) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 91270471270436) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 8264961079325340647440) (lf 101715094462613) (lf 101715094462613)) (node (lf 2072765) (lf 137997836353544) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 738667307924226060) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 7969885243834116915238) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 127556503011396) (lf 11074117765)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 1062939682415673380) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 1098959680723746836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 774698310208405636) (lf 13690830915) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 918833285130780702) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 16846225512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 140748494503968) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235077) (lf 6715299469142098378768) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 8855392014166615818286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 1153012773199069192) (lf 1663131) (lf 1663131)) (node (lf 210014640652350) (lf 7969822192339821985828) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86441664234464075638292494) (lf 10200793112) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12752224440) (lf 1130534357481406472) (lf 12752224440) (lf 12752224440)) (node (lf 6778560549) (lf 17181016076) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 1062950674377408560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 8560262136579375169606) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 109963242962996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052438445024641036) (lf 1130531060959739942) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298240007367613317292) (lf 8560181044298291658772) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370723237347941498886) (lf 16912449603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 1135019264605519902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568621060294) (lf 76974940848136) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 139104664330421) (lf 17180262432) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893331) (lf 123154966773776) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 9298059833138968330294) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 918817891967811608) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 828747553117241358) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798663) (lf 7969732108252646506510) (lf 7986798663) (lf 7986798663)) (node (lf 3342663) (lf 2097200) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 7969876246530466807864) (lf 1138821)) (node (lf 819750800901554310) (lf 8264961083723387158552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 85222217875478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 7305793436785970806798) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110510650499205) (lf 783715955561054232) (lf 8707908156658962727000) (lf 110510650499205)) (node (lf 91277957880799342247591950) (lf 13690847308) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 1130511270958104632) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1107967979624333334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035244966473436872712) (lf 1008901984982138926) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9002857885867424645268) (lf 8855247897879028072492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368537) (lf 8707538817509052563464) (lf 14564368537) (lf 14564368537)) (node (lf 7852597305) (lf 16509747232) (lf 7852597305) (lf 7852597305))) (node (node (lf 48930482233365) (lf 6641611572038928285712) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466523) (lf 1135023662652096590) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 639588116121894924) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473695) (lf 1098969576328527910) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 9002983986652628320312) (lf 4630585349)) (node (lf 3288637449) (lf 12214255646) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 134150821412896) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 9076842997451894620174) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 1153056760509939822) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 918828887084204062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 1130537660042870852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 17181098006) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 112163272900684) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 7969732104954111623176) (lf 1810643) (lf 1810643)) (node (lf 1711436585126035516) (lf 9076545771971115532324) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280490633) (lf 8265042144118633463824) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 85221278351368) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 747674507178983436) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 129753513033766) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 135253084520516) (lf 13221798021)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 1130538757407031332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091597) (lf 1153011674492731412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 1080962874132037662) (lf 12148170899) (lf 12148170899)) (node (lf 14564352199) (lf 16846274670) (lf 14564352199) (lf 14564352199)) (node (lf 8389566565) (lf 1044926379994693664) (lf 8389566565) (lf 8389566565))) (node (node (lf 954846693886673028) (lf 7822104113566684741648) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 8265042163909842763828) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 1044909887320358920) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686305) (lf 9076626836764408348708) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 18144022437905) (lf 100065759117336) (lf 18144022437905) (lf 18144022437905)) (node (lf 17181425848) (lf 140754333794312) (lf 17181425848) (lf 17181425848)) (node (lf 15638241445) (lf 6051198666989325418510) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 140749836845104) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 130856380121176) (lf 13355835527)) (node (lf 130304812884133) (lf 123157382692916) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1130537658029604902) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 134150351650836) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 98966985670686) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740197) (lf 138546787237918) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568620961942) (lf 639585917098639368) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1135041812513849524) (lf 1062950674377408544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159251) (lf 783705503086919696) (lf 12282159251) (lf 12282159251)) (node (lf 499755) (lf 1080963973643878454) (lf 499755) (lf 499755)) (node (lf 778319) (lf 8560181037701221892104) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 17181212708) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044026257412) (lf 1134990677302820888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 1071941932995690510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 8560036925811680657422) (lf 15638257863) (lf 15638257863)) (node (lf 3375437) (lf 1098997064119550000) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 7969885253729721565240) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9298077831044803428376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 1044920335768289302) (lf 13490512007) (lf 13490512007)) (node (lf 128108541542600) (lf 7969885230639977381902) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 1153049062452035672) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1130522266074546232) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662171752) (lf 1153011674626949142) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79724123619464) (lf 98966985883700) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258007) (lf 900814488709169196) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622493385) (lf 828737101985218568) (lf 123709622493385) (lf 123709622493385)) (node (lf 1693418338862825528) (lf 140751984590880) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31338296188937) (lf 8855220860888101011472) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056347) (lf 9298239993616737894484) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 747674506507845644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 9076843020541638803512) (lf 4630683653)) (node (lf 7046733833) (lf 14227767326) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 1130494776941264932) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162339885) (lf 7969669061156398088212) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719377) (lf 1135001672419213342) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 13288824902) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 90163174998048) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 138551552344142) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 8265042160611307880494) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 9076536749378697986056) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 972867685371478052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972861642219094152) (lf 954842291477528592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 891797947497889800) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 140746883989516) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 9003056034351061729318) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 1153055658179723332) (lf 2617319431)) (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 137999849750566) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 1098959680723877908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308920467) (lf 954863182198259742) (lf 16308920467) (lf 16308920467)) (node (lf 14967054487) (lf 16846340214) (lf 14967054487) (lf 14967054487)) (node (lf 7852433461) (lf 101158828245024) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813060) (lf 94567664025616) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655833) (lf 9298077846437966217268) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 140746615554056) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 9002893903664964468772) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 614467) (lf 85221546786828) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 78068547059726) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 140750642249776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 116561319460899) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 112162400469046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 101165472088112) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 9003056024455457079316) (lf 7449927759) (lf 7449927759))) (node (node (lf 95667109314694) (lf 783720904101576748) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 1135039055815114782) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288981) (lf 1152999579059339272) (lf 6510288981) (lf 6510288981)) (node (lf 974963) (lf 13153894432) (lf 974963) (lf 974963))) (node (node (lf 18143619768341) (lf 79170071937040) (lf 18143619768341) (lf 18143619768341)) (node (lf 417835) (lf 8265060189303468556360) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 130851011411976) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8707908128071660404772) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682631049378) (lf 7379481339386699038744) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 747682760227078164) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 972855590743572494) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 1071984262045827120) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 127555697705016) (lf 1204363)) (node (lf 7046750245) (lf 1134990677303214104) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 91269867290656) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803498022609028) (lf 1597470) (lf 9076897081329353392216) (lf 900803498022609028)) (node (lf 131404458746023) (lf 16912449614) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 891820488761327684) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921200) (lf 101165136543766) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9731932296) (lf 1135006073083625524) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 9298077842039919706156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627771322520) (lf 1044909887320227848) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693417238545760312) (lf 140753461166112) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84628054252200188107210772) (lf 7822230214356251344912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 698139315229851656) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1062926485121400844) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 7305793449980110340134) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 108864805060676) (lf 10000343173)) (node (lf 7046897673) (lf 95669054717996) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147913) (lf 11007123492) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 828743699054985236) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95117487743109) (lf 13422362659) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703085) (lf 1080959575597105182) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 1130531063107223622) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 1044925280483049504) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1008901980485697582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 7969741112153366380552) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 1098968476816900132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253979) (lf 9298113855443775946768) (lf 253979) (lf 253979)) (node (lf 1564847) (lf 1130522262853320712) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 118756651761676) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 9076897053841562697766) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 130855172161606) (lf 4764917767)) (node (lf 59926672416805) (lf 123156980039726) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 11141341222) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 8707691946493453205524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794827) (lf 16107044931) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 109956397858846) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577618119) (lf 140751985139800) (lf 16577618119) (lf 16577618119)) (node (lf 139104664576181) (lf 129749620228128) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30238650343447) (lf 109960827043856) (lf 30238650343447) (lf 30238650343447)) (node (lf 466969) (lf 9298167918430513791028) (lf 466969) (lf 466969)) (node (lf 14832804045) (lf 8707691939896383438856) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 8560181053094384680996) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 783709901133430808) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 698140415144149006) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1098956382188863502) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 15570108464) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 774708755769425936) (lf 17181769832) (lf 40133852274697)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 127553751547952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 1153055654958497812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 26939175854093) (lf 918841537910636588) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 783720898397323308) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 6789068426640514777096) (lf 5973385241) (lf 5973385241)) (node (lf 135805928259766) (lf 13288128544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619768329) (lf 1134986279256309776) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 9298113886230101524552) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348640) (lf 1153040260990173192) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195157) (lf 1153051257985663012) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 8855220865286147522584) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 16845537300) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1098956382188994574) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490127) (lf 1071986461069115440) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286739) (lf 3391829) (lf 140753998102576) (lf 286739)) (node (lf 100617059360903) (lf 8264952076524132401176) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 137998775877654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 8560117990604973473806) (lf 7584161865) (lf 7584161865))) (node (node (lf 110510650499207) (lf 13087473688) (lf 135255903092846) (lf 110510650499207)) (node (lf 61026049777679) (lf 123158724870216) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 138005084799024) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 131957436235950) (lf 972859988789952534) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 26939175837705) (lf 1135014320024813612) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210304249880) (lf 675614713043927048) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986815033) (lf 15838576672) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846103) (lf 8264916043329066860560) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 8855446073854818779212) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 1153051256106614792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 972868784883105830) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 17181376568) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 11543085086) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 2056224) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 9076770939857856561166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 11677319203) (lf 1153055660595642472) (lf 11476787339)) (node (lf 1071952929991475342) (lf 138553498501216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 1130522266879852612) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 127553416003606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 9298167914032467279916) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 738665108900970504) (lf 778267) (lf 778267)) (node (lf 1711436585663037532) (lf 7969741127546529169444) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094462601) (lf 8855256889685120040976) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 738675560167014408) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 90169349013516) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 8560181054193896308774) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 129755526299716) (lf 13221601413)) (node (lf 3154468875) (lf 11543363628) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296258756) (lf 1130534359360454692) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 140747420729364) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918813498284261508) (lf 13691805772) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 98961281417246) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 15838961772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 91262686642208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 7379382255796850196496) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 9298113871936450363438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 828737101985349640) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640521278) (lf 8560118002699601379364) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86441664369572614550798358) (lf 94568200896536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140750240579768) (lf 1130537656016338952) (lf 140750240579768) (lf 140750240579768)) (node (lf 15906709733) (lf 8560262104693537964044) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 1071957873766367280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 9002983994349209714758) (lf 13355786375)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153036) (lf 1062940781927301158) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 16913031292) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 116553870327838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917878626533526) (lf 7969624018563054534664) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 134705544077493) (lf 12348489760) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615582834823) (lf 131951059927056) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717040857240) (lf 8265060179407863906358) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338127) (lf 9002893888271801679880) (lf 6510338127) (lf 6510338127)) (node (lf 3457285) (lf 130852890460196) (lf 3457285) (lf 3457285))) (node (node (lf 3557138469) (lf 83568118448152) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 10403037198) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 9002749776382260445198) (lf 6912794663) (lf 6912794663)) (node (lf 3408201) (lf 1044953867785797680) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 8560172056890246201400) (lf 1204357)) (node (lf 1035927981531652258) (lf 7822320290746845429784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 882790749182656534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992019110461640) (lf 7969876223440722624526) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370117) (lf 810737553325326360) (lf 8781695132953935151192) (lf 110511187370117)) (node (lf 91277957943850287122169870) (lf 116561923440716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933395) (lf 891813891691561016) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 140747554947094) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035244966473436856328) (lf 1080971124630487086) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1499191) (lf 9297969755648862617644) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 738665108095631368) (lf 15101272265) (lf 15101272265)) (node (lf 7852466233) (lf 2097184) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759285257) (lf 6715398548333900709904) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 1080987063388209230) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 78074720927756) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 1107976775717486630) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 9076770962947600744504) (lf 1409392645)) (node (lf 7046832165) (lf 13422362654) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745161) (lf 17181138976) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930605) (lf 1153052356020912142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 12080021539) (lf 1153056760912593012) (lf 1155085)) (node (lf 3288719405) (lf 94563234840606) (lf 3288719405) (lf 3288719405)) (node (lf 102762974708232082422267924) (lf 1130538759554515012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541480) (lf 8560262110191096102934) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 1080976073842098252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8855256906177794457646) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 8560027915313891016712) (lf 1810635) (lf 1810635)) (node (lf 14020088509751603462204) (lf 1153012775078117412) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119309428007061) (lf 8265060158517142978576) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 137997836484616) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851)) (node (lf 3309873) (lf 17181229094) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 17181474884) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 140748495478820) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091565) (lf 91269397528596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 1135006070465789982) (lf 16308936883) (lf 16308936883)) (node (lf 14564352151) (lf 16375832692) (lf 14564352151) (lf 14564352151)) (node (lf 8389566549) (lf 1062940778772611104) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 8855121781696298680336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655861) (lf 9298059832039456702516) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 1062924286098276360) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 1153022670682914852) (lf 17249050865) (lf 17249050865))) (node (node (lf 53328528793625) (lf 109961363914776) (lf 53328528793625) (lf 53328528793625)) (node (lf 17181409464) (lf 698136016963354636) (lf 17181409464) (lf 17181409464)) (node (lf 16443613413) (lf 666610813397794830) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 134154915053656) (lf 11208417415)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 1130538757541249062) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 135249863294996) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 100066497314846) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 1080980466318344222) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568218308758) (lf 78074452492296) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1103514964915290292) (lf 1098979471933243424) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 810727101253795856) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 8265096208204882935862) (lf 516147) (lf 516147)) (node (lf 6375989279) (lf 118756383326216) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 6420241640352802766872) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1130534357884059662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1153012773601722382) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 1108004263508508720) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8560181064089500958776) (lf 1204359)) (node (lf 3288653861) (lf 954846689524039704) (lf 3288653861) (lf 3288653861)) (node (lf 15503777927) (lf 1071941933532561430) (lf 15503777927) (lf 15503777927)) (node (lf 131957033582792) (lf 8560181040999756775438) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 900799099506311300) (lf 1134996726496591896) (lf 8781713147352444665944) (lf 900799099506311300)) (node (lf 131403384971431) (lf 14227767374) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 1071957876786708536) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 9076545764274534137878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79724123619464) (lf 954870335466537012) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 8855337969871575646252) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493337) (lf 891787497707929608) (lf 123709622493337) (lf 123709622493337)) (node (lf 1693418338862694456) (lf 1071984262045827104) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48930482233353) (lf 9297942718657935556624) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227824150015983770) (lf 9298240000213807661152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 76969035431948) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 8707691956389057855526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 9003074058645175894072) (lf 4630814725)) (node (lf 3825606665) (lf 15033171998) (lf 3825606665) (lf 3825606665)) (node (lf 110514274869385) (lf 90170355744804) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 8707538824106122330132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 12215148598) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703087) (lf 819750793317302302) (lf 7583703087) (lf 7583703087)) (node (lf 134704738771141) (lf 16845946950) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679251) (lf 828752495148040224) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801122309) (lf 1008922877850550356) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968418967) (lf 8855337970971087274030) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 747672308155727880) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 1044925280483147812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 972878684850667668) (lf 1008885487811280912) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516143) (lf 1130512367248523272) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 101164465455116) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 1153049059096592422) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 118760544075846) (lf 4764803079)) (node (lf 26941055131685) (lf 112161863598126) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 828753601303609382) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 140747420860436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 1008906378532012062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577667271) (lf 2097307) (lf 16577667271) (lf 16577667271)) (node (lf 68727329169461) (lf 393248) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 95667175669776) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1008905279020580916) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 101164197019656) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 680003) (lf 10403020812) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9529720846) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 13288128560) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 10939924496) (lf 130857453863016) (lf 1122313)) (node (lf 1062952877763674252) (lf 12214452278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 108862053597232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 1153049057888632852) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 6641611587432091074604) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 5534689829625983565832) (lf 53332287332377) (lf 53332287332377)) (node (lf 974903) (lf 972885277557686304) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 954842291477135376) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 1008916274136858696) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332555800609) (lf 134149546344456) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 9003056033251550101540) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284114751620) (lf 783709903281045528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 85222083657748) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 1044913185855242254) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 1099005860212703280) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 129754720993336) (lf 1335435)) (node (lf 3825606695) (lf 9298113859841822457880) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 10402267168) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 11543085091) (lf 1153055659521900632) (lf 1006739467)) (node (lf 131403384938639) (lf 123159530176596) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1130512371275055172) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 107762206408726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 100066497511478) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 1008900880974069804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 1062924286098145288) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 140753863868448) (lf 2072827) (lf 2072827))) (node (node (lf 84628054252200188107210760) (lf 8264952072126085890064) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 698140414741495816) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 1098955282677235724) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 107763280150566) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 10920940896786848202760) (lf 98967589650476) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 128107668906181) (lf 16845668388) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 9932374036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112709673787525) (lf 13422362691) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695672337) (lf 1135002771930857502) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206549) (lf 140754334302278) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 1062939679260966944) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235091) (lf 684626310210977808) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 1080959575597367342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 1107975676205858852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269907) (lf 8855446040869469945872) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 127552744914956) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 12348489776) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 134153707094086) (lf 4765048839)) (node (lf 59926672416781) (lf 131953073193006) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 16845684774) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 9076626827968315326484) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794823) (lf 16107724912) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864357) (lf 1008916274136809502) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577618071) (lf 140754334449752) (lf 16577618071) (lf 16577618071)) (node (lf 134706483601589) (lf 130849266073632) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256524826167014998022) (lf 112159850332176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 7305793433487435923464) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 9002902910864219226148) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 810731499300306968) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 85221680873486) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 15838576688) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899086345) (lf 783715955024183312) (lf 130857722298476) (lf 4899086345)) (node (lf 26941189316623) (lf 138550679928886) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 138004279394352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 738672804677025814) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 18143082831881) (lf 107213927071788) (lf 18143082831881) (lf 18143082831881)) (node (lf 134702859460757) (lf 7822203208151649861676) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 81372987424776) (lf 6510288969) (lf 6510288969)) (node (lf 7986913385) (lf 972886377069330464) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188951) (lf 6420241635954756255760) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548443) (lf 8855446071655795523656) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315872) (lf 8707908112678497615880) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162391) (lf 9076897052742051069988) (lf 3162391) (lf 3162391))) (node (node (lf 3691372583) (lf 9297942723055982067736) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 1044920335634071572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 1107963581577953294) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 140753326932016) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p32631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c1c18344a3c300ec08891e08993124c26451fd8b9218528fdc6e9059e19928fcc8490eed47de007800b02e147d641c8782a3e7111404d430d80da1062184c30d06f60c228f8c1bd0ad20ee43a390bb038d47be2ab91378ae6162271ec073226d066e0c78e3d03223ba20c7c18f033639028f6cf1f1d8a0b8c72351eb83ba01140f946f1824a052a376c5570a2a1622332c6f10b361bb2330c6650b3219828f4c55b0e9a1632132c5550166462431b826510c61e8e42287a283f717640fd44b5896a151a8f3c61d0d0138ae05080c49c4b1aec3754e0986560c9c1cb4e07877e0cf2702ce251c0a381c3858e089c4b38ac388870d1c4938ae710870f1c5539660cc818d1cb1479627a89d4a047408c83c90690e1e4072811d02320de1c3480d50238e221c2c81151cba396363c0848df2a3c7028407551e1814203228efc6bb0ddd47767ef8fe10d1a3f728edc6590ea947661de914ea3a70f642ab8559080d164639f91d28b1f1644295858e90e71d4c34247cd90e60ddc3e887cca3af0c748eac86d0f7f21443df51d393ae47460e68a36a39f0cc427351cd877a1a028e5c10301f636c28e4c0a1018d125624a86c69fdf02840764fc19f823fba8e3c1e1049a009a8e2c6ff199d470e2f4867ea13b0ef41e2503b803216ca206c3d3081940be81d870d0e1640ba81dd03b0e2242728e0c3d300be103a423c839108d46fe1658396a37b1c0c3809028a377077c2fa85b2a37317d40328210a36f026c0308118933b46dc4d086cf133946de36886d5137946d600b801d01d946ce66891b18dfe33528d7c24b054520264288808a35b0f6422091ab808210128d4c6ff1e151b062d987210d82151a8d3c43f0c1d21762f486108ec721743b1881b0af5213e43087170ecb1d9442751a58a9e1c9a8d1c3d107d9468642b87da9d6746847598ecd042e3af2759c22f04463aca8d0ceb51db60874763519f9452073c4e4519d80c602525ffc105021636c25cfcc2917fe06240ba8bbf00c630525ced19d173e05d45ce519d831205f45f8519b873a1ca28ccc1df0bea16cc00d8212a32f092c05380eaa32b366407e8dd6a3271b9439e5191824a0532067c4550a9a1192065c0cb001a033a8c7c55d07e611e28c6c1bd076205740e3518b837a0ed407081c88db71b8436d85b2a3130e7c31b872ca30f152c2798578a30b27640e68a388e7f074c0e889c4879f158439f41558e3e1cf439f86bb0b9e16ca0a7c14f001e05521e6c1dd007e175c17d81f8813b0f3c1bc83cc81370274005809aa307012c200475b80121d6c3ac51818afa45fe3a4917da17220623c2c8510f093fbe7f38fc30e123fe27e0d17d1f821c1c7f7517d8e221c147e5517b8b960ffa8bcc1df065a084a8bbc34109d20b2c2498152a2eb17bc1095173814e0a5407551718b921842838c2d3072d40962ae847c9c5b0b2c19f4e279c4e406c80e87052049389e71390690e1241ea713c7110e0e41c2705d1711c5a389c3888e0aa2e345c471087071c0945c638487051c0d45be1ec81dd009a009a8b6c5d108de101a5f7c24b04e12fb65f78bed0a8d45ae2ec804d080545a640b87d88f2721643c951678bda458a8b2c127072d02b60e080aca26702a40764787a2661e1a8b1c3db083145862f985fb0549456e1ed915a8ed71e442be876b1049454e8a98786a2bf199c15450d58ed21e323fdd0d50ff5457630e867ea2b717ec20c51598bf2084a10ac1df0429455e0948170a2ab04940b8515390d220628a8c13f028a009a8a7c24b055145362ae84c4a29744d42be514983be17ec10a51478926132a8a2c3a507951fde43487f6a2871aec37451418ab211e23dcc76b0f7144fe3528fdca27b156c1d4913b8e3e1cfa89cc8590fa944de2fd82128ed31da43fd47a190be1e8289ad0c1103544ce434885aa263158423f512f874643d2406c7d510b22032896c1c101d944ae3028ff4a2531b441ce872aa24f18140f38f36a24b181403d8d4ca247187432e512190ce1a6288fc7b710a2218288ec5f122261bf288dc5f10cfd446612582a4a22f165c37e46198c321c2c3868ee88c333bac3878f108c2f185c2cb8618a22b3bbc78987111e31444e2d185a90cfd44462cb85990cfd443e2b690c8a21b02bc31490f4a21717c437e510990ba18bc3b1883f0d39441e33690ff220b1a6c433c86710d220f2881c07b1a25210e3b48842a20342e442d50ff8ada19b43a150fd87460f1287dc365216943e61b5831c855b0d1c1c582aca1ef07840f18396a1eb092c13b50f38e061c0477450f188b2151a877c71f075619643a050ed8c0a1a6a875c7010dfe3c42874c061012e439e00680ec8edb1db43dd831c8f6b217c3da50e587ba0f7c2a350e385da437a870c2cb21bf092c1d38396a1bb0e9c13b50db828e06ea86cc5c90c1d1a1e2ea84048d0b1a142d0868681e7036485e40f181e2005407947ab8ed61eaa86bc66f0dee1d12413c66d0ada1bdc3a147578eae209c2ca50d5908a21ba869c74921a30a3c867c86f0f4f21143d350cd8cde432e2b88748a19319b43a450c7824a009a862c493098d430e34c872d107e430642f885ca17f21a43c350bd8ade06f433683b90e92072485dc8710f1f208c3c750b990d2219a85bc523091542d61d083c4a1670e9c13950b18ace15f22c0c45708ed15fe2c0851f0afd) (ReplayFast.packedGroup 6 0x369c01883d324460d9c16c813b05fa3da42079139242104ee2f3805f1b4e00c41e9813b1c91488e02f833101c63dac140922f1ece1f7442c87d524223da47b691f98b921a8c42e47e19ec600b46958f590672001c2218f51094e369c018808d012211147b083d31d22017401785e7081e1f743f0885910721f543be878324223da48fc8e4905fa0d9c1878161023e052a8fcc0310eef048409cc4a5027100be7b18f2503be17bc01744a79eb20ce4003809108863d442228f6102223ccc75c8de300b6129c79285e704fe001474880e306ce0b643bb91551c911dde02d83d3006a04ee252840f0fba21643be813a81c7179c0eb830f066208147b5879b245248ba002c05b07a6070c20792030fbe0014424877701c5129e0ef85ef22f200be109832f09d5001e4ae80071d22069c4e74007800e3c942f3805f23f2369c4e783d3036206ac0458f611c920484017840f0fba21643be8139093a129c2528f691ea21724202c3d9080947e601d811101323ae46f181c32445001e30b83d303be17bc8bc82130c2a47f4748830f065e16d42e38f6900ba3dac7b286b50bca48043ee87e110b220e4414878302c2001c9188f6c86733d0c19c91f924e149ce230869f1ec949c60b98099007a39240c58eb8a3f311147b081991d71266626d8f6a86733d0c19c85b5133211142218f611ea246ae2de91ab1ec9039607291f90fbd46ae3848f6d1ed61a9490b49998c2a17bc25f43399e860ce47488999235649ba927c5c9242f17ac30851ab888a3d844efc1df0bde46ac1094999a4de077c2f782130c2a0cec2e48f6b0f5f1c0c7b443399e860ce493744bf9e4a493c7a1443987160a8a19ccf5900ba277c6d38f4307a6077c2f79269042608447a8830f0f5e11147b092171c9200f419c80931ec20efc2f78f511b4e0d6438787091ed23dac7b685c90d7612fc30886a51eca120423090fb13310ce67ac83d324d23d44187805d088a3d8490b8e49007a369c018809102320f4c187805d242e392461f8c3d052a0a7c7b385e30872103c19c87dd0fc2216441c87d50f060fbc9088161093a3da408f82ff02a11ebe9348f51006217bc0ef821104fa0f4c30b86150d16171c7b2846107da1f6440b87af1e66097c16149df9e86277c937cf25249f087c79949df9e86077c2f7821324de11147b089df1d2246ae19d924e93bf3d6493784451ec217bc0ef821104fa084c1df830f24d23d447a183d300ba485c72489df107701741e9870f1ed23db42e486110d161a943518f651ece178c30d840f0fc6205c41d8679090a46aa4efceb91e8602440888de303860d6438783c513be0bfc7b4526f8bde077c1088213077e00ec7a18099012e185408885c91d72378c7b4926f1d220cec3818f6aa4df070c87d8359158549b61dd833d06f60f12935c5e3246549a62f792678886496a90bc035094a04841f781610fa6215c3bf402da42e00b2921c3d9008e490a932c2f705de0e5a931c61b0c71498617e814ea4bf184430b92598b96112221cc4391ed549562d285a7004d0c961928396a44b48943f1524781fe3ae2921c4730805477e238846b0a8d137626e8546886b12a47b4402d9ec600b43ed85b503be17bc10986110c2a0c3c8ef8f6b24a23d0c8bc8e91086a3d442de9219a4863d9221ac43f086a3d840018f58a3bf17bc92c44398e123d0a19cc33506720e5a016c02d1ec5000e0c285e5000500b6016924700ab17bc3ed405383be084a016c7db24aa10e4016925d1ea23d842f68f6503be084c927830f1e8645e40298e90805b49747a8802d1ec2497c7928055044a3d0c8ef87d510b21dc490c8082a4bf17b492cc1df24b2084a92ec5ed086a496e2e5861480a7061402983d1005a020c3b8876f10b2215c3ea877f24220fb41f781611ed2118424e84a5023e369c724804305fa054a92cc32f24af49447a14439887249567ac92511e8649543edcf2500af0884799400380ae0f4c20787db0fc2215c41c876f0f06000a92ac05707a6077c2f7917904263a44187832f1ed648043ed87e110ae20e43b7878324aa3d840c280038106000c0b0525580ae48e49028082a4a700740665251846e3cca923c5c7248d493e3848f6aa49b0cbc109524b8d3e4572924c0af023948d61ec9234a41f0f4c9075247a4861842909d2130cb5491635d87310dd1490e3528f6ca4830a0479951df87a200b41f79211094a477c7b482fd1c9148fe1298396a3bf00b41f79211093a3da42e491de897f12fc39986e8887317b41ed8439083148d60259234a46316543519230a47b17bc8bc523b87a6103a91cc029005a00ac7248f51097248de1ec85cb246b10fc20252339ece1a8c7b652318c363d9a917c3d3240148b6005801b0baa12dc202522b8972053289cd1390fb948a63e787e4a44f12ec17e8150a44b205c3cc522382e606ac72481212405488629b8476a43f17c488585a90d0148762d48688a43713542678546a41f483c3cd5219832e3ae290bceb902163cca90ac65d242716a4374521187a2170425183eea41f1f3c3f2840ea3573fbc6f144ed87b610dc8d544eb89d614d4276520d80e6456a905c49309d1482625283eea3eb0f4402e841f240247d40b052078baa12dc8d6468787b21a1a902c17d1d71480e1e9840f02be47d68fa87e0a403179420751ff83520d1603180988687)) (q (ReplayFast.packedGroup 6 0x1bdc50546798e223d8231cc5692301176e38389988677077c19d91588b6b3d0c2c9c00104723cca270c1df065e17e410744dd8e0a3d82016c1df005912fe42f8806897b0f442dc9208881b10347b044b5897a12d221ac3d107dd000e0018f328833173c922440f89c6103a208c40f0001103620680008107077c041440f8e0a3daa206c7111e85020e1968e3c8007000c695402d8bf24932002c5dd2475000e11d80019ec6000c2f683db0002106c002802d1a55015e0d58082800b015c002440b89c21372002cf63000617b41ed80010836001479242f78cf2165441a885910510bbe2ae84c680ab0f6c016c0670831001603984188007000c0288f5907a63d8c0168d2b00c601940308e911e4a378c0eb85e700aa17a42f58f671ed60a1c242831700090156799802d1a563d8c0008f59083618542e38f650c2e000c0308de300ca3c94028923304fe179c1e9848500aa20dc42487df08210156242861b0d1e19e2016cf6300aa0bbc7ac4005840a489420840039eb2000420d8f63000a000c7b08425083a00b46958f511e4a010493381d700be179c04c85e90bd605cc0d381ab1ece3dac7488e4902420c5c0b0878310721e5c920820480070f4c000841b1ec63ccc17b81b10c2e05e404c868b1c92010401d8f511b4e000c2ed85ef0bd217ac7928f671ed6075c140805f0dee08143ca8859106248641f8c25f0b7a118493140038002106c7b186170d1618542da85c71eca097c23080030fb2205c41986390c3648ca17bcf331ec634ac17b85ef04423c9217bcd2b05df3d8c000841b0842496c7a84005800a3d620bcc1ad010700f404c402f8b9600ba001c5cb1ea216d4001803507e1001625f802d000a3d82016c0011ec6109420e8d2b24d23d42002cf431ec6020c74880051ec617bc7a180010836495c69592690c2a47f47a885c71ed23d941778099007a00ec72483091b4e000c170846102f228140168a0085df3da47488de31e8606b475c8e490612070c00182e10a1a2b22002cf631e860014041c4db1ed6020c2e487ae81073d8c2f7800108361852017c4b92469001e43487c506ed00167b185ef1e86000420d80051ed647f43d740059e663d8c2f781df1e86000420d800524d21854108821323fa3d442e38295066a3da47b28007007a00ec72483091b4e09d400182e108c2097c5838b09005b157424040079ec6171c7b28f690b3a3ccc7a18001083630f404b80990222039c0d68da704ea009c724830904be04bc00182e1092e2c22002cf43046e34aa000c0070002019c69580730fb500060038f631eb200040328f2500c2378c799827f0bce018c74880511d72040c0168f6103020012016cf331bc63a4413f85e703ae11149078205061e0c5c7b5802b8bd618542cd86fc80033d8c00380011e4a3ccc1108d2a8007172c2e484351ea10006695802d00a20064037806b005e01bc748840b1ec201ac6f1802d0bde3d640288019248e061461f8c3d010600ac0008e4900060d9c10782ef05ee0ef413e8397052e3d9c24280e502bd000e187832f00063daa205c06f1d224814016923900d6378c0378e910bde3d640288019248e020e1e98c3f187a020c3b987cf0fca48040af8f6b1ece0cbc1b3820f07420ef414b839705de00ac724402f9bc63a442f78d2b1eb2102c92f92471d2234ac6f1840b1ec205cc2f78eb9023600bc187820f04fa49ac002402f9d22378c75c81c300063dac1978970805700ac017440b82e648e40d78eb91c9203fc017c121005e020a016c02d00ca12fa0afc5e3090a1032017c76f10ae1dfc3b987cf0fca1dc442c875907a6103c0af840b0b260374004402d9e86494469540079ec600b46958775000e03dc0168d2b0efa3d8c0168d2b000e1ddc07b8173034e06c43cc8097088600ba3ccc02d1a563d8c0038777034e06c40b980f7008200be0178f508eef03dc3bb877d8efa024a3bbcf590f321114221877703463d0c7b08f511c92277c79285e700be129401a83d3081e1f7442c87d50fc20fba3bbcf430f3211149378eb91e863a447ac8f610bde077c108827d01ee20ec3bb47e18b6a46aa3ccc0f71d72025c01d87778eee369a3bec03b1b4e3ae43bbc1091e65001e0168d2b1ec6001c3bac3db0bda10f420c44a783be38f219cc1df22e904ee01e809281c70e8c13840b58386378a003cf59005a34ac7b18339000e05cc09d8e91247a3c9405a844508863d847a880e3012600f42538e4881c7179c02f817307a6023475c818d1c92049420787dd10b21f540718da7006248447b482fd0de1038e02f81111e66378c13f80e302e102d609d8e9102e602d2253c18d1d7102d691e8f250c2e3ccc04c803b1b4e01047a880290bce017c1e9840f0fba1f8c42c88170eea1e6405a830f23ed02d62f3805f03ae081414082af1ece49cc05a413b827611147b081811d7104ee0b98099007a04e672481751d71001e7b1802d1a560ce47ac8007088a110c7b08f51027600bc0d38093007a00ec7248da7094a253426484930b921314295855d09ca25242f5846124321842017cf61005a34ac7ac83d31d22017401785e7081e1f7442c877d0272024c014803d0eee392209cc3d300ba103c3ee88590efa06ac7248121006a04e209dcf63005a34ac7ac8339000e110c7a884451ec2024425387e11e6648f479285e700be) (ReplayFast.packedGroup 6 0x7da7b2c069218d049e09382d6905701ac4154f63814204727b0c06d02711fce25487f29eb301140fb45dd8bb2177271ec0491c793d4602181529e8701bc8bc4f338092175c18081f89e4b011c2004eb98bb201342034e91877643ea724c5a90b321bba2eec04d0809134626884cd0a8d12e625c85dc8fbf012c3ef4e3d8b9a378e17c81f8897b01c48b3445788ae12f26d3c2cb068134ae2e5843f0c2930fe2fd8210987b06a48ce4b09888a00fc8ff4a058bae07e24efc4c3133314ac27449498b2e458a434c59703ed217e1d390f490b3051c862485782ca04ba428c063034e026241dc03f00ca20ea424c5cd03ed14d629a8588908b018c04947e58bd21f9241dc5ef0b9a014c10881f90ee607da41cc5d903f120de1d183c5106b0e1413b48318bb207da417c063034e024a416c03f03e51dd6033843d012d1206033877488f711ec297848090570a7c2fa821490530d8c1e2415f87760f1a072c57b0ec2206a02dc05b02be0a0c072482385960c0a410c5f90421205e1698494902b094c2d947358e6a1992260c4c1080d204e2d0865a9023444442e480f8bd2492a403c5c70c2120162e8840690070ef41e448018ab211da3fec03b02311fd60a0812e8fe7170421a47ef80820ffe2e583fe8fd7019404c47e98bd618523f2c6a30c1d1f463e88f471e46088c79847e38ab211e43f0c5370b111f7e2608686855b0efc15647dd8ba20ffa3edc7d50c2d1f6635186168fab1d4c04e47d18fa23cdc10f8f288fa3089c11c8f2084cb0e7c13246198c3244521f8c68f07e11f3e37f91bc832b074c8e8418f832a063a3e5c71f232507b62e591a6839306f40e441d583aa07b21f5c3d107d5072e0de81ca838f06f40e341c5837a0712102c1d704090fb621483ec8f231f443c8477b8fa21dea3b3c8230ecd1f2641188208f8f208c3fe47c590461fd239cc7cf0e711d7e40b875e8e77205c39d4039908a00e23ddc8450fe51ede42287ea8f3f21143cf4779908a1de23d8c8510fd11ebe42887b68f3b21443ce476190be1d8239ec85f0e791e6e42f87ee8eff21a43bf479990d21eea3aec8390eb90b2641c82c88b2b20bc2ca4797905a16523cac82b0b2914a640a85288eff203c2944767902614a23b0c8110a51124640284908ebf200c248475d900212421bbc7cb06ed1d063e483768e7b1f1c1bb42c98f620b2201cc767007100263ae80088e771d7c00447398ec20022399c7310b9e48520afc05b02bd1b1e28491ee8cf306c48f9430d87b60c320fdc1dd03f512563908494879f1c7c1e746278ade462a2eec3d92305176e1de90fc8b6f0f648b645b587b245ea2c9c06b22e504be0df812e89bb1c84363421183be0842107c1df041d116e1ee845a83f307740fc41f583ba07d20fbc1dd03ed08360ef820c88030f64200440787b2101a25ec7230c4d104638f873c881f1c7c39d440d8e3e1ce216bc1e305ad07ce0ee81f288071c7c3a043ff87b2100a1f7c3d907fd0cee037833a853701bc91e411f80e6452202fc3d922d501762b090ee800b0e2c1c2833e80071bdc4ad4001823e00047ac800500be3c940ef805b1bc6000c02e8063187a30fc2c98f43065a083414d829522ae0e5c1d0836684f7439c04942138926139208fc05d0006069c2ed8f428003017400084d91ec1000602e840f0001017600185b500ca3a44109805d1eb217ec8b18001023e3d0c0018e91042601747ac843b0cf1084e08f821284eb09d41be827a823f047c00183ef1ec216d40328e9100ba10347ac411f80060fbc08f8f60881b17ec21d916287df000c2da877d0821084e109840c87db00d425e42138006047e0028001023e137479241398be6458a08fc43b00ce456a002c00300023d6409c80050846107c7b08f51240e1772002c00300021e547a180051ec21c143bf40059e6600043cc8f6b000a1e5a05ac61d0cb5001609c87951e86047c724800300021bfc7b492071ea200d47b685b700c602d40b98f5907a630fc61e81df000a0cb43ee8367041a084c42c83c107860bc42d185a50b2e16843ea839707de0fb4128849d08ba1ba422d873324351e6626d81388f2b04e42edc0010e22176c7b04139816a3a4409c8f3300021e543cbc2231e491e5600180b502e600043ca8f430efa3dac37f87051ed23d8425d92608f2b08e400047838ba2490a3b9c3bf21c10a7603281df237217d414b829d0ee5001600080051eb116de00180010b6e16e47b492071ea102d60018001016a3d8438887051e861dfe7b585b50efb019401640b5816a16d23acc7cf0f35047e00181ad007a000409292270bb902d600180b5035a00f47ac800100ca1d6474885931e8600b40bc8f6b08821bfc7a88f6909760bf41b38151061e047c8fa475980021d642ed8f428eef116423e477384261dc619183968edf17c490e910a816b02d42dac5b51e4917767b486ff133116d600084dd84463cca090c041088247fa05ac5b50002000c032802d1ed6137400185b500ca3d6400081b1016a106c20f809900823d4205ac0030b6a06c4032802d1ed6077c72480011eb2177461f8c3d0dfe3da49038f510eb23a44090920323ea0c3c106836707420bc41de83971d720a5405a47598002000c032802d1ed61bfc7b481b103be3d6461f8c3d065a083410983670bea0e8417883bd1ece0e5c14a8de3090a))) (q (q (ReplayFast.packedGroup 6 0x29cc9218a13248a283a921c349077205745218a8b14aa1bdc1cf92b924854ba6532814f0cca273c5458a850da24b9e09a8e7ca5cb28bc96e92e38ea64b1a38bc71723e61d1a970d0bb0395457e068915e8f531ea414752df8ba607d296ec9cf039e2a1a3a0c7bf0e811ea63c787a8a23f447c17351938aae464a96dc2bd03ce098c1ba82e6a5871a2c15e860506b24b0a96cc74f01394b5e2a584f50af14b567a392d383ea175c2e98402a5a30d9404e52cf8ad24672966c4f509594b2e85c910ea59315548c4446788aa119a963c5730b192156336856d245d1ee63dc8854a58b202425652c38c2e3f0a960c2071c0d4afe32592bd8c7e16ca95dc08b02390c461888a2e90530eec41452b98f7a1efc3cc90c110da212c39687450e3618a433385ff0d514ade2b491a6a56b1bdc38b52478756491a959c5590b114ab605e92aca56342e4864c56f07724322957c66f0e914ab605b8026a55714dc23e52a98ba21012953c571234d46062a9871723021caa952c53d08f94a8e060811ca5431154231529f90ce1a5294ec1fd063549a61ce9268a5371efc3c552998a22163a923c55b248d4a5e2fa820ea52b01ac15452938ae24a4637b874723e61c52943c557250d4a3e3638a84a51b125c097528b84363e22944c20701d20a8a923c74d248d4a1e28b9136a50b144489b528390b644a2940c56f01c2072a93fc27124eb174c0fc526985d21ebc430872a8f871814160869c86230e8c3e183110bb60f141dd8a7314aa1a2c30b92688f871f0c1b18a730f860d941b1834924ea0c4293ec3a323a149d634586170ae20ee453282c70c0a1bdc939874714aa21b412583bd0f7e0c6c0fe9275054949ee24984e6a4eb444c885907a862315c41dc87c307460c4486383cb013a0ef41a4836524ea29ca930d1d506350c4693d83110f8649841b1836514e649e4545527b8e9e2a22930ca8b24c20e8c1e283bb14e649e62b891a710d64304543926b8a9e44a4532526187460f141dd8a7315160e8c1e283830ae20ee48d386f710d621b486087bf0eca49849358a870a9e2a140a383070d921cac1b5835324ef07fc18d52618d9e2a1c27a83530e2d0c462b883b90f860e8c18890c724c22a2453987d507960d241b283bd24eb299452a9273858e1bdc0ff831b0f7e21b48d3526187461f0c18890c7013a29cc1a4836523a2299452a82c724c149c62b985110b150c462b883b90f861d4c1888363151249c43a487470cda1bdc5b052718ea21d4c3e1831106c60d94544834910da1d945458a7314ca1bdc368925e96fb181443687650f7e21ac1dc81bd0dee0b1c39e9261063a0c6c38d871504862ce40ab81fd09e21b5415282a316fa15cc2498f6109cd49be04280f486231d4c54485db0ae20ee4188924d0e910c46935866f062149ae2ed8a5486231d441888a8aa4d3181415b83531f85495e22a848a90e71f8423e4311862221bc3d3886b21820ee41d18873078a0e0c1c283bb04ee29cc314926902320db406881ff052521ce43787a710d643041dc83a324ae257406b82b9051e090c1e28277070618a4934431190d643042ed83a3078a0e0c1dd926b15020304438878f10de1e9c2b883b912ba29cc06b82b903960a4418888731f8d49a639687290aa61b243689268a4af0db492b895ca4d7155431691290e4e1b243679269950a2994931c147060d49862b883b90cde0adc0ff874910da21bc3df87a70632070c148525f8c0a1c5292dc06b004d495e15c80d7051d4946337922ea49b19bc3368b32a273166c89c524b80c203d23e0c7a70f811f0e3e189cea48f193c89d52458d9e43e2914c8650f9215e287cc6f723ea469a3e1c1cf074648a487c87c3150d48ee1aa86f7234e1b3c27e91f48f871d4c1e591d107761f542b883b914aa29cc0ae92430f861e3c91d524383fe0d2437b8320a2f7046408e827100c245ea920c651246b030413b50f9a1f203045448a870ab20ee42b89235023203443a4886b10e243043c781cb02ba29cc2b986c7222a16345428a650ea22a2c91ec553225143e65408a87151248d42b883b90e9221ac436887121821efc3c7923d013a0f143a883bb151629cc2aa862d02ba0d5437b90f90e5948f61dc8349247a1d4454585550c5a44a43968a6506d64454539815d0dee0c7291ec57107720f2c8e883bb14aa29cc0ae923b839648e60708a82a46b19b4541523385fa19925bbc0e116ed48c60389154a45f44843a45229839a2572913d0d5091548961d291d0a4470ee43a3921da176072290cc7fb090d48562b6921188aa1892907c6770e9148264359205a18244a2900d201153518963a487fb091502ae055862508b5480e2a986cf0e5542b637b90aca40319dc52f51f58e2e47ce3b2886c8f8b1f1443851ef8ece21c28e8c3bd079546f61de82a8a3731ecc85c91a6a35715b48d3c3b3233b1bdc3a351938ae614242c5518b8bde083a8c1c7ab0ffd46063b28860a2f700fc04c51798c6e2aa28bac5f700a945ce3e28864a2db175c0fa516b90c21d9438e4eaf9c423c440e18eaea2b7116c2a3515984e2093c32d514980961f7289cc5a90cb544561dd90b586be42d225dc4bb0cc943f602481f2a1df055c3798340a1cf17340fa50e183ea07cc2cb800b0421431e1dd836307913db63bc878c9ed7252c4a180e1127d3da62e68f67807e) (ReplayFast.packedGroup 6 0x330c02d83db004e00fc5ebc22f0001016e9968cc319964c8c5fd81df22de32845eb8c79266a0e440df837f038232d420f805b17ce03b46128311011a322c01380530b3a229411c827119220d7c0fc533584aa4cd45edc03f17b54cd65eb825b00014cce0488614a65b2fec2f78bd30b8e0dfc1c383cb264f1a94308516f837e07041ec8041004d333e0ee803f004d2fee62e932318f206fc29985410382088c10b821f1986000464881dd22de00fc71e83cd004e32845fd8ccf264b132c25488d0a64731e41c8838703824cb45dc8cb5264a4ccc6659323054a317407a8281022e2f9c2428990a6474c9c66185ef26660e441c3821126460aa2999cbd3264e4cc64078cc2a65b4c9c6618bd3265a1a9466b532da65a17ec4038bd2a65f1fa4274532d97724cae63c822118b94ca62f78610976b42c4958881897632ed420f8bb0a64f31e411d8bb8a64b041c5eb5323823a44b202dc09f01fa121402d53218d4217c48ae531f8c3a46ea98cc21d186d495619786fca2d307bc1384c8b837e070492a4c59850e314a5fccbf90c2130ee2d086629847171c30a4bf98d4a32225e9cc79198e0dfc1c8827717a645a45dc8bd704be010401e931918762fe4611810912aa022c4e38217045608bc0ba8c59191632a414d8c0ea63314cc2a2804108fe4c628b4d16917ad4c5611d8cc2a2d308b412f837f072209dc0df81c1000245bc299854508fe4c52419c83322d2468a98ad315148930ee61d804d00822e9a61dcbb1007e30ea98ec32d23ed4b862b592e0a63717bc108531984be11845224bed97da0a0c13f8c6a97db151429d85330a822f841408bec97a72f4c63c4bdb837e070498d4bd397b60dfc1c88277037e070498c825d04be2f4c98dc1f703ba1674013531986fe0e4413b9318a62b4c545eb5319837e070445088a5004d4c4e622844318cf319c10b822d1751319e6198221174d3116622822f044630ca622cc43042e318a5edc1bf03822f6c633802703ba311412d837f072209dc4504c6786fe0e4413b931318ce4c6410b8c44a63316740fb5313837e07040ef80270b3a4c4c5ed931703ee311298bc25b11494c4e98985330a8a0f6423f825d11fa2f5c1ec931588c23282989c59d2626097c452531383ee2f4a3e5c55f07521f2a988c2fb03e918f631e86490b654c3e39186230a8d4c3632685610926142c1f992f50986160436d530b89d613bc249851ca613124c28584c4a60f0944154530587b20f7423b53038a9a119a980c6470c7616ca97fc6dd0dc616ca97ec569256e45f42bd52fb857601ec08752f7848a036c97b52f98b46165c37752f785620edc33b90d2904b074406c81c922a615fa3bdc77b10494bd630592f18826111a970c1c9259f454c2bd52b9a08a35c42109058a4f3187c22d42ab87724b82153c2ab070a0a9a8c4c54d2452462208ac0af022949ae3268476a49b0014152523982d206e23d1c6d1073e18bc394886110c61ebc3d192da969f15649424b358ab244da509cfc922da3cc2188c311145e284c5a78b3515121d4c94c4b818ab64ae259ad239166a0dec1bc83a1151649e45398363150e15ac935885b21720ee49264b35a472290c4148b81013a0f2c1a48365075a0ef49678b63166a2d342b89272a59f4b3c5324b8190522e041a98a72970320a45c083bd078229cc41486f714aa0abc0ff8fcb1f0646e62fc820e970320a41e290fb069229941cd92cf17022d8c3688571058e079c8dc82e6a59f29cc978839b07620b1c96781e705cd4b3e96787b2a5e7153c89452f18da22a2a91cca4315120e9441481bd0e9e02748e883cb06ca0eb45328a5514e60e6c2b89238a58b20ac08d4265848a0ac41325293893604ba926c7470de64a4a91cc2450f99460e01e8096a1470e943a890c696fb0e9489d4b75874a1d441e54b4f942628bc1888b4f14852d86035820c969f460c5a791d1249a474434586850d16185c30290a2969f460c5ba8b610ea221bc4218b4f0c5e2d9630282bd0d392d3e5a78b39056648e25a7c82916ca0ef496e909d169e0d241cd8b7c96c34b141b185712192469c5b052c5a306427492690caa5874b14430529382d60d02865c3b9219548e62b883b9048a19bc3a4886f0f4e0a3c0708b7aa307460c1d092c314c9460e1e1868b24712dd63458b751486460c1e192398c2e181415e8ffaa3070e943458b778eaa02725baca43230618a4317863116ee0d241b18a7307622dd42b58a81151618142b084030d924a425bac3b116ea2e042b0860508061b249494b77a13a48e459a83b5056609142b8866f0e9221bc3d38b77051d48e62b5909d14aa0ed415982450cde1d2443787a724720a3a3dcc7b90e39460e8c1836314e60ec45438605057a1a7441e92cfa1724b3a8c1d09d14aa0ed48c18a86a5df0d8c84e52ed8d161d52866c3b521994bae1cd81e706b20baa974c39f15154b962e981f6a30715ac868448b851e460c24552dd877a43ea95cc75122754a3e2aa872ca24f0af489347cd8dee0b1c3e68746a487081c1b350d185664942093c6c3024d284e5098a2f06220ee496e8a4324862a2c1d2875123a22a0c9268a55221e091415980e121a1490e96e839f248621ac8609203251d491685c9243a1922a0a509ca89145e15c418892dd0ea6163c3ea84f106924b942a4855b0aae4ba41d0835f23a2)) (q (ReplayFast.packedGroup 6 0x18dc81d533d804203b299dc38b06fa0e4440a533987160df41825337859e137299ac305060e01240fb53318c5e2c6a997c55515214cb61668026a6570e9c86f90f7059e16ca993c55d07e63db426147a98c4e0ed43d44ca180ca328298cc2a525ee0aa28e2c5330a8a471423e5311808e114240ad0f7102a0e5a97bc06b00a54b360ff82b51d8d4af68ca8ed6a55f0b3c1cb529587b20f6c223529181ae072213cc279061544b61d3912ca51f37549478b3d01b22aea947c0d701b62ba292dc047080d48b66898ec72447019410650e384960e9c5e590e304e1484e1ba828aa36f0fcc23b517b81b215bc0e4514583de09d2896c27321a30bb41cb503b8166119a817c157036d3db629e84769bef18b49474279871609e26f6c3a703e2092c1394deb8cf619f42d94de1876e4342678c3b3252120962b3882499db152c9664cc3876e4aba62cc1cd18b130ce6198cc297e301ac5f84c538ada4bda3d1c3590f452ec66298bb099d715c4911475f87ae1d7a3aec3d70eb912461eb84908593076c1644cb98ae232e23f9c5d7262100d601a87f299d317340fc4cdba05e1bfc3838705205913062ea84c0906301344184b81874a2e020fdc04d03f5333e2a6857c9977017c3c1827099730ee43a34cb58752051c3728306995315642c34ca58ad215ea650c061054d327640c857a992f07247b6810c991f15ac2be86391032199c85f91d901a20722641c74f228931e62bd8c77a2fa1d1a63ac4550aa214a2638c2a50552028492d446f8cb20f3a190c46908de151a18fc32106de0c7a260c04b098131ae6358c71047608a46f54c719bee08846f64c6b99d633b41118cf098cf33ac10b8ce898c737846f5821b19d92f960df81c117c9316e2e7921298b3073c4b24c53884e10b464e4c4f965e19b45954c43a45a458a620c06901e92f760308bdc986f030432d4c33996a107c6504c198ca2031a60bc281115130460e0829f00d603aa5fcc01b20752fb64ac813512792f960ee8045004d2f8e005912c97c3452c3964bcfa26a1cb25e5ccc705f32f2c65282f917712f2e40782f917722f845e58c83046e325a5e5c2f917962f6c5dc8be100b62f3c0398be500d62f8c2428bec97cb31dc11b8c8e97c72f9411b8be297db2f2c5ed805b05f22ee45f08bcf00d603f408b896097c32f8417c8bb9101e30449954be197f20be45e58bdb1772016c037807100d2203c6358be117da31dc1108c5a97c32f8c1108be097db016c034838700de0e4415180fd090a305c5f68c58982f044c4c84bf997962f6c02d82f907220e1c5fc85ed0bde17a403a82a519712f3e60b8bcf18a5305e110822518e92fe65e58bdb00b6002c42485c703f2006c17c8bb9070e0e345fc8341182e18443528c70982f0e441c3806b041e203c1544bf983ba171c1c6854105f6137495e861097b701145ed4bcb85f230342f78bf9182a2f2a5fcc2f9181a2fe42f78c4f182b171c9934bf98bde171c1168bf898230e441c384e1252a00b2606cc6718a630dc10d8bac97bf012c5ef4ba7981a2e9c5df4c0f839e2a62606cc0d18c6086c6214c0d845208d46194ba7975208745d34c0b997610846544c0982d606da5f5c1a301252f6e2e9826f03ed0be61c382f90fdf0dfc1e242f98a76150417c81b1034e1fbc5ed802d09d12f6e17c81a7036214ec2a08bdb17d6171c21e932e97d71fbc5ed83db199e2faa5facbf518812fc68968bdd8222016a5edc2f9034e14ec2a081b109cd1fbe17c81b1034e019c29d854109cd0be61c883870a66150417c8bdb00c2019403380630546302c6068bdd1822088c10b827f182a30244078f691c7a0f3460b87ef17e230642658485181e304e2548b3a97b70be40df805b007602646458bdb19b6304c0b8833118f1336e5f58f43181230341178c1497b709bc5ed4c798a76150421e844509c90be617c8c61801600ec02d4be7837e07045f34bf599b6087463042f985f20dfc1c38bf500ca019c5f5932d088a185c62ec6a507952fd617c80990126016c0888bf517d610f4222932c97eb322c1c8838704220aa40008c79045e4cc25f5cc4518fa4c6462942f98ba607e417c81f6973f31e462e822319851fbe22187ef0ca2185a17cc26f00b601841c3839100ca0a8c07e82f918f22e7c407917b17da021c4ab4b9f98f2016c03083870722019415180fd17d646dc0438f6b18ae2e7c0ba822317e946de8db805aa2f70e441bf917b01354cb62a0853b02ae139a991c1a7263a20ba98ac39106fe070406380cb008a09ca915c043018947162a285330382032c062804708ed333e0df81c1199d334e2b881c89997002c07a4c8980d603d2638cc89044231c2635cc83044231aa65cc11d01e130fe0398c3e97d72fac1118be0994b4c5463c4c91983e08ec6144c57983e30a41118c1c97bf06fc9154bd597aa314c11d8c6297ab08841148c7c97a315c495390bb23192f3e11b8c568d0703a43414b9997622efa07ec0fd00b62e645ea810501f62eb40308be29733042c0848103173201845e740fd80b6307c5e880fd020e2f7c0308ba297f71a444944bd397f62f4c20f842919712fee64e8ca9084632925e9cbd319752f9e2ce859f004d2f4e20e8cda80b72f4c02d933126462fec63c8be70472324401683cd238a334a5f3cbd718f1016e996932317f6077c63c81bf0382) (q (ReplayFast.packedGroup 6 0x1a5a18cd29b0631487686583b90ae248729cbc303252e07da9cac9f115622f44589523f8e4648fa9c9c4930a1615741f984c2a71f168432e53839bf20a9a9c0d37500de0a8a9bdc3b122f50c561d9857119720c540e352af8e424aba9bcc6f714f54dde15d82c116494dd615482a326e317d40294757a71200ec00a80c48d971b2c3ab53638d76445c374534f8926132c263850b0f054cd624d8546833b1e2c3c2819c9eb34a5c7ac8302a1df15c41dc90bf217243ba94bc3030bae0c1a945c3b701b619dc2b6845509151ea612287a8a45b1554316872ea3c70c142e99334a3330e7c901512b90e21d2a892c3b922f5440e01e814ca1bf29740f893628f3301a40b84285875e42e43cc8285000d435e03080929e6f478c0058e2a9e430edc147c66f051d3a062ae84769cff17dc37e47a98ce21ea26fcc5f90df9349e1198f889a4b34e469282331a7d301e29584c4895b149425f84ac974b1bdc18f49fba71200ec9b8467b8cf63cdc9458d4c8cf7349c11482351e4114a6417938900ca0d1a1e3c56d0c490c3e030806505450bce0b392c085db0e2c179827283e319ec18783c7077a092c24f86430caa18a493e874f06be1c7c5e590df05da0b3c0f8885d23323aca0f8c67b061e0f1c1de824b093e18a45e5871f21c649f43a7835f06ca03dc15291d9263207c403585f927122e9403d8a21141a1bdc1608ee2893f1c7c1d3912d04e614cc17d840288bf0ebc86b43c7861e0d7c1b28df908be4a5c1e3445f9bf2465c1878e81183e127c1af83650cf61c7c1d389fb2206301c39882ed007a14a422f43c7a32e07f41079223245a17bc03d83c71cfd440e1878df9232e127c1af836513f6301c0f7803b04e927ee689910300f627ea603c30f06be0d9407b8c0701253a0624f93749cff465c4fd9125169135566aa8f9104363d02176c3a705da3a02693cd27043a34da6fcc49f190619ea24fc30f0cf60e141e0849f0c9e465c7724df1880e3ae40238270893f0e9c24f840e861f176c1874dcf8b4a16ac33f41f1849617bc0f8931888bf0e9c0f7937683e30e9c42e880f03e209ca1e3ca210cde44aa187c67b078e2aec96c8af30cde117c55d82b5061e07fc9c1820f252e488c2f78d511f8e08f47fa43c79cfe0f1c22fd11526f50f1e0de867b074e03dc3a7864f0f964d641e3840f070a0eb41dd827304ee2cb40f783011d72035c94882b52392373c3c88df908be37c2966c5eb26f21bf28cbc2b505822d2233dc67b077a465a947c237047608847ca51978cf60eec8cb8365269e0ad49668b61251d4b3633d83bb232e0d949a792cd22054d3e9c78b2ca59b465c1b2867b07760f041c280f7270201849a792cd271f2aec5e889faa69f2cb456b82b501ae38028cbc67b077629ec73fc3531dcd343e1dc8571269e432a33dd19706be0d949c78e7f049603dc33d85f5041617bc8ec938101a2343c03d8ba31749343e9c989ea8cf70e9c73f919707960d7c9c781df0496014c98c801b00ca1d5433d86a3192332445d14ba59a262e9468e90df045e0bb46875381874e4e249c053938772334c3c78871254e29ea965c3b325954e3e1d3938f07954e4620f8d68a71f39fc12582a322320e9c07b87550d421a8c42f82731fde077400d8c570cf54db61dc936ca71735146aa82231b094e068b48092a32f176c73f519585960cf273fd3811cfe07f41b2835f244608345b0806f272a0ad49168dd501ae01ec4f54e8184d20e5a73fd38106be0d948cb8c07980e46549c88b2d13f62aec0ae8e831d02085c73f519580c6440c9c789fa980f465c1d3835f06ca0bb49c59391165a27ec55d807b02ba3a0c6028c071a0e0e5c030826723294e4615a910300c2375406b92cd15ad4e2e031938aa32f0e9c1af836501ee4e4c9c8939704e2465c95e539781ee4e248819395965a27ec55d807b02ba341a9c8c36506be03dc0f79390a72703dc8fb939181264e2e881938aa71f01ec6888d13042e343a881d2cd056a440c5064c19983209c29c6cec71baa0a1c76f538b93f601ec68c53898076024a3c3c7870e4d4e1e0318170a70b1bdc675538386a63e0a9c0c3a707894dfe374830aa6fb051c28681b6a6f74dec5964845a3ee21129bdcb7126de2b5a9bcc59b0c214dbe1da936ea6ef00ec1385375874e0f2a9b6c24b05464464068866726da334a9b9d3190bde0a92995c06510413fae15482a30bea3fa603280528cf737b433d867d1bd61c849954fe79fd63f9c3468fe8a6e30054063536f8cde4a449b6d0bb21954dae8fb882e9bdb192c6f6536982ba0c725b7c5712319047e8dc811f041a01bc275452987160c2a24fc2fb04e5117e5b78b6715ae154424f845f0ae214a29b3c6f319d54d963798cb8a6c7292c6298a98a6c31a1476f535f8ada2a62142c2850e894d763288274a6b7181476d53598c9a0f3a9abc65104e5483e2b6920ea6ab018403481b4a6a748342755351894e13aa9a7d0bb038d43be65c90ef038d4d360f1932ca2bf432c8af8cd2a55714ac955534b8c1208fa127c723049e0e5a948c57125214d2606b8a5ca68f06ec0db8063012d0dd603f860904810a161ba828506354d161da81c8a68706fc16690dea303144c0dc430983de050c18451738d9e13f48c0503ba59245cc81d428986ea0a229a0c6e9060d46de2ae91b6a67f0fcc23d503b8aaa) (ReplayFast.packedGroup 6 0x177423d44f38a0213cc4a648578936215aa3fc4ff150151f627f8a5490432d844108da6a32b05ac8ca547b84ba096c6e054798b92173418254778b96101213cc54d0a962a3a026c04d04f14a3e2c8928f0aea16444a9528f98b224f2176c3a705d93e2697e895a9f0f0ea497f840298f315a463c4bff97fe3e2476b4d5b9e6a3e1c10d8d4a9a734a3c6ad8223047234e26add28f1a7e087c6ad4f278ac211da69ed1f30e3934b67938d3d042e34b2793c22d04423c9aa3acd191e0a51ce11a8000a8e310ec08d546f817e009a3fac2cd0fe905060a084ca90af0b3442b4c3b8b2e30eaa36ced702023462a35c54f0a9a2a5224ac6df092951a62a7854d1365519e2a7854b15455196066811ca8c7415c83484271add51862e883eea4b7174492d52cf859a0c2a868c03d061503e66eb8d9901f23462794c56b259e071a791c9531a5302cc51842f585ea4342692cf291e4634a410e82351a493c8e794823d044e3492694cd2904523c8a794cf2928c208641188d24a8c33e5410d8d5a9e533d1c79482251a5d09e61d38047009609e27c4cd99020e34626a6c38b06fa0c2a69bcd4d1f063e2411e8d369a9b51846a682271a8d518611482251f85517e10c8eb4a8bb153c2a68ae4a65b43dc9968396a8b7019c08d4ed1850609fc7685459820235baa2bc5a30b2e1ba2a2ac50309ea27a2a29c6090e3951462be91530391513e1da92e0a89b0ebc93b5341860e1aec94bd2972681512e3e4857ea89317fc35549ab89ee26aa8afd0b9217e092c1df915ea88f005c005815285170abc1455445a19618c494dd29b10dd0a2e122828aa8870adc15e8b00a4e70d2c939544190624b7c8f5847aa87f079c15e8f40a87b157c36d8410a877440439642e98d920ba2a1cc2c7282550a61cb83230545505e0f38f4aa81f0ec4a0b52138b8e448a5c9c5d70dd52d665ac8b9316b92d663688b5899cb503ca1485b2866f0cdc9094bff97fe33940848d4884f7018413d5437801a002c076543583f2005c2cd82d6a85f00fc049542997f2008407553df85ae0e5a9bbc60506b23d1a909c129232f1b0c16b4b898ada036c5c443cfa6ee0e945529429218e0f3c93e93df24fa465c1d290c714ba29ec33786f708be21b443787bf0f4e44860ff8353242649da1e7d377074a50a455291d1074a292c1e790c714f6297415c866f22414e560de8a36a243448422f4285850a4a0a908c56d0cda48429bbc09d26ee4e5493e8aa5286a297453d866f056a07fca178a36a86b0d8c2c85433a3e61c6aa18c6d119e150be06b90cb285b433c1465395954a50a404e834906c60d94553942d15622c2c2b89394a1bf15c486f542d8f4629b29cac6d1272950ae1b1809ca85316449bb542782d201840dc542586960edc939542384523e429bbd3771dca49f48cb542180de455a948c21d1ae143561db929088ff435492b4291877e0a420fdd16d25be47ac0fd90fd08fd2d663678b58a83f079c7625377a6ee3b92a0ecec5283745b496f840ea833079c75a53318c5e4cc2293c2871f210a161ce90b9050a149c8d346c18bee1b02a0ad1f30e852dbea0a8b6ea82f1e2c3df8b96a82b1e2c9d2c7bf2749504e122839b0e794e9637b8b96a6d3155489453318da21ca25cbc2c7069a4da25c4c67724ad1cbe1ce872e85d304c417442ad81a20ab2593d0c10e520b6e3d0873d05b6098a592cb2517122c9c3188b96964b2c943169330964b4e94592446f875611baa08c3ab072d503e00f801901d5501e3149406a81b16643754b938daa2e4a35fc6bf0dd51b16362849b05ad502e1d58659277e0172a04c64f280f4efc2075405858e0b9a16ac72105aa0e5aa01c5a70b5a19faa00c01d001e031a9ffc01d018d4ff685f90b922bd49a636b8553026a49a29fdc75524f91896291851f0c490a161638284a7f3143426353f7826a2a7a9fac39d1bed4fce2cc8688967b19b459e53f18076031a9f7c2d106814fb61d183ca850b1bdc14253eb8dee4faa156c1570de6199c15653eb87660d3c16381bd0ae232e467587cd10da034412187bf253a0a8a9f3c62927cd4fa60688ceaa7cf1b2420153e58bda16ca9f1c37b06814f8635d92f90df90f3e3148631079e2a429efc3b707662cb29eec0d1054538ae0218e2aa7b7174c1b853d985a20e5a9ebc24b21ea4f5613993d3808a33a21b8c03f03f10a4685f90b921de0e2c8af428d85220dc414653d18b9218442d186eaa79f173413a53cd8f6a0b9a9e5c5ef25ed457e1dc915ea793165c37553c7a39209c241cc04d10714f163d7878aa787172437553c1801e005c04953bf84ee09cc9dec04514094eee00f8011018d4ee61de8c82a76f3fbc036806108954ed6005814ca7670ea48f18402a7630aa4152806b1fdd4ebe010801301894eb62b883b9038d4eae99482a4a72b2c949ca8b12a72f0ea4372855f08054e563028cf099a70ee466951078dee441a23fc55d08fe14f426547578eae024c020847aa6d74e5c01f830283e344540f8516b8c0a45ac90150df8d9e33c20f8d0df14f60d940f89395146e275c07b815d00f63a0c9b58d12a753172437485a30c21437e86f93a7874242728b5c4fd0d9e45aa9d2c637170d4e8e209844ea743210c3c6433980ca0ce29cfc66701a20a9a9cac2bb27294e76285849327370fcc8a6539983c2077c152529b9086))))) (q (q (q (ReplayFast.packedGroup 6 0x186c2f18ca30b7a05e41e9805107260e04298871f0a7e09dc5d58c931c7a47045fe84cb19a212a401a893910ea0c5a5d5cc7b00360e4c1c48237043e2eec62f8b9b05524c6a5d0cba10d4633625d0c72323852e6e01f811123912de6088938890431c8c38f88210cb5252601891a290431a9466c47598e4217e492a46cba78205422efc71f0ea916e60248de2862f1b2c3e940738cee19bc5bc4051883601cc028805f062e16565dd842119450146028807302f2270c2f78bbb18be088463d41798a8614c423c8bdb08ed0146662805100e605e2276cc9f176e107c5d942058b224a3c4b241799776109c65b407380e601441028cbd00c6006c20d87230e4214e429f81dd198a17342d9859702f1081602880730bb2081218bc051196d081603280630836081429c853f198a05e63f484ee80e700fc028841b013205e41ec859d0b4a07e420d8381071e16e465e807323fa33120bcc41b007e02641c0838f02f2177c2ca883882f3106c01f8097062e007404c805107020e3c0ee85b902f206c427692ad1eb207ca276c03f0836026402885430726025c18b85b9036247fc1c480ad01ce13b44108c7b1926087c62f4317807e106c1c7853f03ba009c18b85df883600fc04b805107260e042dc883100be490430b8cc1196e108c66245b99946330420e8cb689db0e4c1c081f303f2174c13b4317a3fe05e409740518836014418b8bbb29a200fc033809909da531c0d884d7277913b620d8317177600fc033809927ca0f6c3918543072a0e0429c8531071e14fc0ee85d9107213b436081470b2a131c1e68e268b2b481c0394317a9a2014421783171386165438386ff192a533c66845958a720f6c0ee85310e46150c1ca85d90d82335218bcca7062e135c65743178e0e1bfc64694cf19590146a68805103ba496c102cc7b0446317a039c17903620c1a028d4d1085210b420d85d70ba6165c2dc83d1061a2524028807100e6019c5d08bab177a2f0c5e38b9b0bbe53345e2861b050e075c26b8bc883af075c35a83170b2a1d6410254d1998a4f960ee85cd27c9496e391872107b6496a73fc7211cfd533e390871f05f62e4aa66c72307260e242f98f6105461a22155c57105554f96391872107b64f92a65c70d19a132662ec87210e3e532a64ac71f0dfe325464c84b728ad2cde3368b36a937526c2ee51a388c2468aa65c4b70dd1327e213842d193d2f366598421179953261c083890789531e660842919454ef66578707191932f665b841f194532ae66a87071925325638387051929270e391872103ba0f642ec85b2936732f4655842117811f5e1d287d6936326cc4e18637136126ce318862f136544ae2b883b70c4e19dc3c7912a97c319bc31c47a981c21ea20eac39f0c5e2f82019c0330b8607528e0c2fb27793dce1c68387067920ce10c8f908bcf179c8e043f188c200c441983f09eaf3d5c7c084a31ee553163368a1ca987086469d54c18ad615f48be8cb8a97f079c1ab8f30a97715cc93d54b9846e08c479c4c778ad231daa46c55d0985521e0328210a76b005c9da5359818209d2915c3a5081d4316281857e908f05741d88f288faf1d4420846d98aae142486246b386ca2dda326c2cb06c2498a320c3a3105115de421881e881b0e943a7935887d72584206854b12c652342a794870a9a1524a5c94bb07e60fac2bb85e90be6142c2234577881a259c336864120da15dc78446418a96142c4b143eb92c60fcc20d896712c219b41d286e110ee21ec91586410cb21cc433f85b3210a412435985c107d61f5c42386d905b21932a5dc40d12ba185c20689670c0613fc834854b12c614349478f04a973521ca46846f0a96258c3e5864d92b22554a2094bc881b5234a5c874f291a152c4b194870c9a52ec4aa939712b215242069073096e3c9c23d8459018a0114a5ec1e7000152ee2a5896310ee21eca46948709fe4c344ae54b9a91a521c3a7846ea96f092ca0554b5a2fa15fa915cf2708f6160429e84590db6132c02e922a88af190422b46e18ca61b8420152c3a47a1b5c96154b38772072aa58c3b718f14af60f981f50016165c02951cba3964af2997c54f265d483e1db920ea95f1724994539987222f2c314837f04ed323e1dc8c8e98e34e6463847cd87661f3296dc39b25b52f862a78be09ab708bc10b8faa85ab06fc16a4d2d9a5a356aa56c89d039e221a8bfc56922fe15eaa54d4a901991f7e18287df060552ae1cf872aa95300740a654a78a9e239aa52c01500160332a51c4f51469215e09e8856a943352410d8f84a0a3172c828549f91a21b3c473549d8baa101aa4dc4b7060d513e06b944ea68b035c9a25499802a002c062525b8bf616ca4a3c47324b513ce279894686770cec272546da8da375aa2cc23504363eaa026c04d080135aea2c8e189ac740fc6b18d6b1af5525e1d4840298ef31dc2be549588c23662a49c217045a34eaa41c1dd2905524628c844ea91f01ac410548d8a9e25a2a45c38b05964c62a44d2fd12e14a3e2ba928e8feb125c3fa54878a9a257a689cd131db608a47634495859e1252a42c22d000126ae2169042928f26ac4a34d3987be16bc2d286fd09c934de69c8d36a0a3011c2024309874e07bc18482ed060540fe81f905108424192a41c1e104e535ae20f8d6aa07f109c216903ea903153c2a58938929b) (ReplayFast.packedGroup 6 0xa8666f8dcf0542235c3a98d650a1216742d786e9293e422266fcdcf0542235c3a985ab0b4a0e9481f4cbf8036016c8728381072600d41384cb39f0608747e148b587c6412a150c2a1116a199c65942a1854252b465f429d87460a7265fc667116a32fc66f91a2997f0a846e7874f295a3c3a150c5a50b561a24902829f05424b7465f8311195e16942ce801303f21854000913124a306c42f34cbf8b3a004c76b925524a10a862d285ab1b9e1a2490282a1116a0f6c1ec809108961a8c65f52558b4a167410b822f0c2a3eaa928c1f9000148162d285ab0d120ef445a85a50b561a2408c80130042033400d824b26ea47fe1b185daa387074486a5083a03a402c20f901282bf0e840af489587b2225281fd1d10d11225627884c911293de67a08f7904463cba658c3e320a930061d98638916b373c65888b50ad2199c1ee83d911ce153c31c857d06d2206c860872b0e5a18a4740949e916b0f741ec88b51d02373c2ce80130ca21a8434f8fe520fa07dc5eb48b591a2239c33385ab0b4a1a242ba889d19a2432c96e886b207e22d249dd43b219524c66008310925f16ac2ce865d0ab2420c483c92f1276241c318893097632f2c8e18c1e97332ec45cc51c38d2630a28d9cef5292a3c1a605c03504e50a7666c829d0bb52e666058b9893670da46fb44ed89da26ca8d8c03507260e0413951af8b5616741ee83d9275e11e423d85610cb932ce8d08cb3234718e41dc889ca34321ec0e8889ca2630f6c1ec91312572107c8cac4271ac144c61ed83d9207a2ff482c4efb8122046a44ac50309ea2252723c5791c7b481440d4d39903215fa66fc54f0a9a24c266ed1290a0648a265fc013004202449f6946499671534463440f8756193c2074cb18ac238f2653c59d0b5e1bac3778c318abe1d3c3278b7c985f079c9bb4c038eaa0f2a3e5c74f0f95057e1af815e89530e842544c018122112a5e6c359282d2ede79e8f2b044234ca49bc3830d81245e1ee83d90cb203048984305812206ea0a8c151060a155c6688f0e89530b2c1af83068793512c432438f85960d7c1dd833c860b05441828cd10ab6527a182c3d9060a3bea0e2c0d103890c160128013029a23442548e46835f0edc8bf415182a2439418281af185e1634668430587b232c41ef84c319ba128c46841af82a243941bf8387060a06bc1e4430587b232c41ef9325180105461c78381006a24dc0a88305122e00d462883d919660f7c60184cb194d245e1ed8cbf07b206b45e68c310a260c42182c30b035e0c120a8c151093a009400983d9196612a40a68c0282a324dc01a8381071e00940098bb702a2245c0a6830a976f142c46083db197e0f6400d801301322f320a8c03518a2009400982d905c60544601493787b232cc1ef8d650986337c2518937176e0f6c1ef8d38a07f430491e4d3989ce05ac69c4f59a2fa15e25e3c3db07b22f1a71ec3dd07b249aa6b2cd651c271d4c2c74d659aca37d62ce85a50c21378e2b984e49acb4a546b2492f9bc624bc31b89029bc718b431788fc9adb15cc2734d6b87622dba6b2ccaf118133661de91ae99ab006c99e42158c820852657ccd9083632bc6098cd499b332bc214841d083616942ce83db0c2a416266ac3db07b240f42119044997b098465e4933890a24ca668d4ad11ad330610f8fa8995f0f6c82b841b0b4a167430a83d9195d32f623088fc995f410c20f9068995b40fc212842f08564102655c41d08463592653c4a905c6245a64fc4291ad932662b388ca992b1c943aa4c938cda3c22646c5592609304e2d2859d0c29301e2d2859d0c1d2ff6216939097d70d848ca41d983b2076c39e4bc9a172483a5e3c09108912f1615b90ec978716142c190e4977b0e841e54bb78a0622525d9cbf901dd2eae01d93108ee3073c4ec432986521dc25d0c5970b42197a5cdc06500ad2dfe2498c0724f5270e75d8ed9045a346a4a4cd6b1bea352c07f8ed892731b943264821873e18bc2a7872c8faf20843eb48759e0621263828f0c904320840e18e1b1c32108c70948219d4e3a842118ea48faf3c0c78284231df91f4e2ab85888d8302741e283a50ea919e633c8edb04663b5233cc22f04563baa2f3c679045e179a33cc5e704663efa2f3d01d04563f722f1c6050c122dfa21ac2b724a100de01b843480a3156c3eb403580a2330401a89c31072179c64982fb19a21c2c38085e28bcf1c2438885e399aa17ac662405180a2178c662405180a200d441c8381071e10fc017949a8bc7014464994cb193200d2028c035138620e417d80510bf246cc01a89c300a217bc6624051806a20c40288393070231ec62f85e3198a10fc02f8617248219e411083111a31178e2f1803519aa20e417d86ff19a1178e01a89c30bd631ec62f822319890e560d8809882f3018c5f54035806a32dc9f28cc502f200d465b93e5198a0f6c3918543072a14e429881dd0bae1b04a678caa82f3334437f870b19aa135c6604035806a33140bc8cd118f608ec11c82231776324c62f877d236105e663d823b04722eec1e68c92806b05e42e688210b9a328c0bc80510e460e4c39083890a6214fc0ee8cc91742333401a85b30bde317c2f18bd918f60a941408221043e2eec6498b9b079a38f45f48cd117fa132c2428c128bc716f44a483178fa646842f34035802621246648ba1199a)) (q (ReplayFast.packedGroup 6 0x153c2a688c7122e239a108c21110f51676160807b021908462ce82108c1f0eec30745af86be38b22d5c5691985169600988de8b3b0a840648cd523b108462d2801b042203bc46b82a10b5616742d791a119ca20bc15a938c905f1694009859d0c22243c160935a8d4f0edc5f0421581920a842d28215077a092c8ff9318842b03242d2801b0429149e700852720090f7e1de9118850f3e3c143900287b713d497e4013802603241d182a10b4a20a41ed83bd04964c621edc0ef11ae32642d285af01920e8c00988290dfa1a9c1ef83db0fa222ec44e92b710e21e3c3e494b302ae13ac27885788fa322b444e80e11195132e768938c87bf03bca5388d687b315a42be40259eb24ada009c0ef11ae1a9c00980250ad2221c28194a70af6206407788d721724adc88a88ba804b03bc668401381de235c35380250026052c0648ca707b22254a5687d087b30f641ef8549099652023e8c89d01de235c2b4857b103242e406482a107724b8486580d123b222b433b88ca8d4f0324150864f0e9e1ab2346c7c92189183e1af8da6846f183c79c8f49046e34c2307c60f1aba08b47e2460fa97208ac6a745e780f60aec64b45bf8fa216fc115822f042e3e522dfccb30432349a1eed17d25ad054615f869c81930f6c1ec80c90b7e05440488513089105460a891af01de235c1ec8151275e15a423d862907ba11e42a480c9231e10348d085e68b7f229407788d7295a03240a880ef11ae0f741ec85bf08f211ec8c785490ac218a42b485e791a213d4307857a8b7f4ebc2df88df0192232c009859d03ee0a842f391a31e12198e2428dd68bcf0f6c1ec811108963c3c0008ed70d4a097478345bf857a3b5a064c8c1019216fc60391308b7f032400d8caf0b4a167400981f70c261a3223ac5e70001032615080c918261aaa064c6291796230465784f101de235c0a8840d0192198c23a90e50aca239c2a792290b7d198e4608caf09e203bc46b8151081a0f741ec84790a9215a42bc860f9036430447385bf8e5a0e7c45245bd8ec61cb21f8c5030af505461f885a50b3a18542d5859d0b7a054432f45bd8b7a0fc415083db07b2416c83f904720ea107c0a88bfb1fbd16f62df83f1054218a430786630b7a44c4657859d0036004c0fb868d8002494404c46638e9e1a9a307c5bf02a2241a2dfc3f1182516f647d89270c6224a21f8c59d00260fc40fb800087e316f41f882a10b7e183c83b8663120619b447f466384ba3f72307c5bf07e20a843078fe104ba1a4c481460f8b7e0f6c1ec85bd08960fc4346890304c209746d88fd723c224cc6f945bf8b7a16ac2ce83f10cbe41d41178fde8b7b0fc46fa44ed84c2096c7ef43f181de235c0098021019a0fc40a885bf0d4a13b40098021019a106c5e385bd0a06221a2dec2a107b2410c8358fdb20da16f46de45bf87e2054400980ef11ae008406684ed178e004c2ce81f7000200840668dc51fca41cc12d850311150fc61f8874f002616740fb8001002600840668dc5262e3f921f8c0130042033420d860f02a211147b480010b7e16ac2ce866311fa0fc22dfc01b0026024c2d283db0b5e20bc1b186fd09d50fc615083d9203e36dc7df9021201616fc1f848fd8b56167433183d911fa08ac6d88cbd1f9d23f61158fde8c1f21ec0098021019a2ffa2dec5bd07e113b6222811c82a30a842d5859d0d5e1aac3a78662819303240a884ed195e0e041c4853107ba0f6423b88c118ba4a520a8c5310e3e16ac2ce865d260a05422cac3b70cee036c1e344ed89e214c438f80ef11ae0a841ed83dd07b2032423b8629199a32dc2768be9090a24d447f85690a9e0e7c5e7857889db0f6c65b803500021c7c2d5859d0a620f641ee80c908ee197423c860f02221654276460f87b200d4000871f0b56167429883dd08ee19741c085a50b5e00845d991d10d4a31ec1178cc489db0f641ee853108ee0e041c480ef07b60f641e586a509da24c466844ed985608bc61040c98e3e16ac2ce866309da33240098021019200d41ec8001194632f45ec44ed8b561c7c2ce8663199213b430788fd125b00d4000825d18f5183e01a82a107b60f640008ccd194632dc63d848508c22fa45ec8111045a2eea276c935125a18dc47f41518b561c7c2ce8663120e3322077c5ab0b3a359407787530ea216142c181510cba32344838cc7199243920a8c1510746359407785830b0a1d4c497862917964394a648d650036004c307920509d9183e2878d6489db16942ce83db07b2183c27688c0925f32fc6469315110643920a8c3a31aca03bc2c185850ea21d4c2d5859d197e030432d888317860e1c0a883c491070e4c605415181de0f043a987510b5616746b285850b0632fc060865b05420f6c1ec8151236244648ec8bc326522fc4619844b118105466b2801b0026008407a811b0362143c04c40ef9aca16941ed8025003616bc1ef8021258e14ac0778151074649f41e580f5013a0eec08d86fd036205c42774151a58e156c2ce82a10ab216ac33186ad125d03be96385590042004c063855b0aae16742d786e90a5603bc6e7815081df169400d85af00420e8c93e83cb01de0eec8e586fd11061bdc8454151854216ac2ce86630d5a241c0a890aaa40b06c404a51a387b63bf281fc0c108f1373e2888d649a7f0004a4994a099bf08b410b822f1a7d) (q (ReplayFast.packedGroup 6 0x167c2d886ef0032016c2a285a702223c9c1f992070622458c12d81a70fae00040f388ec84b7004400c80988297167c2d8825b05ba238c450889707420f0c375814b0b4e167c5f8861524ce11145db8c2b11612fc631486b117e2236a5dbc5a70b3e185493384450991225e47182dd04b618a42cf801103c200642d881e3003e0e5c2a085330a8a016c60c80cd08ee31740a586eb112e06c404882ef0809225e2cf85b10dd618a42a2801900b614cc008801f019a11dc5db814b112d2fd660d825d183d225e44b85a703be004400c81dd0132499c2208c5726262fd40c68bf698bb167c0088019004616c40f181dd06ca02641f9814d26fd052e00880230356052a471c8a1078a0e840ef85b103ba16fc9e188e298930d6479848e39162079c0ee835911c63d2a609cdad19c6086c6d24bb783ba32145db8c4897c307740ef8c0c976f097445042dd83ba077c69f425b979643dc12d82dc8cbb2edc6098f8d0436354a170ccdf0cf50b762d8859f07421bac45082e111c6077c0ee81e7176d096e5e590f70cba096c1d085a70b3e004401185b105ba0f0c43b8be10dd6185493384450122052c17088a1099230ae0ee88cd03ce3d5a5f0cbcb21ee0e8432e825b05ba0f0c1708be11141305e7288e55044639d25f0c1e71767077c0ee8f7885c30e8445842df9eee088c79542dd90ee0b7404e85ad0b3e077c0ee85bf112a3d247cb82171f890b760ef81dd0b7e02742d685a70b3e16c444a93c32666004401181dd02960b7416f88b085bb07740c5888f05ba0b847bd425b8742169c2cf81df03c207747598611176623dc12d8ebf1d6a1a7c15782a51211096e47b81dd03be3acc00881e100462f8410b825b055e3b3c6ca89090d3e243a5f0c1dd03be3acc2d68edd113a3b925d9c1dd03be3acc2d3859f03c216c4375861117661b445f281e71d7e3ad434f82af054a24425d9c1df03ba3b4c77082171d810b7e72e8e7905be392a32ecbcb21ee19745d98011003e03dc0628bfe97672ecc1d081df03ba305c2df80f70022007c06285ad17c1305e07b80110032024c1d0859f0b6207741e181ab0dd60aec8f688f697c3027444e85b103ba36747768ebf04c24f0c47b82df1e352ece5f083c31dc9197660b8fdf0022007c07b80c5239616b42cf8bb30cb930866108f84976716b42d3859f0b62007c5d981df1f0a077400081e1054a1a7c610c21d1fb9305e008801f01ee03142d6859f0212308432e8c170d3e36fc0ef82231b5d305e0ef81091b5e07841528c171b8530860848dc091c71b444714c198022006400f80c500b50be60f081e30746520c17c8396982708b410b8d42831f063c0c68197033233f20c7c18f1ab2062c680418f831e062472d4c0b9816304c0be81891c69304e6058d0102ea342a605c18d032e060467b4c07874600440f081dd003e3064a414bfb83ce3df2439c55910e52fc6471862f1141184e2d3859f03be07742df8f311f06184c10d80911a8d2fa612e8d9697cb23dc3688904912f223c368889697c32f845f2426184be3afc12d8edc84bf098412f8eb4867b0de419e4be583be077475b8ec9042e3b525f0c1df03ba517c76348598dca21624d8c6f713491c0e381902b0e0240da381c7030e1242624c5c9b113062624316898a97b30ecc4f04bcf8552241c1514bc7818e4dd24d6c1f113592f0ea488406977732ac6af4b5f8b6624cc2f48446910700d41c9888304e21a8448740c7802a002c0634b5585964b025a9cef11dd21c14775445784a6115a59bd12522a642c2599c77b02191d8e2b4854b0ec648f2331c24b0cc52c3e125914f0cc70a8c87a866304e106760ce81c6961b42fc31340838536020c223426d865a488a134c26904da0e5a49ac08f0112009a009c0a10086004a2e2c6e5269e4e5a01bc5c5094a00da499c61d0be616ca498c54b0af5084e2b982128c3f15642c6416782c6059c3e840a58c3e029422d401380263d92497c0131f0d24b6009934c9253004c9964927802650f240ac0131029245e009933a921f004c638490780264c7a481c013257d23fe0098dea91fb004c8a848fb80264c02474c013261918f6009863c91cf004c97f48df80264ab246bc013238d234600991ba8db7004c36d4155802605522d9c0130b65009e00980269197458c2d0845a879f1d541e745bd8a9e15a42de48c78aa64b0a200c041080123068808cb8917745d427348ad8a7214fc73f84e6914b22944568b070c5a2c32456c6370c5e2d4a452cb55161e18c45af47598eb2532244ec5c7112b1a9432e488b842a292a3acc75918f5221e000822f042e319243dc8eb055e23a2417c92d19911fc619684e88eb31fc43ac8cc4901300ec04c47f1806a2f5a3acc7f1241a1d62039c073166e2cca3f8cc7b0fe2085c62f47f1806a00023acc5390a7e0a6c3ac84ee88f319842e884788fa3004c05c946e8cc7004c2e9931e8b4b004c5f2805a88c341ac6de846120850a8668982a11a3a088476642a18476088c6884215944e073c4e34211a41e42ec31340ef859643ba064c8090fe1008678486631df9006e7ac8cc28027004c10880c901de0a8410a83de8027004c46f88ad0fa20a8400d802101ea19bc15b8dfa842b085466844cb81a2132a108c21101de235c64c857d103242e42d280c9113a330c64788ac8423084406480ef11ae) (ReplayFast.packedGroup 6 0x240641c847a91f30efc12582a3040e1c7c1d588f911be06fc9ec48f987561c7c1df824b273241c458744ed89da36c2134c03504d1216628688588b8b157c2e248f7884a32aa3d4c2b30f5123d6032938891e71a7c9094179807a05e2109c509042523c61d188028b5f0eec2d748ef875224e2370c5610dc10b8e2e48e2480670b8c01948ed8ae252ca450c385114120ee01a883a814b11b405243718b9a0dc216dc39b05b514a601d852891d70efca1448db875e4482184c14306110136a30804c919b0e0ca4548b787364cc217ac03505e922a61d88b9691430e4c48b48938776320a448c2d309b92236799827491032c3440c487785a2058c70345b18756196491a41e39142078c13fc25d0b61078e0f188a104fe0e8c011c011004622a48e883bd1106224213fc1e3114209fc44c88cd115109fe0ef81e106f2220445441e383c6228212ec3ab1125096e060935c83c70e8ca418629179609fc12e86a503be07840f181dd04b622341cb425d83ba07841d1948304e209fc32893bb07960eec45b81df03ba07fc3408f2f0d3e08b412e81111a8909fe1d185b1113221da12ec25d1c5e09fc7dd487790ee301c15c88da91c71c7ca0848cd8b5a169c0ef83df180e19fa458ccd30506432a44cc5ad0b3e07840ee8271186e520a447c4cb111d225e28d858e912b1844340c1df17661a047c8821d1ff51a0610b822f1f6d16c62d3859f03be07742d886110d0222361e085be8d031c7c17cc2f9003d16c61d283cb244a0eec2d885a70dfa16b4340888d215a22da449c64f290522461de82f8911f374c6ed82811ba92236454866f11b522263028696910f4a6c86542dda906305416e4881a8060a9243fc217045e3ed2130c50f0b1d097e1308d9d04be2fa46c9487d8ad6463243dc50325f920ce669939f21951f5e27a89308f7b430497946ef8ad6140c2a7857a851f15a43a4414b89ee24c200fc5b102960eec2d386fd051e007c1de801900461bbc1b281710f7a21ec0ef81dd0dee1f5c446815d1d26085c74b47d783be0abc0ff888902ba3a5a3dec6f703be3e3c74d81ff11d6057444646ef8b62052c1dd85a70dfa0a3c37786f706a63f2a377c14b0b620eec2d386fd051e077c0ee86f706a63e6c10b8f4c851f052c1dd88b684af077c0ee8f4110663f3200fc14b077a0eec2cf85b103ba095c00f87250dd60a3c47c89131216184e15781e71e790a3e2cf85b1003e1c94375814b0776169c37e8257077a077414788f51212079c37b8f7e851f167c2d887250dd6077c0ff86f71f790a1e2a794aa803f22640a583bb116e052c0de8287051e0eb400f888110fa1bdc1a782c728261ef493b401f8b62052c1dd85a70dfa0a1c14783bd0032007c07580d7056a1bdc6ff428f82960ef400c801f01d623d4484887f07760ef448585a70b62077437e86f703ce37a479f81031d850a1e0a58287077a22a2143c14b07760a1c3eb828f0c26084448f461380460eec00c81710b62169c37e83ad0c26223c37b815d1d19184e0de82c728262dbc444428f850e15c40a583bb051e244c3098886851f16c40a583bb0b4e1bf41d6828f11ee1bdc1578ee2851f15c493942878fae06f40a583bb075a0a1c448828f0b62167c37748918b3e16c448e86ef80a21d448c986ee850f22c42b8814b07760eb4143861324e6221e0ee88f9105f079c1578f408c27052c1dd83ad078249cc47c89250e9e0d641578612851f2414a1c8924850f06f41439439051d1f5e2b8814b07760eb443587d712261bdc3a5867712291f5e0a583bb075a1f5c41788b70f7a21ac2b886f70e962e5c33b8892905f052c1dd882f10d615c40a583ad233920be2cf85b1124a01443a886ef0a2e163a3ebc86b0ae206f43eb92b7116d1f5e480882f12410a3e48081cf11110a1e49081cf11210976333852705060a046f742578d92052c1de83bb075a1f5c028825711ee23e447a89010ad249ca12bc6c90fae052c1bc825704ba100a12bc7d70b62052c1dd85a70dfa18a4364837904ae104412ec55f11621b54466425787760ef4364805104ba0eb42d685a70e9e0f048e6856904ae248c48988ef12160acc661839b037a091416d886a84af15a40ee86f7256e21bc3d38287069e326c12b428783be242448d824505660a1c14742578dee0e6c1a787cd1f96095c7a6425d91e22484486825d123120be122839b0f991f5e0a58be507760ef43eb86d111611f5e48e88f3124a244412ec39b037a15c412287cc8297052c12e882f02961c7c1c083cb0b5a227416e425d83ba09742cf85b102961c7c3758be51896321c0ef821718d909760a58381078a1f5c1af814b0b62169c37e859f0c22077c0ee8c7b04ba31cc10b8c5084bb1c7c2d6859f03be07840ee86a3112a0a9412e8c47186a313414086f7121509760ef821718de31a437b825d11f11f5e0a582dd83be077412d8c7f1872087462a425b83be0774443414b8022078400c81e3003e052c1d2839700b63064066825b17c20f141af82dd06ca026216ec019179618a42a2853b0a82008c7938091086e11040b884e684b7052c008801f003207840f183a5072e016c066840d0a662f2c31484030a8a169c2cf85b10dde096c86c83f31e4d096e0a58011003e00640f081e3074a0e5c02d80cd183222840ef81dd181a07745e58bf5074a0f1429986290806)))) (q (q (ReplayFast.packedGroup 6 0x17bc97b80e30e420ca246ac1851d1d1fb6316855508ce1fb43dd90b910c626cc88745e5a0d6245c83744878cea1d0c2f2848687af0f5c5c446b5873e2e5a315c92f0e550bde064839f1032206c85c90c105ee432a2ddc0c9073e0ee42a7857d0c72206440d90bf2172430489282f7997252ac39686b50bc216ec31582f6919f0ef460148c98a063272462c291103122fe281854f0ecd22e630282408f73181497583590f7122ce85c936491630c5c30d48ab81a23362451c6772429226e9019101256d11fe2b7867101c211fc31348858ad2115431380e10cee489a43cd40f2319202e2a7880a9083480c89a87d69017452c96447fb8d920bba18ac3b9037a42fc85c8315000d1f9e0f9916d12411ede17c93b08f63206466745258ea249f2257c78910d632e49d686f302ae183a077c3bb06be03ba255c6cf196111be2ea83ee88670e9420d43d386be4e9a12ec499266d032621983d30a96233c06484ff117e153c472854d118a097446e851f11360ee425543d39192159c1e987b10a490f4e3db886b0ff2483c25783d31156034433383bd05520df4414846e8f6f032428188848ecf38f42bd469ba96a43221ebc76910de483a1b9c8a90f7e0dca1eac56723110f4e1e983d50ace121a064c89b0772032446a83d70a9e23942a688c5081a241446e44ab87a60f5447e874910de1da424388c887af032446a856907ae0f5434d88e5113606f41dc876701ca21c443281cf0e9222143db88ab25ba12aa3dbc67711911a6e1d280c911aa15a41eb83d50d361d3c46e889b037a1d9c0728871039e16ac95b888511564bbc45c469b8d361ec60de889a8d370e9406488d50ad20f5c1ea876701ca21c434d889b039e221486386f711711a6e65c889a895f0f4c1ea84898ace1222255d129116511be95b88b88867032446a443183fe0c7a1e8c135095d0dce4368cb882a31d4423740c982a20dcc28484f111f20f441e983d50862233c45f88790192154434d880b0f6e1eec219846500ee4922218c4ab10161edc1b984f10ae623e41e883d3118a22fc218861f0c061fea255c3730a1213c42b988c5119e1a6c3a8861e82a3054446283730a12233c1b984f1019212ac405869b8d362392255c93506e6144427887b709562212064c55106e613c41e883d707aa2e0402886290d9203220a8c3730a12233c22e83730a2213c447c8885117e12ac3f387b1097e210434d88e50ea22e04458846f0c52180c0a888a28d370f441eb869a86e70dcc2c787fb8ea623721b9c573166a0dcc464458b8ab61d442c543738ff60dcc5f047fb8a92239c2c5437386e61fea5f0c66d0ada0f4c1ea85250ff2121a473c75111ce2392257c6d5095d248e2b9892296bf09fc01383fd09892d36372805c935b011c343493591f222fa499c6d51e2512ae1e883d300fa10ca064c463019212aa482c8c90ff7443c3fd8904925f1b243968629264d249e3a993ec91f323e444d49058ada0f4c1ea866d090d240e2c080e291ff19b41e348f98a1e163c47c874d0ae20f4c1ea88c911ba4324336921891fb19b446448f98a1e384c47288f911f7156448d48f98ae206f41eb83d5118a23744648555077247bc88748e988b209fa473c5551189231e09881b49163231420688dc8d371b3c2a984aa8a4301ec1ab81a089630e848df44af895e1484258466b8cd6036c06b8aea8cd72cfc06c8abc84cf099c17a461b84960dec168827321ea011401345c3a17e42e4458459591ce148c2ca452587aa0f5c3b044ed89ee48f446388650a4a1f240a542418d36219c865423fa8f613b20ebc04327fe0532086c54f24124ada02cc60500f60d7416087c30d36067c0868241047e1c7438d861b0cd601642e181d691cf0edc46fc6770c712266328912e87b315341ec4895848a0ac49454847844208b479647d1935a2d3236dc25101591a06882910e8cb729944e781351509004600888f88c7b004448240138022004a2d9c0111269059e00881668b5b004449945a780222d7a2cfc0110fa1149e008892e8837004449343178022240a17cc01111fd0b76008916e84ff004447e4269802223ea12ec01111d1095e008863c83c7004447341df8022237a0eec0110db50556008815481c700442d940278022009a01bc1cf108d007e13481f68023077c0ee80370b7e00442d6859f03c6095c00f80e32906030413f86a50cb5095e1bc838105f1078e01b801f03be07742df85a70b3e301c30840378022169c00f83a305ba00441e082f8804746dc29e939a802300442d3859f11290046008825d003d00666338221045a377a008c01f0746520c12a80e303be004400c81dd03c61a0412b8d55006e06ac04988990222008c34f8526806f395c0ef81dd1aaa1a047c88f410b4e167c30a92670836111421e8fd51fe23f6418b8036976f153c27f85671c8d1f4e1db90d283c3145c3e940e383c20774071801e9767079c1754b978c5e153c8614b6f81c22c3e1228f20898f04c426345158aae14542c34b0d8a9e42c249cc6f71e1924962a792292479248e249850909d12486418804909910cee253833a923f1584201491d8d5e1874358491b8a1e44da48cc0452391245e3988c5a922b0b44949465f8b52197a489c1b10fd524460208067086e025a486c54f0da2213c894490b85f62812484c03f0fd524160df88df2731) (ReplayFast.packedGroup 6 0x87c72a83bd04960e8c18485750bb639fc73c82f5255e37b43db8bee9cff176c72a83bd04960e8c3aa871f053a50dc1b382f5278d39e61b385da9233003c64e473784960e8c48c46438e6e190c8ad4e5d877a092c4718e5b0cfa1d5272dc3bd04960e8c91f83970cfe1a848d8429da3b20a74a364e578ca2476a72acbcb01fa394631493149163176c12583a31c120c94475832926163d841ef42d385a608244584af18daa2bc2725c2f504e138f6a178eb29c6b19b44fb4d45864e351210fc0f1043d38be2e393ce9c5b104c2f584ea843f0c2410f4e078a56488210fc3a3239651b476b803b1c0e3b2c10f8ee70782099a703c065244620a40494267984a085c11180011e0a173413381f899833f6c660901a9bff14b429584e6911b1964446805c9bf7346476b82211d9537d624c83209be70d9c1e24def8b36445a6f5c6911e1137a61b293d296574bf45954ddf9dae3b2c1118f049bbb1bec1a14ddb89321bf204ac493098a376404a44c5808200f42624dd980c6019c93d479d8a061e726e9ca6122522942448c4991121373e9069175068524560b6891491231be44484dcba3523c12080cddd1dc204046904dbda3ee031c6de4dc589d612648854919a25e24641394dc393b213dc5504d9581ae36526dfd3d504ed14fe1cb853f232e13a26ded3ff02e119163908645236108c600082311aae086c7c942318462530a6d8c041293936be1ce8a6e9a2b092c1d1927f225d066e0cd8cf91a2a064c68d4d479a8e2af2409c597102536b62a0853e9b3b47746ce90750d2241fa6cec68f0d2641da6cac0d91681364e0df91649acb456413a4d5f8a9e153450a491d8d5e24743444be181ae036c4f348d1877a0e8c8ec8cd917c2444c888923f11a12f861de824b26ea476400b8be09ab3352469d82231ae135562968999246213926a7c2770ba609c229fc53f0d8a0e5a6a3c59515d5351612780e288c711542a680cf221a118a397d11f0e5d34c621784291ac1349ea4683012299220644090b090b3157c42c4d13888e01042274d1186123c3a685c3eb1f1132360f18c8c9a0314b47b64cfd903242fc4b089570c4e254a67bc95f07c62572672c147273933568fb9190809b0fbc2ea804c87f71b9c1fd407189261394038920a96d34adc5b44cd18dee294a666ca5b07b6294a293c5610a4d332627a8a96998b13fc27a8a84997f13fc5454cbd89ea258a65bd3bf08052b7627f8adc996703cc54b44f38aea14742794cb180821f72657c6d512b132560df933489e7053c2798e4117db2fb44b1420fa41a3ea203ac075192a083c2cb8406995715aca284ca781ae036459d46238c4602a422d4ca38a0624fa64ec2d70b46014a64dc66d24ad32664bb923d12dd266629689988caf147478a46458cae19140714bf98df61be45fc4c9799d220e42264c9580ea462c2254b33966615fa5a2c4f516892ff695c8bfd232a40f2276c13509d91dee41c8a050985043e2bf877b021d0fee1fd948c991f48347b09118991b126426e4c6582d23192643c59515cd31ee28184f5142d31a620484ea8f3b16544f343098f3a15ac1848575040a0ee4634824b0bb64b748ff834912b2256c95b86f7058e0434436886f183225a43df87690386502c18d895f03fa0f7c333925712c131a63ce83090aea0814634896918f625641b292d912ce255c642c66f11730adc45c4c7b8f3a0c244ab8575040a15ac1d1942518df20a44ad4c698612255c6348c6f12b131ce37b88da98df15d4102836507d60e8c41490fb12b60e0c95b86f710d621b486087bf18de0dac638c353289931be39592030d92498c4b14c69861215d410283a31052311e086895a8f3b254c184c1d10aea0e8c102830924fa176c96e91ff069228ac516879d147218146348a3b0ad24adc37b8cf110da21bc36a8765108628d42af87148f3b07442ba8205061247fc51692dd14564ee40868a3a861315d410281d114520c2451c82b90b5619bc437884321d915de0b5860e87af153c2b386710af215dc876430983a20e8c1848a3b1906193c3a7840f070a09cc04e82fb277d0c260e883a3105228b495b886d0f3a21ac860854f225228ac1b2885707ae28c43288837061202ec6238a2f056a07fc03f835326950f5e0e883d7146531b618b91b098d315d464a4c6792de04344b84c6582ca009a62fc96d039e250a62ec97d19ba24fa62bc4150891315636a8c51a56e1bdc1a791f4989b0ed4625c0e11145311e28980270b6648e261cc3dd241d30d60368026980f07fc6034c2b89ce45d42744c198dee475c95b48c7918e0b92603c677285a483a601d17d2189197e2cd865e97ef15c4a124bf58652239417c82a48d9700f43654bf1a1de20625f4c4f911d31b5438e4023a67e46dc011949911d12f962818dd883d707a40f5892e8e2b18143e193e70e292f8688982d6804b15a4012493389ea24ca5cbc24b074644bc13885d30b7220e42644b35818e3fba4d9c51b256524d63328dca88cb0f8c232492f8e761e5a490ce3d2161241630283590e3923f61fb804e91f30e7c420476b8ad61dac8e148e781363492472c72120e10326097802680b3032402c40098192002239cc0c90e711e5e06487968f2b03243ca473b81921cea3adc0c90eb50c961de83a304960c942ed48dd8c522f2c2e383a311e2092c8ec83df0c7e)) (q (ReplayFast.packedGroup 6 0x255c0598a3c96df02cc5234b2f8e9e1a142a6856916de15f42818b2e96df15fc5b78a5f192629625b7c8192172153459fd20f0d4e2a6a597c819217215345bc428385063c3a27bc3b713b90a0e3a782830a0615345b78b8b0cc62064194c567199d0a0e141850b1e050a0e3a783a50e3e13dc7818283165e0ca408e8dfb01423222194cc25088a021c6ef80f5014e0ca2141cf030e9e1a147848dd717263b5c08d82830876008459f4b939e061d3c3428f091dae046c34884451e092cbe1dd85750d812ae63368ab889ef15342bf8819171642e434284f71e121a9c5c944f789ee483c5974b938cda2caa597cabd006e2cba5c5d0b916f32dbc907866296df27744fb8bb513f9283e28184ff09ea283a48cc00b12312cde0e8944e8ed707443b54b0f83a22cda451c3b7114523761d98c188ba71a9446e44e185662dba00fc5d3003d006600c8c628337138408f418f831e066a4efc2b3161d26a62b381d487a313f41e844b1877612c2377c1cf0ddd0cce1999420932301845bc490b81ee395230ec5db04960ef49cc83a31c95169e30e85a6886b0edc21a4907a36244b227bcaeb16da2e2c27b80369133140c8bf4883815e04623dbc54d14611cde1e883e987d20f9c49746998daa04d497546638d4e286a184c671061113ce3af8796861318c41844335876e19dc7ac874886130acc34c42678a06009210fc9b90cde264205dcbf924fa2fe41de824b043e0e8c13384f30612226432880bb236209cc9d886a3066a0d8c1698cd91fde0c3c69b42d384960b4a19ac89904960ef49d880c3017631941d1865104e646c496e8335236a07e441c859b1c0e372a19ac6a30cfa226406183a30496194413991b125ba0ef466c8fe910721edc2538397089630cc4ae430997f213cc96e82670e9e0ef4125821f07460c24728866306c605ac4728ddd062e46c439b8273072e33645c983351072220c249850d13bd220ea348569193232f42bd466384ce2fe472884f325ba0ef412583a30cc646d4a1b8883072e0b5c47ac59b0b4622c61258e572631198e5fc826709e6394496e83bd04960e8c8ec867d0d42396c8978273008a1eda279c2670e9e2fe4125821f07460c242ba86631132194406191b104e623d42ed9115121620e474d8e0709e622c42a28e8091eb2fe413386630ca246c444c80c3077a092c18488f5120e4e9c89693b121ae304435182a0920f0c2410f8bf904ce198c47a824b11321d3c1de93b113520a7c9b68c6691eb092c32891b111320ef48ec8cd90d4623d42ed8367192244b2331c2670e9e2fe410f83090aea3944331890707a60ef42b49437178e4db41038fef1a292f1ea348c5d12dd241e74685da8cc7087c1338bf91ca20ef412583a30612198c73c93a71bda4abc17a82f917de09cc1ef86a500d62de4a3a46638e9e476433386628f6f50d49ba4663a8d230044ad426797f2099c8ff826717f215d472e8bf904ce4b7473f83bd0746476466c91112226241c33193151d9d099e5fc83bd07460c242ba8267274e0d7c3db824b184a0bd41388b35178d099e5fc83bd04960e8c18485751cf21d5438f85db1dae30944758329286e3b2c1338d149cf339e45fc4ecf877a092c1d1912f236250049ef4e51979639449cc4da79376252c276899a9933206440d93fd2182326267ec957042225825fcc309043e15a41f58cfd0af9250e4a18bf9194608444d18bd112952fe64a189a90a9e52c4a4486f70422268a4c6c81b21822fe44c6821113764bcc4cd498d932e4bcc4c64bf992de4bcc4be49a992fa25445e889a8849f0e8c16584b1049e235c0b78bf91b4d38f671e82a0993332644be4ecd99b642425b0c56b108101d661f811f16c2488c106851d001601bc03a44e1987e138419684ea984330840004ec98082101a6eccdd9098a024a763c54d0d4d06be33781ae928725b44c78bd112853a6e10f830927262fb40a78e9a9d872ed44c84cbb80be32ec1394e9b933a391274bc23b04423eda322c24b041219141944e93894e17bc2254d119af23ab40bb8e7087ef0fdc225421f843e34426a2c6f90df635126edcddb09d53a3e71686109ab7159c92b4c219ab63082704c6ff211117d695b8a0a853b0eec472421f843e092c1de8e091d1e22649d8829d1c12087c74788990176030c63283a30496194413991b10aea0c242fa92dd077a0a7c35191b51fde0c3c0fc88390b36381c6e583631a6d372e125910b05ae372c2a083969d1f15d410f829d1cba38226e5c4ef09d2144c64745f5877a092c1d191d919b217d43228e5d1132194405d82731b960b4e10382d30b4a0e5a72ed2dd0496502c3aa4e09843e38248ff829c9c13087c72a829d25ba0ef412583a3061215d47049437236a34549d88e5d05ae166c8898e5783f21a841394e09a3b233646e5c5f51fd251b214ec21f04960e8c1848575053a395c89791b104e6382488a93d71072372c9db8e07184a22c2704c29d043e15d472b824b074609cc1de83090bb639e461282f49b97336447a946c8f6f395c897824b077a4ec406183a304e61d54888849f03f10a7610f83bd04960e8c18485751caa1edc2ed9115053a3a34a1b91b5110634547048bf527623c3432586a3277e372a746d1d919b20c8c72e429d8f6e087c88a8e55061215d43aa871f053a39fea1b91c91a2937761048ddc8f6f) (q (ReplayFast.packedGroup 6 0xa406e8a391476140c2a6856904ce15e45168819103e1fdc42182830022289c16dc63116c90a0e0688c9b146509a63fb925681bb073c2b58029182200241de854d0aea30cc06e824b1032206c85f918d04d20a0c53e8bb514ed0a0e85c8cb90de6073c85f8833275a055c3da824b0486153414882090c1e0d2416d8bb506ee29a431883b9037a1ed43d0828286ef15345da8a4685b71bcc129824b06fa0e2c5268a6f03ce1a6455084930abe077426e840311424b7c2e38ec10dfe3af2141c2bd05b64b6a134ca4f0cc22aa43aa8943057a3ffa0add343093e18a432a8bcb21c64abc0ef80e9179d03760e7856b187d00a660880090052073c06e40298012304401480dda77228ea014c56b182215341f880090ad60ef42ba8819217e42e49fe918d275a20cc65c838b06fa094c0ab82970de600a453f874f10060d9c3e584a709d6147435786ad0c163234134402980120ef440c93fd217242fc419825304a20df412188c905220d7c10482070692206485f93ad02b2056c0ab90b91972432c669856b231a206c3cd87c90a9a121c3a7841b029e2454013802901ba140c1bb40dd8de617842a68a3f115e0a0c53586f501ba19cc1f4873b254218d43cb43778bc212fc3da83b9037a180422a80dd0ce61d8435c86d307360ddc0ed873b0e721e5c24883e707a11b4e44f8737149118065238699152d121e40e876510361ed42a68a71149e238454e850308aa1a6424386d30c021c72464c56b077a092c9fe854d119130fe2a683f0986715ac3d8d3fd0f61304600485750a06304461981cf11160f545194c338a0615342b492fd0af6206c86092c925e630665209115147d3046281854d1822073c2b48579004a206c51690c1222a4bcc5154c11877a092c2ed85031822206440d879b218230649798c33187e187405793030c5230944834c3f94c62f445154c33a22a457c5154c19a7fa28ca608c54d194930069fe928297f3046408d803b01992f1e1258bef2732353c01a8bf497270ef412583a30a7214ec1cb8e8d17ea0b4407481df1a9d1ad633882b30d692e2e5c589d093e719c4576428b875e07fc1454009801227cc4e8400993e600245c5c1cf14612de662f81d103a62772582d0c90f8a4c0a4f9c9f3233e002257bc1cf1451193e3a783a5081e193c13b91c104e527ce0048af7039e140c4f98a3295f327142b589db13aa273436784f506a643e257bc9c5189a274a562c4ff0af127ce2a6898d8ace0cd23a1c5691eb21d0a331c66310b5250e318917889e713cc3584895938e22544e9435186a210c23cec3b72871195e1c28c8287930f244104639a5e6299a313c6850eaa3c721ebc2b707ad170e40d90c125e6445456240098012295c0048a8d042228c2279cc3b12390a0e53b860f14d101d628189c680130a0c03a80bb001215342b4857d1032206c86084f30b86202c28189fe8b87002403a80bb050615a42a6857d1032206c86084f323122982279d0b9256e2c1457c92f307762bdc1af82cb21de2aaa265c0b3144d121628189d2850701d4004828309e215fc40c90b90cae0ac62a6876b110a2582141c2831e061e7465142838a9a15ac3b5857d128644544c640df888a37ea03ac283001201d424282b10c4e44545c5407580120a0c242854d00ea0edc31c86770a06279a03ac57f103242e400482830aea15a41db87490cce132c78180df0a1601d2265c57f103242e4907881b218212142a6911509e5121624284f10a9a15ac2be8819217242fc9d68cb902ae1bcc2758819217e334c068811b187e10f46ef4485899615342b5857d103242e485f8cd3219603442e18b2b090a3bf4a388f028b8715342b5857d103242e465c86f3217e4eb40ab84cb1036183c5bc44cb8ad615342be88190b863b5a141c54d0506132c4fa8569076e15f431c88190cee42e428185f489970a0c26589f3171715340128ab696f343042a68dd293e70a0c265857f103242e42a6920f004a2b4a265c4cb0a9a272401b8a528c4f15fc2a6881b2182374a265c54d0afe206485f8627217217d401b8a768507153414184f113ea15a41db8c770c7215f437986671032132c4f1c4ff0a06278a265d0bf19a64eb40ab84eb241a132a279cac722522bb2141c28309e615fc453c8190cc742e432bd20f146513ce14180090a9a15fc40c881b01de42fc31390c1153a44a453442838afe206c86080090a9a0a0c1af8dd2850728a42bf881b218220641dd80090a9a43bc1658dd281cb0e7451540df9dae3c241408eca813f18b431889f280e72de46d040098506002403989f50a9a0edc31c86770ad215f440c874f013e2b72004c07300121d3c2bf88192172483c519809f8b863b92004c073050615fc40d879b103242e43a783a50a9a15a432b849d0abe44ec52c89c90c52115498192a10062229c51481bd077232e46558f2901ca1ae404f80df02b20022243c57f10321fdc85c8569090e06f41dc90cb19723ca407286730d72056427946578aea195a039c2830a9a2e2c4fa83b70c7201cc33b85010cc527d628184ff13e92e2e2a68b2f14be15fc40c90b9167f28a48648a58965f15fc40c90b9167d0ac628189dc80131d74004428385062cbc05d854d0ad215f440f8779056227245bc895725f628f2158c54d0ad215f440c90b90176032c907896116de291c1588db496f3) (ReplayFast.packedGroup 6 0x23ac4fc43338ea615cc8c9858f0a1e1fdc8f484f323a20e84332833313b50f1ea2b91fd12390cce45a89d485b724e408e409f93b227444eb8647013e28543f8824b07461b1c199831119760b6c314862d21ea28744f68a1f015e43243e2846485b71d6418887f10bb60d24125927d077a0e8c5e583c7072e0b6c333866d07be279c50b83230ae2180c36786d285b70f1c2aa831114120b6c88889e90fca47ec30186cf20f10cce363824b0bb60ef41d185730a1e246c29685310a660e5c19983df2222444c6f885a721ea241c13980bd03f10cce19183330d8613a216dd0cb127621ac464879b1106274a04fca15013e1b1c1e38a011bee216c85c82db13890f1e31d8a1d13da287c22a90c90772154443583c70f36220e0688882942b15cc505c55b0ea2163245ac6cf1169282682483e313a928061cf89c691930da446447f1938a1a641dc87f1139127961ce89ca9273529405080f492570f8c6dd472d90b642e439648eb88aa19dc82783c707c603844f448e18ae647a23e9c5710fa5236e33689d2919348544e948839106119a3f8c7f113a523168c2894e88cb154422a8464913f0af491748638cde1fc622a87f08fa719dc07087d286270c4c476428986a607fc2188c7103860a223f8c0e1078d1dbe43787a710da1efc63946478c8e275c431876f0ea649f214ece5104960ef41d18bc7053a2cd49d888eb0cfa31b23b7c75327da0eec3f889dd13ce278433b86f71e3a1dbc786486393ae191c4e889c510c61f043a991d107420df41de89db1396155460048638ea6271c4e482af1dc913ce27988630d5a17a49f9861490c730ec61147f7a8c216d435847f1939208444e9473ba3b24ec4a1b8d148d871b0c6fc464793ae191c4ec87c10ea21cea3e0c75124491ef678690eb1e261c1478c449989ce13ac24c910b27051eee76b8f050d263c1a3aec3ab0eb91ec68229069085635c23cad163061a516a3aed397196d1cee34286991e391ce66b18cad177517ce2f9920d054d1cde22885ed08911b4e6788a0a8c8f27444ec89db0c8e198431686d3138d1cb690789d28da70af476e46b9927a02cc4e346998cde38d232ac2b711b5191e4e889d9138a276c32389c908fe274a323c9c504960ef43168bcb07464db49fe885b27ea272c1e992af139a37e449c463ba98a28921a8c3510f820a2a31cc55f0dca4eca31ac5030ecd180612880268bab010ca5445a186be208a26ec5a12631106e128841a85930b243ca44cb877623ac360437786ee207a261c6091edd127e3368d0e880701ec15d8b3284cf09445fc4009801200a45c54009801200a44e84009801200a413342f7857a5062133ca310a0615fc40c90b9151a432454941db8f7a206a0e2d41b1e81002601489d10052002426583bd171615a40ed871f074a200c133854904f22df451886290c76191c2818bd1179615fc53a8bf510320e2c85f81c484cf00a45c585690afa206485f84dd0052002426583bd171615a42be881b0f6a206485c90bf03b60e94401826702be28c49fe883304a6100c5228a670d322a3a0edc56928d6431440c90bf09ba15a4862881b2182206485c90bf077a51ac133868b04fa130c17b8a31037a0ee49fe93ad19a6432c65c824302b219d433984830ec22a5435c839f0e5a001c31981db0f2a480c3ae4267877a092c9dc946b218a20649fe849f04cd170e1cf889a89971d3c01484cb171600a44f283b90ad628546af857d18ee206c37b90c114124bcc88a8a0089971d3c01484cb039e517457285690a06099c2e1857885ef2e14570892b1632153c17b86ee899700a42b4874f28d615f440c90bf09961376133918d14e9099e1338ad0899715a43a7946b0afa206c86091150c722a52261c81b2182206458e8aad25e60a441af8b06893f457c5184491816636621f8c62307e2116a1f3c35b07362eca06ec57527f500a601489c501ba0f9c9474463974230521f3c46301ba00241f380290aea2764248888b13b218c41dc89d308aa19b458283c7015e034408c449193a60ee41d2909d06921154864866d10da0f1c3df80d10386336400881fd174a2732231c00907ce03740148462891b0af40f38f3888c7276c4ec85750eaa474493e83a111161e8c4e543e781ba4a3c00493b907ce0374014856b0aea222c4ed92c90c6e274c42d886321721eec8d39303139a02bc08e9115105a52f44e543e780124ee40148009049615341de83a324fa176c4e989db08aa0f9c4e583d30c3a2be44e680af09264adc012886b09e21e6c231930307c218a48598907238214cc26143e78ad606f42ba92f3021a216c43289cd21721dfc3e48b93219632e424685790cce1bcc27887f107bd0f662e885d52455037601480dd07ce206485c89d905b743244e940dd801200a49dc856b01ba202c4ed40dd938e0ef42b5824b0f6100a606e928f07b2037405d802909220b6c0658a390996365c15f8a2685b7124440f88430052037405d897b05b625aa248c4911032037405d90bf224a032c5b78d988923206485c802901ba259c243d0c912c110ce85c90bf275a20cc0ab935088370efc8df41c58e9e0ef421984030cfa1bec1a382a702ae0712201c74f0f9610cc104836687e3094c15243e981ce03a401342d3806a0b4a1f3c56b199d0f46462857a86ef210c5b24283a5fa2b5206ecc110012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190e1898657157507160e28b70894321bc3d3886d0f7e19520e2cad7190a2cb2096c19d0756027c41481c5017a04b4250824b077a09cc0fc84d38b2e444498c426b8772218a096c19d016e0eac414871f0c5209ac5e585c1077a238c46880e90222077c0968d930252190c0da851309a6178c30b937920f517062e0865715ae2ba45658abb0ada509232bc6b72196181494f464f8abe1d720e2c19d0756027c4149399038a193a189c6b70625193e04f84a1833a0eac41484a10b832bcc5a48b7117ee2d6a250ca5d0d6e06741d5882906270c4c35b88b888bf21bc4218bc486a3024408e431395ae117c15bc2b70edd0b5e3a7809d0527195c32741c584960ef468a88e3001e246416b911307bd06760ce840d0389091e1dc82450cee038439e8313052506760ce8a4a833f1d3c968419d848e07143e5874f25a2057c1999395146e2a4453d8a9f0dee0674912835114ba19dc607419d89fa057c53d86f702ba0d541dc8571275a06743c587910f0a1efc3b2819f063e2a6463a822909421c62144c86f0f4e21b43df83b1055e0a22145d0cf0515091e5368247038a1d3c1d291d1105217023b6c5f322c51d060739306867b0dec19e42d185a204fc94646979f2246e480345c194f628dc5fb8a5c8a4f32542cf4247838a091c558852716262c2c2068333111635aa123c5c1038a10341d2874f14da0ecc199839b23a21bdc52e8245048e28da2e0ca7b0a4f224c0e244c78b3e1702184c3bd27d50b962698c94838b0714552426386e62bca123c2c7037a1d0445441c594960af40e283a504c620a491292dd048e19b45ab8b6b03ce1bdc172830921ce4b3479f430996ae181415e91271fe645b4318891f17050b960f382bd25be449c79f85eb1829091e15e81c5074a098c41492dd048e0b9430b90e7102202442198f3b1ffa3544318821b16a23e2ca57891e85cb181415e8ff52222444c0fa910b224e3fe437b8b4a848f181415e8629048e1a5c5a58b57259620f2146c6c9123d09268f5882d0225091e96f8433101e449a0e2c263074a07141b28e91078a0e0c2638247165a510c30283530dee3f0c7e59479242d091e13181c51d220acc14641c584c6091c1b184c704c6091c1b18349074a0924594839b03ce510c3028abb05ca0f040e242e5965a1bdc1728b288493098c123836305660c241248b4a8613098c1238363074a1a1435b843322da4b7c48f8308848f098c1d28829048e131e58082b7098d091e1238b290a4e079ca21876c848f0acc337879d048d1d8630283590ec11e761ac81e70edb18143b044c79602092458942e5858e06f42b88cf119721f3436486d510d6090c5a187b51b5a14342af84c705c9197e04885190375149e594834f1659132e5d0880684c7098c1d285270eda427491291150692222c32f85610c0a0af43ce8a7b0dee132c3d0891f249e3f8a3d0c653242e3f8a265ca7b0dee3fe4265891f0d924d7c67844cba642132c7fa479d857a18144f58a0d077215c437b8cf10e8e1b244379497108618a434b866d1431197e4458a9114f618c430282bd0dee197c23192cd2101197e7f98ff91742197c37e476d8a4e1db444582bd05191db688a82628b5f0d7c16594790c224ca42f585ae84c7149c131888a8da7167c08c42638a4e098c5368561074a4b4c36991271022132c21946d3a24e286433688110865091e1238b4a8d870d3436942678d6e099a131c52704c6222a134c4fd11d1098e29389d704c629b42658267946e0ee48658a7b274a21b2131c52704c6275c1d2871f057a2a44318860504ce034413484cb8cda303c5744269910e1a5c574883d0ada09a2133cbcb04ce132a184c2b3190229ec22f886b10de1e744218b5106122d5a131c6c315622b2c55d8ae307360acc12286310cde079c13187a1107e2222361c6c316362c041da8863163d1b0e52e82b30d8510ce15e84328d730acc76f45279496149c3b686b925ba2aec33782b325ba4d82293c76d0d724b74293476d94da0af430282f721ce3b6a3b0cfc321ce3cc235cca4b146e1ae44eb8bd114f51b4e1ad8b4a8d73445435c46c394ba2a44337860528891ae653689d7074a1ae42af92d305ed1ae60a793f7057a38ea35bc66f167919c61b5876c86a329ec52e815d06a1191e37293928c77094c88d45c188f611f41fe8459004d149e52e87a9153110e63298526868f10e41a345a781224602245c38b059e2f3a233c0b703be319404281b88867079c79d436d802203449088a98851b297453d82498cde091e3b7845e8407218c54c4201916610ca091ce8f0c2d00c615b867108aa18b42aa81bd0ade0ed492b848b0ff21ffc1b6824704921e6c86087610f221eac23392a1245a072c14680310b821adc0918201040624ba27bd2f922e113ce0428026827b04f40a180268667191c4eb809f13a213cc49e85a713b61d4c8c989d50d9e0ccc8e8927d074213da199c4f3127a169c4ed87532326275436780f1066612ac1d189271c621f5470083850cca0bec085827113f633d22d3d3b9248e0cca27bc0cb0d7224d2279c9d1118a28544ed893d138a18b41dc89d310aa04243f64285869e0a12255cbe113ee03644ee4465877213da199c8951391027e4eb8647013e1d4c2c7850f062227443a985732326163c28787f723d20ccc493927d075a276c1e384ab142e) (ReplayFast.packedGroup 6 0xd9441e46b5a2122082353ca310d4e103451d83650d6a124c2ae850d028e339486d81b7098a05a404b46b59466528c3d446a78176220c35344f3811613ca353ca390d6a289a313c6a70c4e067c45988a78ad2229c2be483d8a26240a313c575107a1c944778626907b15d441e8af513e6189a41ec85910c60d941d0883d09e20f141d6890311be2b72481c79101220d4408d887d802606e241ec85910c62cba3fdc57b103242e43ce46a794621a9c3fd84ff09ea21f46728add0b2a25ca3fdc83d081a22cc05d8569120615ec1cf881b1082430443e94ab092614340a387fa907b103451d46a78ad202ec3538859116624e441e46a790c624dc35384f515dd24e6481890103aa25ea49bc1af147120f63538af48f9718e43e5893500121034459883c926b0024278945507f6278a497d3930621247688a8ada8f5315a43d4490392d6165455747cb8f9622cc51989c50a06263235aca3b0d6a28ca3e5c90300121f2c5a68a26920728e42b487cb272e18a46f047cba8aa15a451987cb146924062ca8a3291df19dc3378aea91d70844546488390b2220a123c1bd241e21ac43788710f4e1e3c12348e984222872464c0e101ae26ea462c4ff16f522e62a58211152d22d61c28379248202ea3aec0c106a21d72459c54f147522a634485e90d61225612688898232492c08e4883946a15a42a584f5066a28ca43ecc8712ed218e2a58a3490ab1f2496b483f9526313454d483d931a28ca018c0e100611f5e28184f513b22164550465f8a962a82326ccc910b2121231cc14b14a116be5878a588297052c2d7864d06ca0e842a78639145220a452992a710da1d941a9878714b6051c32f947d00491e1e27a86cf256919360a58365074216bc2a78a290ad619343eb8147100a43ec1c183ad06060c1c0f786c910ae143423381b7106e055c3148787038d20161b28147074243ec1c1850d0ff34dac86d47d78742153c4148ccc8d6715d4359464d8176052c2d78a3d14521f5c514856b0a9e255c4058a570c9a15ec672947c8c9b0e842a78819103642fc86094ab0d921934529937b14b11f5e2b587d715fe25fc27a884106d2209457e47d78ad60e7c4208a5a8f23144c18245af829629840cf85ae8c7328a40e889568b5f1f5c514863914be0e843c88a5311de16bc52d8605077615ac1b2816b17d6183ca4786f31d5e32e4289887106221f248c3479186ca15d43c8893719691e463c880248faf0d94514856b0ff23a4459892b70dee21c48f887c902ae1f5c9be8b468ff31fe40cf84f510b22d143c88bb516751fe60cf88590f220e8441490fb075a4bf4627917e8f23152c52d463990b213d452d43c9881a00220a5ca510296272457b8009081a28a41e48a6107760b2c1af8bf10ddd052e4e48af7029615d451486390eaa057c1e446398a06002431c8b4d0cb201742d8935905da0e1417d8791079118e63fc83c905960d7c31c47f98a060f241dd82cb06be1e462b58a5b17e224c21e4cbd114a5052e00489c9029628a45bc83c90dde20640778b790792140c2a78037131e2c3c59543c98a0610344cb83b9104a2d020a5cb790012052c05d87910ad60f244fe89ef03aa27fa3c8cabf13ba2af43fc8aaa829728a40a587910c8e27d23c8c56b139220143c8414b8ad62724402814b14b520161dc856b103242fc85c887d0e8e4eb437981570c1e294a1fdc55d07e6124c9c992f507f61b7c12b89028793140c5308a5f079228f23ffc5a327911fe628183c88fe316fc4168d368fdb430431491a48edf0acc3b747c78f921f1c85b85788f3b483c3ce47a98f52483a3e5c54b06691eae1aa92b48f53153c7ac47a1a34e29da3cec5ab15351e462bf857903a60faa3b9c56715891dbe2b4866f0c6248ba3aec0c10ca2253412d47198a064792190c5610dca4e5c2498321228d1b0e2a78a708a0314042bf46b781821944480825a8d530ed494046578aba2d7a32ac50d1811032604581ab0191190e96f90e70d51170612287d289470e74593422982c64fba10ec21d1a663ddc1148f2a881f0c4c6b742d788965244402421d85ae087411a8d4285af3ed410d8d82844b0b5c1128227047a3502112cfb3044a35fa1b6cc29174608d460d43139a621ec216bd0311aba08a47cb42939c8238cc0c28cf884cf35c4a3184231ad1098e0068cca833b02340438026825b16c41c283ab0789027e0ce812d013d080e05e9144813f027c0ce83ab0e3e080c12593a7077a056a101c203033a0b5c552831314b9080e88a809e80231c7c008877301d218f204fca6d04ce080c0ce93b9013e1b0c53d8a91058e0ecc37b826306e62ba4887921110da03443df929d19b1099e10193b9152206745528a3707720db2101c20304ce29b43a7819d081e30c404f817327c2053c361809f033a30c49fb8a7b0dee0a4c72f426794da080c04f82671549080e0ce83bb04061d3c9f6420394ba2a441db8202894318a43274203954a080c51b409f833a0b5c04f41c5810a144c62b409f813e0674096c659018209d402e8837079a047204fc19d0756027c414812d24fa0f2c04e838506ca501c2e0412d833a0eac04f8829025a4b741b290fb07060e141d68cb50d0a190c8598eb9038a195437b86b70e8a21b43b286f706a61814250925f20221c6c2518b428c8718a4321865595e62e3c5a48c4b170d)) (q (ReplayFast.packedGroup 6 0x8414442e5854e17f406893668417104c08d811d089e112c10580e90b3e11ac17285fc838f15a443181c712620a2417884a708062ec41cb8439852a0082201d2fd15b1082e105811b07ee0a54645839687b70bc417ec29f052e3fac08d42f19d663d9c1504283935228ca0e3c863050503e62cb8599087103162c0867e805b3c3c01685750eaa191c04d86171a323b5c11d8f04805b0b6401483bd07420f2c01682d900520ef488a80c50b260a7c03587190aea1d542b080d1276244cc2bf8819103e0a2485c884308fa18a417881c701f10bc62bf881927fa218c354857f103e1de4201859d15650316016943721ae37ea016c2d900520ef41d083cb222a00b438c857f10320a2485c80f907b603146ea40f9927e43244a740c581b2276441389e0805b15d43aa85df05b200a41de83a105e2247c31486530916478c5e5835f072e0b6401482510aea1d5448f86530e3200b40fb80c5061605349e080f90ad20fac2bd86a9051100b62ba8755123e478c32982d90052002c8fb85f505fa0a9c994802d094e13ac1fb851c85fb15d43aa891f0ca60b64353802885e344542ba87550dba1b8c39885df05b200a41de83a10c9a0bf417882fb0e321a4c94986b30956125c42e8eb3052e082c7f4836d072d1ace38c857500164dd445087570d4e270c153851d265217ec1fb46a9a91200dc5da89a68d4f217414b8e3c8d2747dc9c0884504a2031407c825f07d61a9c4b5464d8aea0b6401483bd0d81125e8de82a7041622820a0c4970281189e6b18739195a23dc64f46018a5a4a922fac03f21a1170e9c58e9728463fea2bbc6e705e22052255c60126e9119e032809288bf3f9c22f868f0d22423222fd0970d26423a22ed1110fc90f6e16089d88563376c2734289903242e45b4854b0aed071e3e189d8835f092c1d39168825b12ac7b540ef8a9e276a014c63901de11740148365035e071c096856b033e3a4462687a1153a29dc43686f70f7e1d941a981ff0f0e0c7c1ed8a96825b18e4096856908ba00a41b2854d146630e419a8a3509fe051c3c88310825b04b431c41c7838e117441f82658cde117c2d5424fa56e1bdc14441c7838e11743598028838f11740148365074221641e283ad0ad223bc147886f10e2210c3e492d7178a2bba0d7c0ef08ba00a41b288570a9a0e8431c81af049e15ac1da8265033e3a441e2888107060ac42e1850d028e436c3c881b7060e022c0ab86c908ce071c79488370f121fb446245c38a9a22042bbca7719924bf21edc50d028e40ba158c45d00520d941d083c507063a440cf854d0ff20ac452083db14910ac62a68881048a2a74964839f0c6e216c18a85bd09ea29e2132c6390562093e2a688a6848f289c51d8a350b8628b2096c247017604b2123c45d033e00a20d7c639035e03bc22e802906ca15d45bb854d1d8e0ed43eb8f2929624bf40ab86f30c1e29f20d7c0ef08ba00a41b286390aea2ddc22e80290a9a0e8442c88291d8e2bbc1ed8ad8825b254c5138265147503be31c862701de0d940d781d1025a091c4af819f28d63a4453a92a710e21e3c3e48a8d0ee61aa418881570b4d091e20681d106ca0e841238e9121f620f41c1838524821fe46629467131a291c54e8a770b862a5a123c40d074202ec4aa8969073e25841238c6e825b0d942b58575025a2a4c86688710f922ddc42c92d7151d04b6359824f06ca15ac42c8577025a292461c8a468aef21643ce886f0f4e15dc54d8aa10fae152c4c6457790ae277c0688484849f074405d896712aa0acc12287d312c106be07786390c4e06bc12788eb21f60e0c1b2819f10ae0ed41d0883d116a1fe4a33848501a23314970448582360464042859e849f03bc31c86270ad633f49a2878f10e2483c65c87a10de615da0d7c0ef0c4e18e435981af0407084454d41af90b222e40d78881199103be31386390f5203bc0e780090406103488a89db139a153c953886b10da21c486087650f92093c4ea82ed85da0c443b989d285db124c1f9850b0c56349c12d8a00849f0d4c3c34203990a1dc2077c6390c4e00243d48203081a0bb41da856b049e23a42a792e10af603840778818849f0ed42b588830a9e4b842bd803701c2093c40c40efa17203bc2fa424f81de29da101c6390406093c176c2110909093e2a783b50ad64b842bd80e1103242e407787fa84070024326820312062d3446f42038c9a1f2c0708a9d001203049cc83b50ad61c7c02e8b4d0cb216c444686e305da22e49ac8203070a15ec79482fb1032055c85c9293049e1fee2fa8037219a2db2326c7cb01c21fec32689028ff71f2c0708a9d0ad61fec9cb8629148e378454d47fb8ad622e43fd49038a0623a246fc21118f51f2e2b583b503921e3c438879c8f53002431c80bb0f5210343e581cf03a225044a8839f1296091c88a89448f9718e467e8009081a1f2c2a7888384222a723e5c56b268a42fc40c944f216212123d4c0bb0f52073c0e8894f12820acc12287d312951ea607886851e12375c07080d7043d1a9e4a080371301189e31c87cb0c4e1a9c518836507421ea40cf9115078a20f41c18385062249043fc88b311be220a3fcc50d028e1fe246fc8df155e2b4c2e18ae69107237c576428b876e0a2c14747a986ca15d45bb885910c61ea4188888315d6237e27f898c910715a427f801a8f53) (ReplayFast.packedGroup 6 0x256200dc01b09e20b2424780911df60474182836301ba47ac69f448f998a006a182c09110fa0c1216dc09105b63bea179c311283d056e3368a6881bb01ac0ad401b80360bcc1b1816b077620a42d3837b07320d0437980dd091e160446092f28b032a2c65c83590c1250ca247c01b05e60eec0b583630b4e20a41cc837b06821bcc06e82c914e20f5653588c12405037616480dd14760d6448640dd959e2b2456185810d9e21843b280dc85e7006c247837705e6043453a83d514ed0bce00d848f06ee0b2433294410bbe1b4430982f28bbf0bb40b286d125e621843d782e78736079c1ac92eb05ce04c41629292891f006c1648a71073e29ac44d8a6286ef2a8c62a8a7e80370b241d2801b081a4ee43a78829283609e40ff882f05e7294c62a8a5a849f31444178ab683ff18e40ff8a63049e4bf20ffcac10dee07fc15786968037123c00d82c915421b546288a7d06c605ac2d38a890c2e079c1ac86091e8e45b4819401b86ee15ac00d854d0559006e24783a50592006c547856105e629e41b1816b0b4e4b4c30b8c2e85e70d3c17942e58c0a1c6a00dc3a50592152c2ef836302d642742d3801b0c2e295c1728a550ac2180c1ac92d48bbf1b5462882c914ea15841d292d303ce0af48938f350a26185a247c2c914de29ac1d2854b091e1934531448f8dee177a1bbc3a506ee218c1b1909d145228e400dc56900350dde1648863091e194c5778ad50dee0dda329cc551459123e1d28acd0c9a123c560464d8ad20d8c84e801b0c71123e37b848e8c8f0d643028d3d0b550dde1bb8ae68bbf0ddc534448f86ee2b1a099c6d5091e04cc67645cf8b9e1baa16bc2d70d5517262b581d103aa1dac2dd434b8736079c1a545c5845e08b46b8437585760dd22cec6d512090f6e1dc80d922f642c44128ceb0f1a148c27886f30ed20f6a2c9c35905cd0dd61ac83748b03480c567434b8696501226ac3b911fd0b4630386b482c7058c16844c98a9a2c3a255cbb51309125e1088a82891723ac52b433589fe0cd2244c4ff14c9100e0e08402890b0ca454d445781220fcc9ce8449082a09fa21cc2c91455106e534910f14dd0fe63048a2e809f0fe4264916d009d100e2ae854708b2195a1fec02512b5008e28c802287f7509452b43f7869e0b1c46e421f843e19dc336899487b731a424443d186b2497a1d4c96914c2314c54e43778cda1d0a190cc4712d10c0ea128a7685cb079c51e42c9800e0a24164857511160c0c17280ef039e22ca172c2d9005244549cb93b90c520b945168a39256e219c5b243038a96218c0e789d4851b1c74314828c85fb024408d811d01d2039c0ad80cd008a34fa016c0ad00590a2614482c9222a28b417e893500490bf616c82c900520e8484e857523a21d541a49115051228e4516800905e6515432389e285e74adc43687650c0a1bdc38d428b8aea1d5457a90c70cde0a2c56d42f1909e52aa176c0ad090a03a42cf92bb004d0a261d08289000e073c2b582d90aea0b2401489db251e222c8e8911514021d544e6889b234e2754435887121821f2496482ed13a10bbe16c80288513001c14482c905cb0b6401493b9039e1dc415e86050482274a166d11512b50b261b282d9274e00a2120c66d04810ab631883770af10a2600381cf138e0ea416c8365213a00a2003c2d9000e00a201bd0b9256e00da143cbb512c10a0e5878a9a827b04f4181425d89ea2922003d2dd000d082e06c8caa82b7129c02985ef089d037e25380df00a5052616582f3027a070420d40dd8c121c4a003c00705b200a40a483a704960374920800881bb001c0a482d9005203749d383bd074e092c38f815a829302ec0034021a2fe31e497082ad1e51001e0048021000e052427f820b09e20fec4e7420b8e3205260a48021081a001c10580ef06be0b64014856b07a1082e20680ef25fa27320a4c007138900de4c08b0f1621001e281911505b200a41de8149041615ac2a7857b103242e465c90cb1036430401b86f514ee2904339839f050e1b3485c90bf037a0ee49fe93ad219632e412181590bc207641648006841744540a4854f03c721ec5164149a22a0524010840d17a229fa0a4c021081a22cc28192fd1239045e1418a3a804300240108f0e81f31cdc22886110b92171c99340b9815a067408b80e911fa009a010d115004102b612880e708b202e4056402d833a046c08e80e90b3d008616c80290aea177c010802d0eaa0e841de93a7272e1b8432386290c2e2f2c07c87f503c605249328251004e03a408d8b9b05e1078e32386e50aba17148a383fd1062353408e830f013103e69cb86291796191c8fb885101f24554074811a81f31b94249832109aa0bba010d115005a008450784f10aea177c16c80290eaa0e841de80f918f6078c253932905fa344c22784470e82019416e84391251078e63d82d9005251541788811054e034485e8dc2838f129c7f480df8bf213aa010c5750bbe1d5407c85750042147430b8ed91e220bc411d822f1a36242475d402181f2008499480df1e05008601682d9005203e488a83bd07420f6c3a0802107160b3446691bd033a104c07483f71259008616c8029005a03e41ed84570ac2071c01080e303c6097437993e902363fa4153402187b6071c2b58413041602340438c8b072e0b9414a82890a96008454b42898af6))) (q (q (ReplayFast.packedGroup 6 0x34c2a7872502c2045c2b582c900f215f440d90c12252193203cc1d100f2123a087d12912b1034e0998161021e2574545840d15021534069410f8592045c0b08133047e043c5388969197e15fc0f3881f0f3e0dd2087c13302c20b24206816304821224533807f057602cc08742418036157c1d2874f08221b2427f857f05e620720b1c2c902c6256211fc1d10c260fac1d2874f218e13fc1fe41ff847e00020b1c1e702c50586099801b059205841888a6503ce0d640b18a8b0da24bcc430850d0f5e1f9c1a58eb706c629ca0b1c3a50e9e50720b0c4ff02c2058c0ff854f022e15ac72341ff822e006c1648cbf0b021bdc53f83630a1a1f9c1ec416382660b24304816114e2122408b856b2312299c0b1834906c6298c95386f72865058e16494410036045c23a81630c72091415787d314d1058e04e86a3077a4274176837d02c64dca0b0c13300360b241d2874f081a157c9dc882928361044364816109fe20bc6288a5282c31224533854d03fd04ce00d82c9026614343f341338592006c099816114de29c453282bd05a104ce08b801b05920e942af92d30266058630b850d03ce449c54484ff098504ce5378a650c060af41208a68822f0b2400d824f0a321f9c0998117087228ec4a9810d145a0d6415d81e706c63cc208bc1330036045c2068f2301961d3c21c855f074a0b249698160849f28bc27f82c91456093c4598a3b0da244a443082f38eca04da127c133022e0b241d2874f081a506c0658f2302c3079c6d541338592006c0998519009f024477d811d060a013c1b180dd1a7d04ce5178133022e006c16483a50e9e10342af93b91052027420887f30d92058427f82db05e62b0a0b0c7b7049e07fa08bca390956058408b44ab895628e2027c1f323d643f402744ab82c2006c16483a50abe4b4c17b8a2a82c3006c21c81610bbe1e8c30983a50592157c1f2d2d329790dde3819080851747ac416811c83eb079c15e8c4882c307d40b0843915ea15d43aa942b021a2b620fac1f502c20b242ba875506ee439c41690e10b8507d6145837d06f2058416485750eaa50ac1bb81f5257a44441524377a87e10e2156c1e7057a3cd2145c161087215d446787a305162afa0b0ca390036157c1d2843905924b4c15683a506ee146412e87b702c20d8c1ecc1e706b23d120b0c56902c10dde30b912684bb024428c825c855b13c427f8311012209748938811099610cc246866d0c622b8212ec6e107e61cdc308845082c300941568ad08037006c524825d02c2006c1648a3f149e48f442d90b9254e32e452086f305230d8c1dd882902d64f8a12ec291074a09743a790c7277205842b5801b147a5094520429180360a0a12ec01b05060a440b0856b003609744928a4e8523006c1418a4d074a006c12e86d518a229041b1909d0c8e28f2141c2c9147d091e88085aa83d742e48648a4683d312ac4c441d983a225520b0c01b144d04de1ac945281630aec75a4039857a1814120401b80720b2451a801b03a202c409b946714d62a8c4908a9680e7519c0394137881a09e43a783a503a20ee463b86f7218e29e2058c039146a006c0e880731966197a039cb0f152d006e00d8963007301cc01c801b016205841cd81d903d215ac09b41e98dae144c16486652946091c1b183592059076600d803900e6058428982c90cca184c49941618592123c0b0839f16c228aa0b0c2c914e102c601c851300e60b24332801b12d202c436b923d10b642e44a984f5064232e41b1816b0de606e4766848109d502c64b7856b016104de0e8884081ab23bc55c40b1891e23e44d04073826e006c06a80b109ea074420680cb0e9e152ca2793b900e6295a058c01b026e13d405840d5803600e409b840d01961d3c06a8d2909ea144c6e44137826e152c0b0828314710586164801b03b213d436a856902c10766247854b145615ac353857c826f006c4b3801b01aa04dc1648caf09ea15ac0b0c3590c0a1c7442a8852826f0b244ac40d58036254a01cc4f50072035418892e9145e15ac4208a8a81ab035401c854b026615ac0e88b370af2206409b892514c20ddc1b18290826f0b2447c8a7082670b2451d8a2b176e28ca06ac03900362574164895912d201e65db89608073152c00d803912ba01e4069ca2f2772194a03cc2c914ca2574188854b145e2a2436a856b0af2206c25f81330ad615e440d87b5103242e485f8653077a22f41cd8cd31972432c01280d301aa178437a866914e607ac1b190ef058a164a01cc3a5003601e43a7840d019604dc0b081e90a9615ac2bc881b097e206485f881f03a206f400d8173059200e40ec41e99a5224ac51841d9891e4bf48638a6282c310343a78cf7209d04de206874f07b20fba058c2c912b21d3c1d28caf18a2256c1b1941b03ce0d647a740798d26152c0b982c90d2e06f42b581d10af2206440d881f217e12fc354803987360ee466993ad03b2034c06a8133004a05843c0875b03d204dc03c83e5016200e2354c56b0af21a9e40c90b90772106a34bca2b0a9628e42b486030d2e15e2349c01b0592152c2b486a70af620743b2895912ce180c34946a78ad2123c2ef92d70c061a5e40e87650d270d645f446538ed62952326ca7112b222bc2e48a2a8c2728ec0e889688bbf28e40e88966891f123c51545a7a1fa20b40dd448f83a2) (ReplayFast.packedGroup 6 0x440868a60826728ec2b59424822b043c00885750c7204cc08a856b0eaa02741b28a710c5a10d2099c10f0c72004400d85750eaa09fc04e80c106ca0d445388a6909120f5a08ac10f05de28aa087c57500360e8c467801180361904087811514fa1bdc1d992b71e1a21b443887bf0f1e28e4669801101a20b1c1a7831b03fa336452f921f111d0456087801b0c8204540998287050615347638cd1298104ce00d811504d2043c099863904223b1c5464115821e006c320824b0bb60ef410081150b620d242b583b927fa4db440c81fd199e29d437b92b7058e4982087c01b0c820a4c2b5810f14fa097452f82ef284a29ba12ec64114fa4adc437876910da1efc37b83b10496176c96e85b1069229bc54982c707ee0c6c0e181fd07be199c6ad8a9a821f0abc00d8279052615ac3208283021e09ac181410f8772294c087825c8507006c134856b0c820a0a157c2790c72006c134829304fe09ac014c02914d109fe1778a6684d3030402e865926b209a417d883684f30a4c08a801b049616c4320827f04f20adc157427f84960ef493e92dd0c82157c32786290e622f2c47188d10d8a039c074827f27f10ade2b583b9056e29dc53c83dd221d0ade1dc83f7004a070c9088cc8855f2a3453a866d104e0094302886f09ea210c54784a10d29045600d824b0b624b743208a6314ce1534012848909ea0244535864f0c520454534429394720a1e00d8133040219042b48a2d284a28a2141c3fb14e909a6060805d0cb24d642d88837049b09341e68a051996044a100c13305b2190412585db0b620d2451687b7146215a495b860519e221ac01286c90f3613c4a518b970c9e02bc3149303146504ce3208a2b145a4b7409985ab0cde0ada008ca6f003609a454980110c72221454d40118a9a006c0088a7d040213c497e4201840220642424269874e030432c90f505dd09769088a58849f100c32b414986c20522105c771147107460e8820a84831574263423f98160a4a0f7c35b04d107ae1df924c83d305cc1e441d383a614020ecc4f10625075635b9440835f07bc48c41638d3e174a0b0c0bd035d052e31c8b2882670b640a5411782e6002207cc5710b75034e0e685e680f30eaca04404f8656351201bc52b1aa9008e33686808037008c027801b144e15ac0b08037149e01e407c401b8046013c00d8a2702c2034c2b580f98afa206c86091290505034e0118037149d006e027801b01a6024428c8efb023a0c141b182fd05b5034e01b831100460b2451f8a47176e293a03cc1d9144d00de07c8117074a008c027816100f204cc3a780d3130a260c108832912fe206401b83631005034e1dc816101a504ce1dc816103d2034e1058a4680f303e408b83a50036008c02781610266146403c80d329821bdc4148b1081a715ac011804f02c22ed41088b0301a615f20b0c54d148904ce07c8117004604cc58a8881176a2bec9dc8b168267045c00d84ff0a1a3c0a08bc02301f2291c011804f148a11541648a3f074a313451e93b91052293452084d5021f070c1fb40f98046289a069c81910520802027c023059228fc0698a4f009e4bcc43287c9161a291a027c01b0046034c5278a27059228fc0ec804f14862edc52340d38046291c01180f912aa034c2068a4d01e6289a07cc0d30046006c2068a4d144e013c52184ff0afe07ac40c40d38046006c2068a4d074a289c0ec804f148613fc5238023144e15ac1648a3f219219b443887c7038620a41fb8a4080f34ee416d404f9df60d4405080f88047045c00d82c9009e04cc011854f0ad601e4069880b11861722069c56b1016257a03cc54f0e4a0744247810f06421b4443083630f5e195409892ea8047006c03c80d302660e7c28c854f0c5621943e4885b2172013c01186490e4a045c2b582c90afa0744247832119720d8c1dd86f3272605ac35f83408267013c08b82c902c2058c53886130265058e069804f022e0b240b181d52772122c2a6876b0b5d07563a783a512b233f41cd83bd27d6431c4ad416383a24ee44af8961189a255a0b0c04f01a6045c164840d0c2610345388133873625a454e83a9224a0ef49f590bf14fe20640b1404f803601e428c82c9009d03e628c845681a7045c06980f90a9e04cc4b388d90b9104ce410885b2172121c2b581d103a903e606987250aea1d5400d80790a32045c16480910fce03e4330813314de2a4c4a18bfa826718bc4108f7d10b642e41dc81e7083503e61f980f881a7006c03c8519059215d40698aa90eaa29c43f3943e81a7045c069813302c2259c54984c91535058609980d3022e032c11f816101e61244546423f8266045c06983b90ad607444b0895f0cda18c444f413381a6045c09989670bbe2a6c06c912519d642fc37b881914fa058e0b583da8267034c00d80790a32045c164813302c203cc53487e705ed05861f5828682670744247896121924e749c9886b02621b243da92ea81a70e9400d807901a601e4048801b0a32045c164813314de2a4c54d839b189a297c84e8829069229f40f382c7256e0fdc43581570f6a231a099c117077201e404882c902c218c43b7811514d229648e8828b026504561dc9211160a034408a4161951a20a453a8605057a441a099d12708c61232069c3a504b901e616480d300f20c4453292f310ca1f245868a8280f3)) (q (ReplayFast.packedGroup 6 0xee42b58011004a273407789db0af645fc970839d1032199c0688315048646f201cc0b101aa008401c840d17a229f434d8a76807303540128269002227344e3839b061100860588021017200e2146c0c1225d00e62b480110072094e0398a3a83bb09ac00040b98162035401280110ad2008401c82ed0d360abc0ea810f000201cc135403981de1d9c4ed40218162035401c8021074a103405c81d3804a03541348569144e28e41cd835b146619b42bf88191036207c40e90b90f6a210c3b2874906de0ba45178603051a1a5205cc021016203541d286e1004a15a469c83b90e3e0efc85f90b927fa1d1c419838b0722094c3798209102a077440b40218072009405880d504d210340108a35144e28e409a86d50f71008601280b101aa10341d28011029e158413492d30042152c32f82f71491008648a83b901aa0044012857518f23ca401086f302ae081c2cf80b90a3a4d4a01cc025016203541348011138e274c4e2840d00722762058c2d105fa02c418281c513b625a453f8117256e314443886c90f924e4c0e98a8a816302c4182c54f0ad21d9a058c2d105f60bf44ed81170176293c4b4826b03f602c2181c3a30c8a176a17ec2fd05b6342c05d830503d20c0c53e8a41057e3b5a182c9cd060752d495b42fd804a4ee41818305062628e41dc82fc862715fc40e87650f0a207c421879f0ef2009413e8058860b071418189d9138a03cc4e9430392a600940e2893d022e52dc4aa81e912ce0b441d286e107d6157c1dc802125a64ca489342fd904a2a6a168c56905a2071417e89d5117e2a8a17ec2d128ce07142b4857b103a1e143b189db060625a2168c1c500120b442a583eb13aa10342bf881f103a1de43cf88430f0a1d9418242d18ad200242bd881f103a1de43cf88430f0a1d94168840d05fa0c16012827d060601645504303826a148217ec1c513aa27642b4857b103a1d942ce42d1801210344b3881d0eca0b4217dc02523fe006a174d39d05d24e4a179d1270c2e4e4c285939d0d923a3c098815725d64f149d642d384960efc47282f904960efc472911904120b4c18b827285db01cc54e42b78a9e0e74368872d0e550a3e07b82da838b006c00880ba804b071451481c505de28ac0128073056d02be33b8a32804b0adc1db81c5004a004417680af18060a3a15bc1c5004a076e00889c4838b009415b82f3038a076c31c42f3856e009406a8a61081a0adc1798a5f18062cfa179c2b7038a009215bc21105f6009417782f3056e29a217dc02504220bec54e840d01a90bee108802503a2300c3ce42f38422074600889d2804b00940e88a2885db28ec0f489c483a30094480895280e7153c2b48634804b0bb4039802514c2153c2d7402580e60bbc05d802480e7255c16d82ef05da0742012d1c3217e20643c490c101e2006c176807304220bcc37791c3217e206400d87892182084417981d301ae00942858be485e7280c97988e883a308444dd899b03b6252a039c2ed28ce0bcc0e88b0f00e618e405d801b168213b44e441d185e60bb4a3383b5166e074416d8c7a85e7255c10889b505da084405d82c90036369a176c2ed081a0022176c2ed05e6351c05d82ed1452006c2d588710d1a2712179c56905da25ec4b68cc310e21f2405d801b218a24fa176c2f314be0bb40798a5905e70bb48e1936f0b2a0b6c85f88190afe140c50d42ed85da26541f58ec285db08444dc80bb042219bc34286b913090a4e4be8293157d09fe6ca827e8013002416dc0bb00350abe1578aa885af0b5c4e542d984961cea16bc1cf14550b462ce8962856f076c51942af9472076e0ed86ee8527036c06b8aec851303bc4ed892113a50a1e1b3809c85072584070895680f34fb41c2807884ff23244cb425d84ba276a13cc2450e7909ae52781e714e109a60608659075643d212dc0d51456096c177425d839e28ea12dc289048f030430e420185de272a0e2c011139103560088008819f018c08d40af91de035455e402981820d42012cb3904222dea008c01b00220094057802900360094048811d01822a342b38a570c8209fca128a74805300a400d8011004a02be77d80e90c7a024408e80bd07d2092c06083a30c8247441de80af0d4246c41cb8d930252144c0da40af877a092c1ef9319094e182c16b4029804a3bec06880af0c72228c01440af8036009477d8091023a02dc07a806d191215a42a680bd05b202bc2bc84f1192e34fa057c56900361904067881b0f3602ba067c30314b102be00d80251df6024408e80b701ea02bc06783e1038904ce3149448804b004400d8201026600945418a2f06222a041dc83290a9a206463b915f0dee29ca012c01b00220804099824728fe19049dc8a7528d60092123c01b00220804099854d0036091c320825c848f00449dc854d003613fc012864125ba29fc5db8a62826704cc52b947f151a28c41db898d0cee03843124133826615a400d854d048e153400d864104b6097653b84ff0049096e2a68334848f51f4320802514a50806328875d0182043c8128119023a1164937413394aa2a0c5178311110a2a0208acfeb0225043e328825b03aa030442f4011803619040878a7d00222aa42ba8755013a04341b28a6e821f043c008801b0c8204540998a5314fe091c9794133822a04341008115002204ca100c115021e) (q (ReplayFast.packedGroup 6 0x19b422e909687b70a143a99193050a1d4c52483db077a0f9487d889716ea290c52784f907d90f6e51e83b5050a1d4c52483db138e225c52183f7149e2e0420690a30c5229145208a470ae215441f186f70cee4a843e2874a87ef29241428753112e290c27c83ed06ca1f521f6ca490d9e1c9414286650a22427a1edc2850ea605cc1f68a4f0ae20f6a1f6c8e105090f9614285710ea6464c1f283db149d0f963e0828487b729244e387250d9e48ec1ed43dd8ae61d4c30f43db9482057c51f814f0cca4b9a1ecca4f0c5a2912154c2b705521e8c16843d7821a1e8c0704375850a0c560f380e0862705244114225a1c24b7c873882d04490b762cb938e818b4574062428d948a18bc54a40fd949a250c549406b93162e04189828d0c620c5202dc2dd037e0dfc1de806b07d203a45ee805b078a010c2cf833301861e641af832d06d9030e5ce8bf3174605dc602406b979618a41c881bf06fe0ef407e8e51273209cc06185a5121e01a4035806d06ea2e7c29d85410bd234ac2734375979618a42a2853308ed03f60e080ed05ba2f2c314837f00d60184a4c8bb906ea2e041f580fd179618a48e2898a86eb081460f822118390db660683d70016169216ec3db06c60f641c883bd05ba0a9498c806b094e322c2f785a500b6318402383ed06220db216ec3dd07b60d8c1b283d910563d84612831105ba185c1ba83ed18fa20e462242dd87b20f6c1de837f07960d8c4158f61184a0c441b286a307da0b741f243ed97a606c45cc43dd8a220f721f5c75323a10f965d3883917310f7629d85330b110b7603082dc87b70ef43f743d986fe0ef41e281bf038216cc1b183d907d203a402d85a5008e3034749805287b30d940df81c10b662f8c013806b07af30346748bd5177e2ea41118bac879f35d40be8eaa87930e8c9ab43b78b96174435843b1a8ae47f2064c1a701910eae221804108090c2621483ed101a0c22003c00727ed027e003809e8667001c19943a9800e0f3a1d3c0070fa10de600389b086eb001c2f1434d800e2d621a5c00727290cd60038b2483e3001c0f8432b800e27c2194c00713490c860038aba862b001c4df4313800e26ba184c0070a0d0c160038b2c85fb001c5b342fb800e2d8a179c00716e50bbe0038ade85db001c51b42e9800e2b5a16dc00715950b5e0038b0a85a7001c4cf42d1800e281a164c00716b90ade0038a20855f001c4eb42a9800e288a147c00714210a3600389868513001c58d4285800e292a134c007150d099600388d284bb001c548425b800e2a7a129c00712c909360038a98848f001c5b54243800e270210ac00715d1082e0038b568403146c0dc41e983d208bc11a8bae83d32f041168c7e83c7348c46a8f1483b7028408893f083b318a43258bcb05a5074e45082a883a3171c05a41cf8e421c8c07141c586f220d20acc00714f5045e0038aa6821b001c55240b9a65e1c9a03ac075017103fe0038a5c81f3001c52e8a7b154e0a1453640ef8ab240fa070c00714d903560ef811c817702ec56486cf159d02ee3688af08173354c6fe80ff020102c60588ecd19b640cc38490a481631b243e78cdb21261c3c81a4079881e07644d587b080eb042c0818cf280e71a946df405d9d6238a40e18f1680b3001c4c98979225626da01cc6eb0c964efa012c66d0865006e00393488013023c0dc4007800e00240e2801b004a00e416b80d5048e0b2201cc0390ad2153c66e4039938a006c01280d5000e043497986d1139a216c43090b90f5e274c5db90c906221dc4016810f02da0b9c4e3401b8a9e001c00d81cf004a096c003801b15ee001c0e7866325e5009694780068037272415b820080231d3c0124009800e0024147873e8013001c004801112d10026004840d0e9e045c06a893d003600960cf8078801300244b480070023004412e400980120094004800700220354134821505920b5c1d2856107c90096012801105de0354003820b05ae00e42d5886d0eca01640e78a2d069a001c0e786f70a06314438d86c90daa180c4978a3480b30044003820b007216ac43887c910de1e9c33780d50ad227140e884e101c2135410a87c708a6148c06087190ee6463c1884039a33e001a012c00700220bbc06a820b004a085415e803904ca2bda01cc011138a27242e081d0804b0eec1d280c10cb201741e285b1049a4d62004c00705b64a3a003c007001228ac004802500b200e406a8a6900e629c43618011139622bc0878a3f073e0ee40de85690a061bbc44c884118f23ca497085bd103219d433986f502b2120c31987970ebe1dfa02cc00900b229ba039c00900720354039840d14dd01ce0048059807200444e585031456002434d8a68807302ec01c802505b61a2c004827d12b222bc4e58a3f03d229c407c8a2a8073002402c850300710166004895914de009413e857f1032207c40e90b90ef21e7c42187850eca01cc02c89ca80e7002495b82fb14c500e60e289ca804318a41464009801200840e2850305110026010850300420024008871901aa00941348075074a1b84206856113b2274c33692d3086621748934009804a4ee401081c5074a1c6400486e1017601d427887e70a061c644ec82f31389008601c8021016201cc12981da80e703540ed83a5081a078c0e9886280730084058803901722f440398a7e8173) (ReplayFast.packedGroup 6 0x28ac65c886d0eca0d241b1871b139615cc28280210dda2992087c0ad077a2dd400286f3222a0fac1cc8a7114560f54067c6c7015b445407082ed222a02b406786b703aa52f41ed40cf84ba118c9b4885b217200143798cb905d902b6056810f08c502b6231911507ae0f62002c005013e02b408b4005877a2dd4056800515520ef45ba80ad222a249c14581dc800b00141de8b75015a0d8c4ed83bd16ea02b40b69115019e0a2c28786c715460f6453884fd0559033e0b680cf0c7a143c48d8531064a26620b6c0ad222a1b1c1de8b750d16185c3328a71077a2dd43028aa30daa41e2067c0e9019e07d209bc55b013d043e39293fa81cb070402d8bf8815b00141b18349222a02b40878753026604dc0b6802102de03948b58a34804321ac43690c10eca07641ec81eb0da24fd491e919b00422a3a0f5ca6b0c0a13f4367871c83b322dc8cc8a6a82df0ee48878a69152e0e748b5416d93aa27944e2920310b64ac44e941378d8e02b2099c6c714de1b444ec8daf0e4a053c3328aa1083613f49018e7310c216143b2891b026e2a22087c0ad000a0d8c1a49115077e49f41e583d90732043c145813314de272c8b5919314d5043e1df80ad07960df41cc927d07b244540b68a2b02de043c533416f877e18dc2aa893b0cce098415286af0d5a0824611416da22a02b493e828b07b204ce0f387250da20fb47c0410f8ab24b1a056c00506c60d2488a83bf021e0abc070816d27da0f640f383cb06fa05bc0ea8ec505da04cc74a832d27ba02b20b7c3bf049a15b488a80e127da0f640f386d1073a0d2412e932f0c6e4b24397885b06de42e43a48667091105b6087911507ae49f41ec410f8e4a4bb40868005021e055c0fa816d07861c941b18349222a0efc07082ed0da205bc02d80e703d60f6412581d90c3646c41cb41eb855e038436881570e4a04cc66980070f121ed486082e7233644a43148241265d04ce368817503020f9c3d987b50f5e42e4426886121961c748cd8667026505be88a80e106c60abc10383d90492079c6f38dd102ea06046e684bb1bc905b60ab81f5000a445406880e1040e05ba003c14f0cca001c722410f821e0344002911501c205b40fa81eb040f18f474641eb81a244540b7c3d9049252f20b6c3bf065a05bc0b682a319b209443698bf8821f44540f581f501c20bb436888ed0f121ed4860923d233644a412d8629265e043c12082e707b107d60028363222a490c074834683d74454056c0e105da0e7436888ed0f1205bc11b4005a22a0efc00281eb040e027484e85db06f60e641be83a5068246f40ab80d107b207d405680e105da23b43688789046f4304894923d0e524cbc12d862902da0902056c753046e1e8c51580ad14d108de5378a3911da1e24860923d0d8e2a820fac11714e21d4c0fa8aa884531e8c55741f582ce19b40568ab5057a0d647e341679642079c089c2bd0ec102b615590c8800b02740028297077e445484e837b074a0e8c19f834104120a7c12481f5015a08dc089816704520aa415b82c905ae29bc31782bd066a3ad44798678856f0d5c75b81e707b10aa6168832b05ee0ada114c88b05520384a5f82bd0219059e12486a3000219e418a888a8227059c11484f3022508de3a985590236046401d81670132444c8888811018a1bac22080b083eb44541df909d06f60cfc14f83a304920e9424582370ea607d4408823883eb42741bd83a507460efc19f829f046e1d4c88a8249114a03f40fa83d8847312441bb8f3904723dd21bbc23304563fca19acebf1dba08ac7764237a22a0efc84e837b067e0a7c1d18249074a123c19a848b046e0d0424691f90c2e11141bb448d84920cd42468236891f42741d183bf06f60cfc14f86a3091d123624684919f8a40c41178f48891f44541248474891b0004115835d1f8206a41994297877e4a22002c2970009122e35086608913190c0004347877e0d1a059c25301660972243d06120f6107c8264485933a39f2241c6f705f511de05983d885033e6481c82811f910c26252830888c7027c08b445d800251649488d3a84cf099ca31842f084a416222bc52d0a691156363891b080905de7458d1f02ee390a21cd1b321060c4211fcc0b047e10e40bb81911d0d10e668d817b1a0d10d629787e08807266494243e58806057c53e815d021a15cc3638a0b07c9100e0e6896708061d4488a8a7d155215c4363923b154110ce55086cf15510f965508aa909fa0f9220dca6f026a2a82208c6f30161103e2b985110b15100e04f875487fb1d545de4287977a0a1a1fdc04702390fde2b6923a87cb0d541f243d987b2289a1f2c6f707661b3c3d591730ce2212a1ecc3f707ca271c14283fb14920f6c5268751149e1b3c2a983fd14824a9c43590c10e4e2d3c1ec43fd87f629241fb82850ea2293c1f289c707760d8c88a8a3f247a216c85c85730a2205ac65c8c0903721bcc01e822922ed0fee1f289c7250e0a121fbc28507ca4a644e343eda32619921f2c28507ca143c14283db0b1e1d445278285149a15cc36392b31492291427e86cf0c5a17921f2ca4707ca0f6c5268a430c0615c4142866d219221b4437876510861a543148b81149e142452481ef247630621f2c3db14860fb428283e487db15cc14243e5949a290c30182850b164acc5278661148a18b4846909b148e))))) (q (q (q (ReplayFast.packedGroup 6 0x1904345801125ba021410683ad07120e1c1c18365013e09c408c80f5015203540a381ad060201cc43580e3017901ce86080730171038e2088cb881ab034499783070d921c9c42d90bf217202f42b881cb02ae03540db830d0a1a515a06ac30701aa4d042868b7e81ab17f407184950d7a158c2a3856503920c4406d8486817b08549078320806b027c0b1875500660d9496e80bd006a34da05ec03321f60e141d186410d16004496e836502c61a9435181c504e6046c01a80b7188206cc0a3830102b20d4c07f828100e71b3c12d40338c82027c1d18033213a00e434586b700224cbc07c4039813e1d540b14035823a046c05b8c888067027c0b1875502c60f0432083a30d6e05bc125807301aa00d41388273017a192c458916100661d645e1844a8067058c1e0816f04960e8c06a803504e202f43208273013e23d401c86a1121e01cc13e80f704aa364c3458033227e51cc6a4403385861eb43c98bd7290a340c6c180331a5d0356125864102d900d601a816f02c60f0432080d5258a00d412583a3237a4c6402d8597072e06bc0fc40d582de092c320868b00221adc997816307820d241d18cd907be0db40748667072e03540948d93036a13c40cf857107721d2443590c1225203820cfc21505b60ba42b686d121f105be320868b00221adc997809f01f1058e1d191d101fe0e8c8638159013a0d940708bf705d9035e0f882ed02b2038406d83b9058e0d3c65c8ceb10da035c3df80ff06360ef49f581fd07364db41ec4161905208120a5c6df0aed03961d085a0819f1d4c44b40b3819e29ba02cc5110369004602c82af022e0394086814b00220f640cf80b301ee032c3a783a528360aec1ba8da482970434206811681b71bdc0ac401b80360c8406d8214816703dc059411584960ef41d181e504e62fbc1e481632802031c728937503b607a41cb8c9d05c103960728116816711dc059828881cf07c4129405980b20bb2072c09f04a501660b9810d08c6039410280590ae2039c19482d306f221e2073d3b900b210340738d6b0dee052c895820a81cf0bf418290d50f1a1da45c4824680b34ee40f8837900b103961798463048607340f88d6b0591032611a82ea8117047405a808501ca00141de80c9021e022a064c085077a0e2c1be8251078a13cc24d80c8811714442b9808b022a039c22b8c6509cd02d607280b5023a058404c80e50226047405a816106660ef45ba80290ea619840028041007e185c1b383c506fa1fc411c810f26e222946ce835708722a4a0b0c005077a0c3c1be8df2825f17cc02a40e58d8e0ef45ba8113016a19943a9811d000a0d44046811906ce053c1f483c506f60df42878457025e15cc19d82a51022444c88580b0816b047401481130ea60ef45ba92dd016a046407483330cc203942878617013201046ce8a9302c246ca072d1111ece03920b0c3e5147103961ec866103fd02d696e83a100520ef45ba81130ea6047436380050232039407380e9016a02342b984570b1214c4494829902c2139c8aa84e51bde4d8c7b38d4c82c310dc24083330cc23674549846123660f9427e8aee816b115c04c91f70ae630aa014c5db0496044c3a983bd16ea0014269802906ce02d430e8723186e46c2014c161077a001412581130ea6134c1d186c725ba146c1a88091005202f408d8df107d207e406e844905aa09cc2d682a482c3092c00283bd0eb202d496e816102db05b47f5416182261d6405a92dd077a0014125875309a6176c1d186c70236016c64783970d8a05840b781b5066e378a0b7cd930b723d44138416181ce092c2c18585023a151c060862309ba116a05ac3bd000a092c089875309a6176c3638b7506ce4d0c0b0861d029a0fa4060890f1fd64e0419980b50186241a0b6c08b022234520b3d32907bd056e84090870d1e3f8a099c25f07b1044e94c80ac821f45848b140ad800a013e1de8286804b1b4436a8aa2804305f46824005877a02b400285db004a00845ba911505161f543638665009d033e36886d51729013e1ec8433179900160568005077a0cbc06783a3124e446466c911100b6013a067c3d9015a033c087855925c600141938363065e02b40129115077a056c02d816d054a0df409983ca821f008406786d106c60d240568025000a1bcc88a810f1526155417884f10266163a087c021019e1b441a480ad000a1bcc3a9858f09e20bc42a48112819f008488a80ad004a0a2c002833106c60ef45ba81e7021e2aa43a980cf1d8a3a540a781751c99044e97180ac821f0d8c05683bd16ea0ccc1ee8a24804b008405683bd16ea001488a868b021e05bc2ac8113065e0c9c0ad805b02da0f7c1458a4f004a2a72089c0ad021e00841de8b75000a1bcc88a85db02ce43fc436876502260f4436a86c7164505be88a83bd015a2dd4010810f02de176c1ec811384d6044a0b7c10f06c60ccc1a48021077a02b45ba80050de6181451d8573197221b43b2871b03de141455186ed151505b61de85f12222444c96381cf078620520adc2a30c760a9a087c68b000a0ef408783a30496176c14b832f0c7a0a94888804e821f00841ac80050de600840878cb921fe08a2087c6d110da1d9492f4021a22a0ef40568b7514e24454515810f14de181401085db07b218bc15e815b110d008688a810f14de181400286f3015a) (ReplayFast.packedGroup 6 0x2dd487d866501f2176c3ea82b70b4e0b0c777822b1d8103e615a83bd21f60adc0d380f90746092c49380330ae636b40838127036a0cec15041278746092c1de8dad034a511c2749375024e22b402d81ea820f1b1c15a40f9856a1b1c07c81a7056a0ef45ba90fb0cca0b1415b80f71a42040408393551fde367a07cc1a7056a0ef45ba90fb01ee0b2407c86651a4204040838e2b1b3d03e60d281a7056a0ef45ba90fb056e04fc0a28573124637bc4568e25185a03e408042c9856a0ef436382c5834e0ad45ba90fb058202cc3a980cf00fe348a161c2c101650aee06d831d23aa4a9a15bc511056b006c142c2bb05090ab6081810b19dd0aae782825f1de90aa607b8bff1e6e51b214fc29f1a36041c6cd429f8216042467340f98aae124c93d80f90a8d0a7616082b505762c0a14bc4d310224eaa134c35312b5020e2b9808284cf099c134426d9aea41dc127905c84d302046c0422f906220045ed914083f308a438d41b1873e0f620d6cbc90499069e1348281019e022404783650356069c1b181b102e606b42078297052a037c0598665042a37bc09181f904d609b460b822f06123fda0d6c2690c0a0aa40d683630692103c14f86d50362069c134828105520d94207866506c6022406f808f08ae08546b68def087a07e414e41ad84d20a04067836514de181413481ad0ea20d941b18349055229ac5158a7121be298a0d6c1ad04d10aa61408269034e06c40d58296853f29e451a8aa30ae250c214ec26b1fed0a6614c8f011e2208e477c42998532091c12b8ef285333bfc1208ef6852f155c98482958ae610dc22b84e68527094451a428f88ae35b2144d05f209608e4837428184d2069c0d8827f8ae6115c45d821484e70fa436d426b90fe0b7a117c26b1eaa08bc7e9426d9ee23ec410b8fec84d73e847e882171ea509a61b2801b105a00041b2831500360f62039c42b00e5099e303807284bf10b40394257885201ca03fc07f00e5094627c8072849f109c0394249884a01ca123c42300e5090e21080728483107c0394239883a01ca11bc42f00e508a6304807280e3143403842158a22100a035c62900d508361b0831283df10fc0f741d18d3e0742105c5cb075508263e0809e840f001414e420581520fc2101c3bf178d07fe13f8292829b098c00e814c82cb13ec0394071892601c49058165049d07d612980e721f616420f8c15905da038406d837283df0ccc28b85b483d7092c1d183bd072d01f603e807280471814160802283d3097481d824c83cb1aac6ce896683bb474c22a41db82c63d8435741d987d20a9a0c7c1bb031e0cca042c1b5010906b60d8858e826f04dc0d6809e801f003c00b809883ab3c146f58ed6839f02a408c41c98886185a0e2ca5f040628e20d9ce2d25e106be30b8162835b1d44963401d803a005c07a407980f2114403941a189b2058a095c09f0255067e2e891ac800f0d3400340ad8ea602b20b7cdf504ad0206040807282db113c133807282cf0edc202416388962ff4039413d8c4e01ca095c253222a1c94008815902530ecc16086050046093208fc03518a6093208ac3e300e503e60548c3481d3141403940c987660322071c35d22d5035632886b081930d5437b87ab0e2e213428f84ac817b032485380bd215d032606486ff0e164282064d0a90e02425205ec705213d02e64ac847714cd028e23b8a8e810b08fc199407384d201cc545875104d201cc545855b258d01ce1348311145e01cc2848a850aa6028c5398085225229941e9849714a902de2ee87de814709a40398511139e28bc1888bd0810b0c4413480730a22273c5178bd114e6142454286cf09e2218486080850f0a1ebc3b284af0692299432d871d073a03240d04085862209a40398511139e28bc5e88a7307761424542885b218243bc25782c514ca0d6c934407380e602144ae8a2f06222a240798a82810b09a42b9875319522a04039895d04d21d4c51783111506084481d8a5524fa290a039c26900e609a42b992b3150228bc188924510b64b24521802914aa11fc54140739c262a2201cc29b014600e4039811d02ca01bc08d80a1004e2eac0238079065a021413440a3865a0214039803905360cb403781fd02ae0d2412980b717fe319405180a126e246f408f40b784a62ffc5d5804700f20c4417783a705f60ee49d682c7063102162b98457067501ce196806f00e6014a041c45709c901ce01c829b065a01bc0fe93a30bf617e41338157069205c4188812b09ca15942b982ef051e0bec8c6878b0f7e120c18f4039865a01bc0d3826d1e8600e419d85390a7615cc9c3932323ee455c8aa885101060d9c04f801d0b2e0ef41d09343072e3d9c14a8d4d28ae0fcc5fc4039865a01bc0d3812b02e100d607b828500360812019c3a327ae203c2e3816680370e8c414803304a600d400d816307460564302868b05da03841ac875501b632e42b8886d10de33c43b288430daa1c542af825a806b0bb4019801b01c20d640b183a3021a1d3c414811702b2036c65c85710da20e7443594250f6a03fc08a9404803700cc96e82530c8203fc15a80ff02b2006c603824c806700cc87d8035010a00e40e2885703bd00e601a8085006643ec1c18365074600e405b826f027900e60b180390d4a1a84325863f0c5200cc87d8385006a02441d192411976)) (q (ReplayFast.packedGroup 6 0x7d60e581e98a22001a0e5c16b039607a40dc801b03e34a1400341eba02e082c80441e9800e05ac13f41e7933a02ec3678ca6839705ac0e581a71b9d072e0b58363037106f623b8a8c8363081c47841ad835a00046c68c13046a4f2c6d941ad847608841168da31b164f2c6d441958496323c15141778aae142404a41618ab21dda0acc4710a4d052e99c84b081ff03fc6ba414183d6413a095c0e9025904a634c89d8823f047c8218d61049240f208fc11f00e6090c82b411f9ad208e46b74117822e411a07fc0ff2091027603e946d013a352208bd05b048635ca086cea91e0e05f46b941099c3e3c240e18eaa8207402c6ab825f2039040608a904481ff090c82e40fd84be35da073c25f1ae5038e8f9871281c315cc253833b1ad9032636780c881b703f41ec8631051900860bb8021031205d46864021804238da06bc2ab1a31027e09a8a2a806b346c1238d16806341cc82780731af100b62f68794803b3c94200811c803714ac29691cf09c9004600e88d6800f001c0ac835305da001c0ac802d058e0384095811706d615c48d3886b2182480c12d8011040a0abc00d88048023001c0ac801101fe15c48d3886d0f7e036c218402d802203fc018802d022e027c08f8252805b15c40de800702b2004407f83af01b6469c435886d0f7e0c7410282af00360f640d882788023004401a802d10b642e400381592356093201ac011077a001c0ac836906d60e640d883c500360d2415782ed040a0aea008c00702b2004408b809f0252094a016c02d07b2176c1a4801b055e001c0ac80db07660bb410292a70ae221b443887bf0f1e0c7c0e581fd115500b639283bd005a043445b83fd01c100b617683bd000e05640de802d055e43ec07082c7069e1b44894919b0a3e4a9c3e6886b04b24f32016c02d000e07c2016c00702b20d540ae803118b20ef41d093a701b64b248cc92a704ba096c43688710aba1efc3b2878f063e23b40fe80d105460a9c1c883930cfa052c01a802d07e6050201ac0e903f100c6003815901ae03fc176803101c24b745e882ae8063001c0ac803104a6035c07f82ed077a027c08b803503624faa06bc1e705d900d6003815900360abc5e882ec8063035c003c007013e0e940b080071126027c129810d0c0a04ac07082c105da4dbc07f8edb00660f6487394bc800f045c003803101fe00140814031806203dc080819501ce038408b8007021a1b4415c8ee127a24d6a018c03500620f6408b8007021100c608b8007021a0bb413280e304ba00c412640e3806a0e8c0808117000e04341ce80e304b61b4412980c104fa06b448280e9231e116444441ad909a430436880c104fa466c44a86290c5a09dc060825c8213091408682b3022e18bc17683b50696128c3d284e1049904061578117000e043400d83d90c5e04041dd81f507ad040600d83d906c600147488225297a038201ad11501c1001e003803507b244540804035800e001407f911501c21adc9979129035a216a003c2ed0776094c0fa80e1000e095400d8035055e01ec08480ff03cf0844126410987460eec1e2801b26da092c6008203065e0c8c997852917460c0a003c725077607d407086d107b207a41ec83bb03ea0384129828503ce0424000836303f6164400382ae83d307a4129410181c2095414594bc80eb01d408040c989fa0322102c15902ba0bb20f9cefd1dea090478241eb9af2090c83141b589e20b92085c6510ea60304955861e82130004873882d22da284c6a9823d1fed040e1d4825281f30ef412583a323b24ec402d943721ea09c417a927481db36e411c8dc6813b040c67740838106383c70a82411c41020e0418e0d04ae385a041c239048e384200bc2b5056e03dc07c810b0206042400b80ed010602746778107834e00ec9a3409d99c2069c3ed82291b21020e07680f90212040c6c780f90216040c0768cef056a069c15b803b01ee03b4067809d0eea4b3404140ed802e0adc9aa80f9021203dc07894371fde0ef487d8d1503e62ffc0d38001045636da00bc0f7002e041c7f780ed23062ffa076c0f7056a005c08380cf036a03c407683bd014e0a5a0dac0f7056e005c0838fef17fe069c07885db274e169c23a410781f2040c0858cef036a03e408182b7034e07aa04ec2b5013a1d4407c8103056e382c0838e0483d7380c70c87111c3506d615a82b701ee06d401e81790eea0a3a0dac2ad01f1005e07c810302160ad415b8017001606d40f5815306ca1f5404e8751040a185c70593631c09081600b80150b6633ba0f5c0f90206042c0f5806719dd07ae15b82b502d252ea0dac2b5056e0184034806d03720d94a5d9446824f515c05841078d8e4d8a07cc0f9056a0adc1028f0d053a103c0838127036a4ea40f54127856a103c07b8365034e19941618126853b0ad41028f0d01f20adc07b87d50ea60d940d380f10552252492391930cca1c04080420581f20ad48dc82050faa033c0d38def0fd20a82102c0f9056a0adc6f792cd081e1b1c8a182050c320d941e082c31e3d081614e83a301ee43ec1e282c3034e049e078810081f30ad415b83bd21f62dd407c87d5078a0df41bf8381024e155c2b984930a8e08146f792cd1c4a1862102c4930ae6084c03884e9094e08149c041eba1e63bbc3848f12836b3c345a987090e0e3c42093c2b5077a) (q (ReplayFast.packedGroup 6 0x185c87481070532052c041822901da03ec13441a783d209fa0a5c14b205208e4807414b8812090412341499b8a0bb2093c29718ca137c1794097880202260ac81f080c719ac4b34007852e07a400481a703d6018c00385ff024e022404b803f05fa08cc000408983d217fc223829704b6058429882650552069c713902309c619948a181b70bae0a5404485be824f001c0f581e9034e402c3889042811307a40d381b7038e0524995400783d20a5c0f582dd034e0224003843d09ca139c0b582ab2599001e00381e9034e111c09381b709c6389a093c1a71e660a22003c1e9052e096c0b085330a620aa40d38007024e30240fe814b0cca408a0a5c14b05fe0522093c1e905ba03840d38126800f07a404782a9034e001c71381e9052e096c0b093630511001e0f48265034e0a5c12d81610a6205ac6048291000e4cac8118295041a1992003c33d000e083443b8152811307a403181eb05ba0a5c15481a7001207d404b918301c200fc0448481024f000480e82191f55022616e829709ca049c015830080c707ac15481a703d2018ca138067011201940fa822705ee0a640418ea320ca070c149422786060c1412b82271f390c161138fa48607402412b9014860341048328e65094a0d4c53c429585fe1cd20f5c2a9008207ac2ec81dc83d70a5c0f480091222082c0f58f5d1eb60b246d8870b1ebd07ae14b81e9001224441f081a7052a40540f582c91b621c2c80c429584160a5c0f48009122201041808295012e019418142958602082c14b81e90012244414a82dd02d60cec181c2191f4d0c06388829703d20024488820b20ca0b246d8870d20cd0bde27585eb05630a5c158428385060bdc8224247a01a091c80442fda03a095c80d42f784724162141c2ad048e095c81e42758506254a099c27502650bd62e581dc85e705640e090f084a7245c62d816104b10806249829704a60cec69240b9a4f2151a051c0a30daa02e20d5c1e904ca07c40b0815905ea07c4154820105e607a413280790356068c10a8419051307a48114201840207a413282a903e2056413e891684030bdc0d381e9036e07c40ac82a90402058413282f505f6111c09382ad0e1e0a2217dc4e301610bde17b81f103d205640b0826504fa19842e882a9128e3ae41d18d6485ef07a413281f102b2058403c82f58d4a204c60a42f3809616da045c08b04c5049e093901a825f0a5c0044127a01608e480940af8d0e02c2048c0af145100260488009025e096c0b081e1034e1e542fb8126825f1204004c0090592069c04881e104b614cc80d801d1fb604bc156d04320ae0904834412f8456000441d8cc080130b240d38091025e091c11c81e1003a0ab482240078012001a070c0e1000d0bc689e800682ef05dc003405980b2001a14ac295000d0bbea5d8006845f08bc00340cf819e001a176cd6d000d05460a880068217042c00341ef83de001a175c8fb000d02b6056800685d30f74003427f84fe001a173c801000d00a60148006816b02d4003408b8116001a089c113000d085610a800685cb4b1c00342e1881e001a16fc7e3000d07760ee800684c3098400342dd88ae001a16dc435000d0b5e938800683c3078400340ef81de001a16aca0b000d0b4e292800685a326cc00342c9a566001a163c91b000d0b1628a8006858721cc00342138426001a15dc61f000d0ae636c800680a3014400342b796ea001a15acca9000d0ace5c08006855f464c00342ad8fb6001a155c7d5000d0aa63638006854b474c00342a18dda001a14ed141000d0a5e2b98006851f160c003428d8a12001a145c50f000d0a162ab800684fb1d4c00342798ea2001a132c58f000d09762c6800684b7162400342598b0e001a0e5c585000d05862ad800682b31564003412f800e04bc959809103c216242ad801d0e1e1c24144906103964d8a097c1a72026001c95980910472001c0d3809103c2007480540bf817e2762094c137102502fe003833311f6001c1998129023a02fc08d85590eb215cc959812f00da133409c87951916459c2a380a51b3904be00383330d8e15649638759025205644e987d9040e04ba0acc0070ae6047405f811b0d16058c0ee847308d6165c2cc8d9d0d060562097c66d01fd04a6003816102220ccc2ac891b025204bc06080bf0ae64acc3458a0b000a0964888911303ba448c8858d01068a13ba12cc3bd237a0a9c1be8913078904a6003833302c203042ac857312361a2c50589d302521a14232910f10de210c12c82dd0c521e0c02a86952092090482e42598d16185c6ce4161800e0ccc08c80d10ae61a2c50589d302c20014014825908a623fc26a8bd884b3001c2ac914108fa11e410281dc82c3001c08c86c70ab2246c1318889015205849549140818b001c2ac85e90189094e00385570ef509366f180068087001c02186c72321091674f8ea104823a9a09ec44d0279090e0cc8e84847b0e84185422d8c420a92112c8a90d5908467b18efa840f51dc102c04107f5080e68c817f1aad065e74181971d3108062e88ec8801305ac0fa85130e9a080400483430df61be410183170d55080e35592e50b7d08060b583430df63dcc0fa851304021a242cc9143204508062b984930aae4c3c34441fd83fa0d8c0fa816b04020854995926c83fb1d54a1541fb846e35220fcc4d702c5) (ReplayFast.packedGroup 6 0x81420a80cd005203d2038c08900920d94170829701ee01c40f08bff0cca031c7f7807480e31b24044890b00920d8c1b2804b05c201c41e183c1004a060c0f48297057204fc25a81a5015614fa038c2af0049012e0f480788093012409780ae809301240f481b903760b84332812502a6012c17d813c809302c40f481b9037604940c1829705d601240a280708093054c0258049027a483469240af83d206ec0dc8143030601e40ca82eb024e02ba058c1e9037205a40b581bb032a04f427180b105c2051c3ff80531a6d06560f481b902d606ec260804b016206540a38200832b012c6f78406830714c40f84167a40219b43378a58825f0a140f84071824e01c201ac0351a3a3c441248f00822f00244e9812f02aa2584145807d025e09f40048116826f28cc0e68960825f09f4097815905c904be0908a97024604840aa827d151a2a7408986cf05161fdc08a83c720a9048e13e816105c9048613e82ae821707344b140ef880202561468094819f111416440bda94a47dc9298170805709f43574009852e07a416480cf00120aa41f7846f0b6a07d40f48def04fa02f2004c0cf03d203bc004811f097a033c0fa802b0429002606780ef03d21204004826481df07a403c80ef01f5040e0b6844900960bd2077c409000d03060b082c6815317146a482351fb9029e0818183040501fe3ac84d0804b009453586cf14e1005605380150b8e201c30a805b8516055200ac0a700b603c400a80a1022203d4036807f02aa09f4112859905161852053c05b01e2005413180a11882322408880f5014e165c2f480a90182185c1458122818309f435640a9818204dc1d1826f02520554155827d0796182c146836507060ec49da823c814f33a469f407f8c2e1844145925880b700541d18029077a016c12593b100fe203c9eb407f84960ef49d3880f120d00561d180150052092ca1b82710c3a33a200ac3a301e2098c4448e2f023a005405480a704ee01fc0778155055611141ca40ef8252184203fc10b039203ba037c29705160962023c07f0342048414680470bba01ba03fc1e900d2020403f893c80df35c4000845d04660cb46ab40478342048426c80fd008e01a40d08121051a04bc954840504fa4444037412f83d247da037cbff03c9011e03481a1051a04bc0238f25135a11ac3ac828d080a17740f4921b071a0dfc5ef8be7061601bc1b388e680d30684090828d023a011c20284cf1e4a136408d875900d22f9c8ef828f008e059c0ca41a1834206a41a2803f18424c7423a41899a123a9c12f8e9e822f026c6bc410d823604640338808820b081420240e78516185a039c0e700e6045c0d385b502b251dc02392ab021a041412e410d9ae601cc82d824920d504160738073022e069c2da815928ee011c23e8543009635cc663810d1b8239ac7838189020a07a449e41a7834e35cc124828d20d5069e039905a821b0a3c103811d040a12cc8ef83fe81cf01cc6b99075049e416a039c073034e039c83a4073834e17b490684bd061a06bc70e807303d21f64153811b021a04b2039cd7300e641aa0d7d20d0bda361c7d6821b0c2a173400041a7834e41d4823916700160aa4a3b41a79ae6411c11b906b051a1774a3941958c2e03f68318d79049e41f2052c0fd014a0a5c15482c9080103f6052811d01fa04be14281591e4902960ca812f02aa029403c412f81f601e409781551fb6386483481111ec2099416f906d004e1a442308a92825f06540d3812f1fb6088c834412f81a2046c0aa80a5825e02920d3c0d1034e06bc0db8f9f04ae08e47d584811f4506de7cf80731a7506be08d812f0ffa1faa0d3c20f01f6065630b815584fa099207ec29704b5030e0b08154814b03a405f4055a41a0652013c7590c5201540e5802701862f2c052921a8187009c02a84d901fa009c02a8c3d01861f740d740fd804e01540e587590c522f2c00692792435030e0138055039618a43ac86a51796030c146921b28c2058c0528c3d001a49e2061c02709b20152013c27d004d02e61228175011706dc734405f9b0603f46b3402780aa009c0f48332804f185c0b98055051e009c02f81cb0eb2026c0b184b928c21f7406184b3001a02e2013c05503960a3c3ac80a5192a052c02f81a702c6009c08c82790cc2077c13780651841009e02a81cb051e1d640528c950296017c0d3816300c204440e3808b004d071e0a5805f00aa069c0b1806103d2003404c40a5814a073c93c405f8eb201540e5828d03d25184199805f002a019c30b80d724f213449da8b9c80bf458c13c881280ab017c13e82791026185c0e3805500f1071e13e861700be03ea0e1c0070135017e02f85d10f0632c40e381c304f20f0c6b2866083871a940e141c7a29232c40c7418b8316399a0e1c0790552518201ac035046e093c77f41b79cc6090473041a7840a1f720d1c67b108e337c69a414b8d4a185a004c11f052e078413e8008820f04540b29042812b0a5c142809481f70a0c15640ed800e10240f4829702b20b440048493098a0bbc1098759024d023e0678083011e001c20481e9052e0b74273816b012f0a5c12d82dd088e0a946f784e48107001c20481e9052e0b7427384e502d64b32004c007052e07a400481f5012e0a040d381a30105038e4b4896312b6254c36786f7254e094407140838812)))) (q (q (ReplayFast.packedGroup 6 0x5c0c381931d0a010c71f40118222003400891b3086e0002008c11100221eec00782c302aa2a4a008c00d087a04440468087001e04cc1b8805310be004486e401b822e2a6a000c00f05ba00040ab82ec8003003c16e805905da003c016800d0002006c6b74001801e00ec016800d0002063468c801b811a015c16e800d058e093400d92cd012d00060168001023604740098cfe8003003c16d800d002e023400081250086067408c827305520532000c057001e00e47298e4f042e088c0008e690b9a0f3490b8e6d0e0239ba02cc00f007600b402e805f1aae406c77380591cb1017e007803b005a017c6b78f0300b2062a02fc03b005a064c0cc8d1900b238fa02ece9d04863a9202cc125001a023400b9387222a1bc2029cf691062014a02bc00f02a900ee00b833300630bac006402f801a07040df819d177100b6007807702da014c2e5820503b9003e145800d801a185c007802b84fa002a00ec8910055003e00e800f0282003413e8616801f00b4006c017005e002c006827d017d0036017801d001a07cc044920d1d650036052802f0016072c3ac8047003a0a5c00b800f001a0912007c0a50016072c3ac8297002e003c006c10d00ce13345ee805922c6151c00685a30056232a007c175014a005c007828d003a440c045402f814a011c00e80170312035c01780bf02fa35c40528047052e0b5400e80d70312005c05f8175014e05f40b1811b1ec20a341fc815d1a920f3c67f869114fa48cc1af80b300bd00be00e816302363d8408e80a503b61aac0e58629004e2f2c236807e803b0294017828d003900be02b81050b3600aa005c2650516002c017904e8017001c26c90631fca001c120907d1612000400590270536085c7d7400b800e418c120907d161200041158fe4800f001c14b801700163ab415d8f0f066605d40bf8e71007a0abc05280171ce2409c9da8394805f0a5c15782bb0801001e005809b000e002e018800b0bfe03f40178d7904be413c26b908b0dfe310c844402f801617fc07e80310eb217dc6bc825f209e335c8458e090b2e168c25b92f90dd20fbc0b082f108d21342005cd7900621d6466b907d00d200bc68881ef00e2002c2d1805c8017002c0f68297055e05bc01d84ee80e3172c3f44069806207a40a085ed01020ccc015859b0c2900c6018806920e641f411b8d7880d30a5c157825902b216d2005d16700160abca3b4065852e0a2c15a406391b619b409b403f826a271201dd0510c0100ae022803b005600fc0b1828b00bb00fc146803b0bba0172030c94b134605744ba405d8152000201fc2e901cd00ee0ac829704b600ec22282e90c2d00ee022803b002e0a34145809b001e440c023802b05d21a1405f803f033e3674038868500c228e40b3822900b900fe05c81f2807700fc020801700760aa405682eb080a018c02c403b807e010400b803b0136119c86b83f519b207dc610403f8056005c01d803f0516111a031d111194100fe01580170076026c00780a500d20a5c01f890900ca167c14e853d09de1df423a403f802e026c052829709e200ac01d8069001e308401f805903b2199c031822f28823d9c29e84ef0de6442c8888b55022e0d24114871b0ada5052031c029013500ee01d84430416026c02bc28d014900ee01d805700c60a9c19c85ef077e074a031c159132211ec14e8537019e052c12e403b82b2171c703847b132200ec03282a700c61f6412e40638c1a031201dc03b019e016202bc2f90189012615e83d880570bac0154045852e0b22015c0570112020c0248045023a002c09c802b286e04e400b920d0eda31ac031812c8093005c02b808901064834047804901323364635812d01461a14031c16704ce018a051c27d01a902669068f6107be03c2024c057011e01240fb92e50b2e458ca4c847a811f022495188690f290226033803f00b1015e0418089099a135c14681e9052e483404782bb0b7e0f0413e83c304f21e543ac810d017e105ca2b82f3010203d4087800507160d9c18580570cf6068c10e8cdf0dfe34ba047c083241a10240e1845c811301240418409014a070c03c40838bda18542e68481241a34fa024d25d0106483404c85dd051a0124044808e81334834041845c811f3eac1108d588113012411d8d58809301247ee408380ce01d621b80718082016600b809880a7112408f404b832e05f40c28ed8809307ec7ed400783d2001c16b84091bfd00662d4940c802f0024024861705520124004808305c207a400b883d06a2046c0d5836506c637a406e8811259a13dc32e8d2d01661c040ad401780920024041804b06ca0d8c029807119d213dc17582e10032197406880152392267405181ad002e338a029c5ef0536014ca23805880e30024024804b06ca0d8c04182e103d2002c03890e7286e006414d80de803313dc00c8811054d01c6005800d00120124025836509ee020c17081e90066066c075881100e2267410f8fb9200208846c44071801201241b284f701060b8401280748033006432e81e703fd012e00481e90092020c0dc816b03760b7408185ed0c2203842e6823080930124097804b0092001c20481e9011e03ea025c00901da023c200404980e201241b2804b10720d8c17081e9052e078416e866501c202244ce821c811307a40b6804b0112029410883510236) (ReplayFast.packedGroup 6 0x8a004c009002e01fa004c03f000e002403d8039270a00bc1df921d0cce0ee42b7805707b20f4c03a4009807e013c003c01d0036002402480250012001c01f872507b218bc76e80110065009601f8009000e0f6454b862f00561b3c76e8ee5008e3b82004c009003b005c4e9401185d6000a004c03f0036002401f801b17a229dc1e980250c0a009c76d4007953a001c00b89d300360f6401f804d05a62962004c04d14b1001e00b8009000e007450e802b007e3b5a003c01704f20acc00d89d3000e18a40158605007e055c34e93a12759002600b82550052002413c8a9713a613f4032828b006e020c6e44009802e2e3400e8a1d005600fc27e828b1db1001614b80108007000c0048004800300040314083837a000a03fc00913b101f614f80028047008c001407b8012071203cc297058901de000813a80eb000416c40738002119a038c009102501b614b849880d7000486b406980022112030c0011b79017e00086ca80bb0024335800280b700040eb4059800205e202bc0d3000501565ff800280a700049e0404f81e6000a026d36f0005011e0048732808700248c28002807f0734001403b8002024a01cc0d9000500de00080ca806b002433f403380121982018c07b000500be0048a7c805b002451c402b857e000a013c2c1000700044b08009000200ac001895f004e259c31690c910de210c01640278002009c13c8968804f0994145829705aa0024000802f051a000c4b386050062009c30b80090002000c4af896720ea18b403589bd00660402018c02f051a001c26d80090002259c3028617000242a401886f7059900be00080090006005c1998967005e03a430b8605212900be0008003002e009c017803500e602544b1403580020024001895f12ce18b415489bc805f00040048003004e005c199895f12ce1274017806b0c0a041c019c0030b6a0134018402f8002000c4af8115002e0ccc0b2807301de414a016c0010012259c33686050d29000e00180090002259c0168605005e09e40198001051a0a2c00b8013013600c41d082cb06be183c05b81f88063000400b8bed006100ce1458013008d00c60008017133a19940a78e74805f0004004828d0516005c0af814f17da185c73b402d8002005c49e80090002259c175860501d2002400082eb002e185c04d80811af5000e01680090002259c00b82eb0c0a00bc01880031e1900c6000800912ce185c74480610cda447478b402f80120a5c000815723ee00c437b8f0d0c2e136c271802f02ee00d2018c0090002259c4b8849f134500be00486171bde138c20281f2805b00b4000800912ce005c175821f0d0a00bc3028013000203c4847812b1c5100be00482970002005c17580f10d0a087c14682d51c3e04b40ff802f021225d44b883f7146900be00091f709b230f4136923701fd00b601680090002259c2ed83bd02a203e4175911322160154302821301c500b6004800112ce005c03183bd07b200ac865886f10860adc30286950c5e25a2015c00112a500a614b82a0804b0024019402180124b3200fc28b0365007608b8b908027002430b400d83c63ab40c0817d1af90026004827d0026013c0064015807e28aa009c27d02be0484009840d0cca0072009c001002a004c13e81210012007c0af814f17da048c3328484803f003413e83bd00120a1a00ac001001a0ef413e80cb018e092c47881b101f24dc47f782a28027000400491cb04f62ffa001c00100050046000828509263762006c00102aa003400482e905160ccc04d800f81023462006c001024609f40aa828d01e20024006815906660a2c04d83c7013a254c085808104ea25a43678cf2801b09f4172400b8002026a002c001051a05cc03e80e90c0a025430b8d7a8003003402d8001001a005c002868505d602d2002c001001a1a140029113221600a400b800f05ba0a5c17580bd09d10006005811b023a028400880f500da0002008c00b0052004408d811d0142003414582eb17560332008c029000a0aa4089800b0236004c00a801704fa02fc13c800d0016047400882eb01b617540104011802e0042009c0052796046a008c0310179002e0068013001a000421d8011002e0bac16382a908260ccc0b08025005644540058d9d07ca2bac57a8a3507ee2b62005d1150742003400581610a660a5c0468087002e44e412986fd133200dc0b89157252e4b3c1e0801e804b002c13e800d000210ec00b82a9029e0034163816105d60ccc00880250cca00bc20d802d1ce6138c0c08e38805f3674330802902ce4212016c41b1cea39cc3828e7a802710f40004011801a098413e800d05160aa41758011002e00b4017811b00260534042402f802200341758129005a479c15482c702c244e414582dd04c2521c01781d5122e1ef437e911501664f6c1358ee0805f0a2c2e3843d242e0932016c00d00220b1c0b082eb0052198200ac5c7002e044c0568209002a0ef4891822d1139004e08d811d01423104009800d04ca0bac16382a9031e05844a3803900f21a940e883df0cc10046008811d0236003c7818d19007606140c88e85002638fa008c00f05b6003400b8077010e004408c8001005e309c7818075087a0b9c7828333005a3b9c0218e8502f638fc43a840b05520584919870b1e15010e0068001087a3c142718848805b)) (q (ReplayFast.packedGroup 4 0xc002802d0062009c67d4009800e027a001c00b0006001c0068a35222a001c0048279026228ec0648a2c8017001c006800502e60a2c17582a9146a016c27e807d0016445466a400d82e60aa40a74003851a00140b980e90102000c0218d1a8017012c0028d4a801305cc00482af029d00260048081000a004c1148d84801301e40b993b50012057c8aa400985160034002c00b005205cc029800500160044004801509524e1c1458024802b0044005828b000e28d427e800500a205cc00a4009800e004451a84fd000a014400581730516002400ac0bb002a39ca004c17300a6004400284a9270e0e840058009008217d4167801f0df90026010817300a64e1c005828b0076019c15885f1008a001c51a84fd000a0144004807108bd00460038a3509fa05cc00280510016017c02c803d00ee01ac0398067071e0a2c27582eb056201b40a4802100e2024422f805d1c45001600581730516014c002910302e6002c1458005003a004400d91430bae03949b14011803a0044142802304f2001c00e87ff0d760b8c00c80350b9e3674016402380de002a008d2f9002100760058029003a002c1458023004b2664163402382e601a200ec3bb003642d4332401b8182002a008c6651c920e9413c80c2801705cc0054009805a001e00380090772) (q (ReplayFast.packedGroup 1 0x140218a2d06aa0ecc37b81b5109642e40008744800b000c002828b001d000e001800902e6001411f804500c20152004c2a9222a001c51a8009000e) (ReplayFast.packedGroup 0 0x2001c00b89c48003001c001800902e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32631 : (runProg 6 (evenMask 217) (s32631,get4 s32631 0) p32631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7682 u88 88),(R u1 Z4 1)⟩,⟨(R u20 Z942 20),Z4982,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1760,(R Z6230 u64 64),Z1760,Z1760⟩,⟨(R u60 (R u20 Z2643 20) 60),(R (R Z7117 u64 64) u88 88),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨(R u20 Z161 20),Z3998,(R (R Z7810 u40 40) u104 104),(R u20 Z161 20)⟩,⟨Z1155,(R (R Z5148 u14 14) u78 78),Z1155,Z1155⟩,⟨(R Z1976 u104 104),(R Z6477 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2835 u127 127),(R Z7294 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z359,Z4350,Z359,Z359⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨Z2260,Z6757,Z2260,Z2260⟩,⟨(R u60 Z3055 60),(R Z7455 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z572,Z4801,Z572,Z572⟩,⟨(R u93 Z1488 93),Z5781,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2461 u40 40) u64 64),Z6870,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3424,(R Z7565 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R (R Z7708 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z995 20),Z5047,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1822,(R (R Z6304 u80 80) u88 88),Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z7152,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4130 u14 14) u78 78),(R Z7832 u64 64),(R u65 Z221 65)⟩,⟨Z1194,(R (R Z5174 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2146,(R (R Z6538 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2868,(R (R Z7362 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5486 u103 103),Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R Z6790 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7489 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z591,Z4836,Z591,Z591⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5968,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2511 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,Z7591,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,Z7735,(R u65 Z65 65)⟩,⟨(R u20 Z1015 20),(R (R Z5090 u14 14) u78 78),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1859,Z6374,Z1859,Z1859⟩,⟨Z2768,(R Z7195 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z289,(R (R Z4152 u14 14) u78 78),Z289,Z289⟩,⟨(R u20 Z1220 20),(R Z5235 u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2182,(R (R Z6604 u40 40) u104 104),Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7408 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4736,Z495,Z495⟩,⟨Z1409,(R Z5564 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R (R Z7511 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4896,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 Z1639 96),Z6008,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2530 49),(R (R Z7011 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3577,(R Z7636 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R Z7774 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5113 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1943,Z6422,Z1943,Z1943⟩,⟨Z2784,(R (R Z7249 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z320,(R (R Z4181 u14 14) u78 78),Z320,Z320⟩,⟨Z1323,(R (R Z5277 u79 79) u103 103),Z1323,Z1323⟩,⟨(R u107 Z2232 107),Z6713,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2989,(R (R Z7431 u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z536 u43 43),(R (R (R Z4760 u14 14) u78 78) u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1442,(R Z5664 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2363 109),(R (R Z6840 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R (R Z7539 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4925 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R Z7083 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3647,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7688,(R u1 Z18 1)⟩,⟨Z980,Z4993,Z980,Z980⟩,⟨Z1765,Z6238,Z1765,Z1765⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7125,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z176,Z4062,(R (R (R Z7816 u40 40) u64 64) u104 104),Z176⟩,⟨Z1169,(R (R Z5153 u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z1999 u40 40),(R (R Z6490 u64 64) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7301 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z367,Z4370,Z367,Z367⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨(R u107 Z2269 107),(R (R Z6771 u40 40) u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3062 60),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z576,Z4809,Z576,Z576⟩,⟨(R u93 Z1492 93),Z5809,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6878,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3462,(R Z7572 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7712,Z35⟩,⟨(R u20 Z999 20),(R (R (R Z5059 u14 14) u78 78) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,(R Z6326 u80 80),Z1832,Z1832⟩,⟨Z2734,Z7159,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4134 u14 14) u78 78),(R Z7842 u64 64),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R (R Z5188 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6546,Z2156,Z2156⟩,⟨(R Z2888 u88 88),(R (R Z7372 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5516,Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),Z6795,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7495,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z600,Z4847,Z600,Z600⟩,⟨(R u93 Z1533 93),Z5978,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6953,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3542,(R (R Z7605 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R Z7744 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u104 104),Z6390,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,(R (R Z7207 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z296,(R (R (R Z4159 u14 14) u78 78) u103 103),Z296,Z296⟩,⟨Z1278,(R Z5240 u79 79),Z1278,Z1278⟩,⟨Z2186,(R (R Z6612 u40 40) u104 104),Z2186,Z2186⟩,⟨Z2946,(R Z7412 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z505,Z4742,Z505,Z505⟩,⟨Z1413,Z5577,Z1413,Z1413⟩,⟨Z2329,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7517,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z748,(R (R Z4907 u14 14) u78 78),Z748,Z748⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6024,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2550 113),(R Z7021 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3593,(R Z7640 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R (R Z7797 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z1128,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨Z1956,Z6432,Z1956,Z1956⟩,⟨(R u63 Z2789 63),(R (R Z7266 u40 40) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z332,(R Z4194 u79 79),Z332,Z332⟩,⟨Z1330,(R (R Z5287 u79 79) u103 103),Z1330,Z1330⟩,⟨(R u107 Z2238 107),Z6734,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u124 124),(R Z7437 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4766 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1468 29),(R Z5680 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6848 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,(R (R Z7543 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z900,(R Z4930 u79 79),Z900,Z900⟩,⟨Z1730,(R (R Z6140 u40 40) u104 104),Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z7093,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3654,(R Z7668 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7693,(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z5016,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1791 u43 43),Z6258,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7131,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z185,Z4074,Z7820,Z185⟩,⟨Z1173,(R (R Z5160 u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z2107 u43 43),(R (R Z6502 u40 40) u104 104),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2847,(R (R Z7312 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z380,Z4414,Z380,Z380⟩,⟨Z1368,(R Z5446 u103 103),Z1368,Z1368⟩,⟨(R u107 Z2275 107),(R Z6780 u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z3072 60),(R Z7468 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z580,(R Z4818 u103 103),Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5833 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6895,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3467,(R (R Z7577 u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,Z7718,(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1839 u40 40),(R (R Z6348 u64 64) u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2750,(R Z7171 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z259,(R (R Z4138 u14 14) u78 78),Z259,Z259⟩,⟨Z1204,(R Z5217 u79 79),Z1204,Z1204⟩,⟨Z2162,(R Z6566 u64 64),Z2162,Z2162⟩,⟨(R (R Z2892 u88 88) u104 104),Z7384,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨Z1396,Z5530,Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7501 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z611,Z4872,Z611,Z611⟩,⟨(R u29 Z1565 29),Z5990,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,Z7615,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7748,Z88⟩,⟨(R u93 Z1082 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),(R Z6400 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2776,Z7224,Z2776,Z2776⟩⟩,⟨⟨Z300,(R (R Z4164 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1292 93),(R Z5249 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2220 107),(R (R Z6620 u40 40) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z2959 60),(R Z7419 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z509,Z4749,Z509,Z509⟩,⟨(R u20 Z1421 20),Z5620,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2334 45),(R Z6825 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u96 Z3306 96),(R (R Z7523 u40 40) u104 104),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z786,(R (R Z4912 u14 14) u78 78),Z786,Z786⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6042 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7068 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R Z7646 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R (R Z7801 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R Z6446 u64 64),Z1968,Z1968⟩,⟨Z2797,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4234 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1337,(R Z5296 u79 79),Z1337,Z1337⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨(R Z2998 u124 124),(R Z7442 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4772 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1474 29),Z5698,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6857 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3352,Z7549,Z3352,Z3352⟩⟩,⟨⟨Z927,Z4961,Z927,Z927⟩,⟨Z1737,Z6170,Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R Z7108 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3674,(R (R Z7672 u64 64) u88 88),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7702,(R u65 Z26 65)⟩,⟨(R u20 Z991 20),(R Z5031 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1814 u103 103),Z6282,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7145 u40 40) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4122 u14 14) u78 78) u79 79),Z7824,(R Z191 u84 84)⟩,⟨Z1190,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1190,Z1190⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6524,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7336 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4450,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1381,(R Z5473 u103 103),Z1381,Z1381⟩,⟨Z2283,(R (R (R Z6785 u40 40) u80 80) u104 104),Z2283,Z2283⟩,⟨(R u60 Z3076 60),(R Z7476 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z584,Z4829,Z584,Z584⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R (R Z6938 u40 40) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7585,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z61,Z3823,Z7727,Z61⟩,⟨(R u20 Z1007 20),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1852,(R Z6356 u88 88),Z1852,Z1852⟩,⟨Z2757,Z7185,Z2757,Z2757⟩⟩,⟨⟨Z277,(R (R Z4143 u14 14) u78 78),Z277,Z277⟩,⟨Z1211,(R (R Z5227 u79 79) u103 103),Z1211,Z1211⟩,⟨Z2177,Z6574,Z2177,Z2177⟩,⟨(R u49 Z2907 49),(R (R (R Z7403 u40 40) u80 80) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z481 u14 14),Z4668,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R u109 Z2320 109),Z6807,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z7507 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z616 u80 80),(R Z4879 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5998 u40 40) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),Z6995,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3570,Z7627,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R (R Z7770 u40 40) u104 104),(R u1 Z99 1)⟩,⟨Z1102,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1102,Z1102⟩,⟨(R u109 Z1906 109),Z6410,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R (R Z7240 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z309,(R (R Z4173 u14 14) u78 78),Z309,Z309⟩,⟨Z1307,(R Z5254 u79 79),Z1307,Z1307⟩,⟨(R u107 Z2224 107),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2971,(R (R Z7427 u80 80) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z513,(R (R Z4755 u14 14) u78 78),Z513,Z513⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5633,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2357 109),Z6832,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R (R Z7531 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4917 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6072 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7075 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z7659 u64 64) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z3979 u14 14) u78 78),(R (R Z7805 u40 40) u104 104),(R u20 Z153 20)⟩,⟨Z1146,(R (R Z5131 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1972 u104 104),(R (R (R Z6462 u40 40) u88 88) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2810,Z7284,Z2810,Z2810⟩⟩,⟨⟨Z354,Z4322,Z354,Z354⟩,⟨Z1347,Z5419,Z1347,Z1347⟩,⟨(R u60 Z2256 60),(R Z6749 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u107 Z3041 107),(R Z7447 u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z568,(R Z4779 u79 79),Z568,Z568⟩,⟨(R u93 Z1484 93),(R Z5764 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z6862 u40 40) u64 64) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3395,(R Z7556 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z933 u84 84),Z4972,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,Z6194,Z1753,Z1753⟩,⟨(R u113 Z2616 113),(R Z7113 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3682,(R Z7676 u88 88),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R Z7683 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z943 20),(R Z4983 u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1761,(R Z6232 u64 64),Z1761,Z1761⟩,⟨(R u60 Z2645 60),(R (R Z7120 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z163,Z4004,(R (R (R Z7811 u40 40) u64 64) u104 104),Z163⟩,⟨Z1158,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1158,Z1158⟩,⟨Z1993,(R Z6478 u88 88),Z1993,Z1993⟩,⟨(R Z2836 u103 103),(R (R Z7295 u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z361,Z4356,Z361,Z361⟩,⟨Z1354,Z5427,Z1354,Z1354⟩,⟨(R u60 Z2261 60),Z6758,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3056 60),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z573,Z4804,Z573,Z573⟩,⟨(R u93 Z1489 93),(R Z5791 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z6871,Z2467,Z2467⟩,⟨Z3427,(R Z7567 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R (R Z7709 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z996 20),Z5049,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1826,(R Z6310 u80 80),Z1826,Z1826⟩,⟨(R u113 Z2719 113),Z7154,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4131 u14 14) u78 78),(R Z7839 u64 64),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R (R Z6540 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2871,Z7364,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),Z4498,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,Z5492,Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7490,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R Z4841 u103 103),Z593,Z593⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5970 u80 80),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2512 113),Z6946,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R (R Z7597 u40 40) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R (R Z7741 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z5092 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1860,Z6378,Z1860,Z1860⟩,⟨Z2769,(R Z7197 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z292,(R (R Z4153 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1225 u32 32),(R Z5237 u79 79),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2183,(R (R Z6606 u40 40) u104 104),Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R Z7409 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,Z4737,Z499,Z499⟩,⟨Z1410,Z5567,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6815,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7514 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z729,Z4899,Z729,Z729⟩,⟨(R u96 Z1645 96),Z6012,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2531 49),(R (R Z7012 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3578,(R Z7637 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R (R (R Z7775 u40 40) u64 64) u104 104),(R u65 Z116 65)⟩,⟨Z1117,(R (R Z5115 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1945 u40 40),Z6426,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2785,(R (R Z7257 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z321,(R (R Z4182 u14 14) u78 78),Z321,Z321⟩,⟨Z1327,(R Z5280 u79 79),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z6719 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2990,(R (R Z7432 u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z541,(R (R Z4761 u14 14) u78 78),Z541,Z541⟩,⟨(R u96 Z1445 96),Z5667,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2381 u78 78),Z6841,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3331,(R (R Z7540 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4927 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z6122 u88 88),Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R (R Z7689 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z981,(R Z4994 u103 103),Z981,Z981⟩,⟨(R Z1787 u43 43),Z6242,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2660,Z7126,Z2660,Z2660⟩⟩,⟨⟨Z178,Z4064,(R (R (R Z7817 u40 40) u64 64) u104 104),Z178⟩,⟨Z1170,(R (R Z5155 u14 14) u78 78),Z1170,Z1170⟩,⟨(R Z2001 u40 40),Z6494,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2840,(R Z7302 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z370,Z4374,Z370,Z370⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R u107 Z2270 107),Z6772,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u60 Z3066 60),(R (R (R Z7465 u40 40) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z577,Z4811,Z577,Z577⟩,⟨(R u93 Z1493 93),(R Z5819 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),Z6887,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3463,(R Z7574 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,Z7713,(R u1 Z37 1)⟩,⟨(R u20 Z1000 20),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1833,(R Z6328 u80 80),Z1833,Z1833⟩,⟨Z2743,Z7160,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4135 u14 14) u78 78),(R Z7847 u64 64),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R Z5208 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,Z6548,Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7373 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4589 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5524 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2313 109),(R (R Z6798 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7498,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4861,Z605,Z605⟩,⟨(R u93 Z1535 93),Z5980,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),(R Z6958 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3543,(R (R Z7606 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R (R Z7745 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),Z6392,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2773,Z7210,Z2773,Z2773⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R Z5242 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z6614 u40 40) u104 104),Z2187,Z2187⟩,⟨(R u60 Z2947 60),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4743 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u20 Z1415 20),Z5593,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2330 45),(R Z6822 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7519,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z750,(R (R Z4908 u14 14) u78 78),Z750,Z750⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z6026 u64 64),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2551 113),(R Z7035 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,(R Z7641 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7798 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1131,(R (R Z5120 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1957,Z6434,Z1957,Z1957⟩,⟨(R u63 Z2792 63),(R (R Z7267 u40 40) u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4198 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1333,(R (R Z5288 u79 79) u103 103),Z1333,Z1333⟩,⟨(R u107 Z2239 107),Z6735,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2994 u124 124),(R Z7438 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4769 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1469 29),(R Z5682 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z6849,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R (R Z7544 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z901,(R Z4932 u79 79),Z901,Z901⟩,⟨Z1733,Z6146,Z1733,Z1733⟩,⟨(R u113 Z2603 113),(R Z7095 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3656,(R Z7669 u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R (R Z7697 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z5019,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1799 107),(R (R Z6262 u40 40) u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2677 u84 84),(R (R Z7137 u40 40) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4090 u103 103),Z7821,(R Z188 u84 84)⟩,⟨Z1174,(R (R Z5161 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z6504 u40 40) u104 104),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2853,Z7318,Z2853,Z2853⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4422,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R u107 Z2277 107),(R (R Z6781 u80 80) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7471 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z581,Z4821,Z581,Z581⟩,⟨(R u93 Z1497 93),Z5845,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),(R Z6932 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3489,(R (R Z7580 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,Z7720,(R u1 Z43 1)⟩,⟨(R u20 Z1004 20),(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1840 u40 40),Z6350,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2752,(R Z7173 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z263,(R (R Z4139 u14 14) u78 78),Z263,Z263⟩,⟨Z1205,(R Z5218 u79 79),Z1205,Z1205⟩,⟨Z2164,(R Z6568 u64 64),Z2164,Z2164⟩,⟨Z2893,(R Z7398 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z469,(R Z4636 u103 103),Z469,Z469⟩,⟨Z1400,(R Z5543 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z6803,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z612 u80 80),Z4874,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5992,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6976 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7618,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,Z7749,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z6402 u88 88),Z1871,Z1871⟩,⟨Z2777,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z302,(R (R Z4169 u14 14) u78 78),Z302,Z302⟩,⟨(R u93 Z1293 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2221 107),(R (R Z6622 u40 40) u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u60 Z2961 60),(R Z7420 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4751 u14 14) u78 78) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5621,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2335 45),(R Z6826 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u96 Z3310 96),Z7525,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z795,(R (R (R Z4913 u14 14) u78 78) u103 103),Z795,Z795⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7069 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,(R Z7649 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R Z6448 u64 64),Z1969,Z1969⟩,⟨(R u63 Z2801 63),Z7275,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4246 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1342,(R Z5303 u79 79),Z1342,Z1342⟩,⟨Z2253,Z6745,Z2253,Z2253⟩,⟨Z2999,(R Z7444 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z565,(R Z4774 u79 79),Z565,Z565⟩,⟨(R u29 Z1475 29),Z5700,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6858 u40 40) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3359,(R Z7551 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u84 84),Z4964,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,(R Z6174 u80 80),Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7673 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7705 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),(R Z5032 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,(R Z6294 u80 80),Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4123 u14 14) u78 78) u79 79),(R Z7826 u64 64),(R Z192 u84 84)⟩,⟨Z1191,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1191,Z1191⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6525,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7341 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4454,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1382,Z5476,Z1382,Z1382⟩,⟨Z2286,(R Z6786 u80 80),Z2286,Z2286⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7480 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4830 u103 103),Z585,Z585⟩,⟨(R u29 Z1505 29),Z5960,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z6939 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7586,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7730,(R u65 Z62 65)⟩,⟨(R u20 Z1008 20),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1853,Z6362,Z1853,Z1853⟩,⟨Z2762,(R (R Z7190 u80 80) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z283,(R (R Z4144 u14 14) u78 78),Z283,Z283⟩,⟨(R u20 Z1213 20),(R Z5230 u79 79),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2178,Z6578,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z7404 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4716,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1406,(R Z5559 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R (R Z6810 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R Z7508 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z617 u80 80),(R Z4881 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6000 u40 40) u104 104),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2527 49),(R Z7000 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R Z7629 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R (R Z7771 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1107,(R (R Z5108 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1920 u103 103),Z6414,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2781,Z7241,Z2781,Z2781⟩⟩,⟨⟨Z310,(R (R Z4174 u14 14) u78 78),Z310,Z310⟩,⟨Z1316,(R Z5256 u79 79),Z1316,Z1316⟩,⟨(R u107 Z2225 107),Z6630,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2978,(R (R Z7428 u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z517,(R (R Z4756 u14 14) u78 78),Z517,Z517⟩,⟨(R u60 Z1429 60),Z5643,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2358 109),Z6833,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4919 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z7078 u80 80),Z2575,Z2575⟩,⟨Z3642,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z3980 u14 14) u78 78),(R (R Z7806 u40 40) u104 104),(R u20 Z158 20)⟩,⟨(R Z1147 u88 88),(R (R Z5133 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),(R (R (R Z6464 u40 40) u88 88) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,Z7290,Z2817,Z2817⟩⟩,⟨⟨Z355,Z4332,Z355,Z355⟩,⟨Z1348,Z5421,Z1348,Z1348⟩,⟨Z2257,(R Z6752 u88 88),Z2257,Z2257⟩,⟨(R u107 Z3045 107),(R (R Z7452 u64 64) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z569,(R Z4780 u79 79),Z569,Z569⟩,⟨(R u93 Z1485 93),(R Z5766 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2458 u64 64),Z6863,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3399,Z7558,Z3399,Z3399⟩⟩,⟨⟨Z934,Z4974,Z934,Z934⟩,⟨Z1755,(R (R Z6202 u40 40) u104 104),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7114 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3684,(R (R Z7677 u64 64) u88 88),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R (R Z7684 u64 64) u88 88),(R u1 Z12 1)⟩,⟨Z962,Z4984,Z962,Z962⟩,⟨Z1762,(R Z6234 u80 80),Z1762,Z1762⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7121,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z172,(R (R Z4051 u14 14) u78 78),(R (R Z7812 u40 40) u104 104),Z172⟩,⟨Z1161,(R (R Z5150 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1996,(R Z6482 u88 88),Z1996,Z1996⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R (R Z7299 u40 40) u80 80) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z364,Z4362,Z364,Z364⟩,⟨Z1355,Z5429,Z1355,Z1355⟩,⟨(R u60 Z2262 60),Z6759,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3060 60),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z574,(R Z4805 u103 103),Z574,Z574⟩,⟨(R u93 Z1490 93),(R Z5794 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,(R Z6873 u64 64),Z2473,Z2473⟩,⟨Z3434,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R (R Z7710 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z997 20),Z5052,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,(R (R (R Z6318 u40 40) u80 80) u104 104),Z1827,Z1827⟩,⟨(R u113 Z2726 113),Z7155,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4132 u14 14) u78 78),Z7840,(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R (R Z5183 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,Z6542,Z2151,Z2151⟩,⟨Z2877,(R (R Z7370 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5499,Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6793,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,(R (R Z7493 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z594,Z4844,Z594,Z594⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5972 u80 80),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2513 113),(R Z6947 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3538,Z7598,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R (R Z7742 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z6382,Z1864,Z1864⟩,⟨Z2770,(R Z7199 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4155 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R Z5238 u79 79),Z1254,Z1254⟩,⟨Z2184,(R (R Z6608 u40 40) u104 104),Z2184,Z2184⟩,⟨(R u113 Z2939 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z500,Z4739,Z500,Z500⟩,⟨Z1411,Z5568,Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R Z6817 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z746,(R (R (R Z4904 u14 14) u78 78) u79 79),Z746,Z746⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6016,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2532 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,(R Z7638 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7776,(R u65 Z117 65)⟩,⟨Z1119,(R (R Z5117 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1946 u40 40),Z6428,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2786,Z7259,Z2786,Z2786⟩⟩,⟨⟨Z323,(R (R Z4183 u14 14) u78 78),Z323,Z323⟩,⟨Z1328,(R Z5283 u79 79),Z1328,Z1328⟩,⟨(R u107 Z2236 107),(R (R Z6723 u40 40) u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2991,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4763 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1451 96),Z5670,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2382,Z6842,Z2382,Z2382⟩,⟨Z3333,(R (R Z7541 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z883,(R Z4928 u79 79),Z883,Z883⟩,⟨Z1727,Z6126,Z1727,Z1727⟩,⟨(R u49 Z2589 49),Z7088,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3651,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7690,(R u65 Z20 65)⟩,⟨(R Z983 u84 84),Z4997,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,(R Z6246 u88 88),Z1788,Z1788⟩,⟨Z2666,Z7128,Z2666,Z2666⟩⟩,⟨⟨Z180,Z4066,Z7818,Z180⟩,⟨Z1171,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1171,Z1171⟩,⟨Z2083,Z6496,Z2083,Z2083⟩,⟨Z2841,(R Z7305 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z378 u40 40),Z4402,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1359,Z5439,Z1359,Z1359⟩,⟨(R u107 Z2272 107),Z6774,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3067 60),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z578,Z4813,Z578,Z578⟩,⟨(R u93 Z1494 93),(R Z5821 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6889 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3464,(R Z7575 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7715,(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),(R (R (R Z5061 u14 14) u78 78) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,(R Z6338 u80 80),Z1834,Z1834⟩,⟨Z2748,Z7161,Z2748,Z2748⟩⟩,⟨⟨Z244,(R (R Z4136 u14 14) u78 78),(R Z7851 u64 64),Z244⟩,⟨Z1200,(R Z5213 u79 79),Z1200,Z1200⟩,⟨Z2159,Z6560,Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7376 u40 40) u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4592 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z6799,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7499,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z606,Z4863,Z606,Z606⟩,⟨Z1553,(R Z5982 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z6959 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,(R (R Z7607 u40 40) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R (R Z7746 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,Z6396,Z1868,Z1868⟩,⟨Z2774,(R Z7214 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4162 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R Z5243 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2217 107),(R (R Z6616 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u60 Z2957 60),(R Z7417 u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4744,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,Z5612,Z1416,Z1416⟩,⟨(R u45 Z2331 45),(R Z6823 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3304,Z7520,Z3304,Z3304⟩⟩,⟨⟨Z782,(R (R Z4909 u14 14) u78 78),Z782,Z782⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R Z6028 u64 64),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2552 113),Z7039,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,(R (R Z7642 u64 64) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R (R Z7799 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1139,(R (R Z5122 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1960,Z6440,Z1960,Z1960⟩,⟨(R u63 Z2795 63),(R (R Z7269 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4202 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1335,(R (R Z5290 u79 79) u103 103),Z1335,Z1335⟩,⟨(R u107 Z2240 107),(R Z6736 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2995 u124 124),(R Z7439 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4770 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1470 29),(R Z5683 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6850,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3341,(R (R (R Z7545 u40 40) u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z908,(R Z4935 u79 79),Z908,Z908⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z7101,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3671,(R Z7670 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7698,(R u65 Z24 65)⟩,⟨Z988,Z5027,Z988,Z988⟩,⟨(R u107 Z1800 107),Z6270,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7138,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z189,Z4096,(R Z7822 u64 64),Z189⟩,⟨Z1186,(R (R Z5163 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6508,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7319 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4438 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1376,(R Z5465 u103 103),Z1376,Z1376⟩,⟨Z2279,(R Z6782 u80 80),Z2279,Z2279⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7473 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z582,Z4822,Z582,Z582⟩,⟨(R u93 Z1498 93),Z5848,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z6933 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z7582,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,Z7721,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R (R (R Z5066 u14 14) u78 78) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1847,Z6352,Z1847,Z1847⟩,⟨Z2753,Z7181,Z2753,Z2753⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4140 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u20 Z1207 20),(R Z5220 u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2171,(R (R Z6570 u40 40) u104 104),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R (R Z7399 u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,(R Z4644 u103 103),Z475,Z475⟩,⟨Z1401,Z5546,Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z6804,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z7505 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z613 u80 80),(R Z4876 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z5994,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z6981 u64 64) u88 88),Z2522,Z2522⟩,⟨Z3564,Z7620,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7767 u64 64),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5105 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z6404 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,(R Z7235 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z305,(R (R Z4171 u14 14) u78 78),Z305,Z305⟩,⟨(R u93 Z1299 93),(R Z5251 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2222 107),(R (R Z6624 u40 40) u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u60 Z2962 60),(R (R Z7423 u80 80) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4753 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1423 60),Z5623,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2337 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7528,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R (R Z7651 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3946,(R (R Z7803 u40 40) u104 104),Z139⟩,⟨(R Z1144 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,(R Z6450 u88 88),Z1970,Z1970⟩,⟨(R u63 Z2804 63),Z7280,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4314,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1344,(R Z5308 u79 79),Z1344,Z1344⟩,⟨(R u60 Z2254 60),(R Z6747 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z566,(R (R Z4776 u79 79) u103 103),Z566,Z566⟩,⟨(R u29 Z1477 29),Z5756,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z6859 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3373,Z7552,Z3373,Z3373⟩⟩,⟨⟨(R Z931 u84 84),Z4969,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z6182,Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R Z7111 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,(R Z7674 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R (R Z7706 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),(R Z5034 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1820,(R Z6298 u80 80),Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R (R Z7147 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4124 u14 14) u78 78) u79 79),Z7830,(R Z193 u84 84)⟩,⟨Z1192,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1192,Z1192⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7345 u40 40) u104 104),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4462,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5479,Z1383,Z1383⟩,⟨(R Z2294 u124 124),(R Z6787 u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7485 u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z588,Z4831,Z588,Z588⟩,⟨(R u29 Z1507 29),Z5962,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z6941 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,Z7588,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R (R Z7733 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),(R (R Z5088 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1854,(R (R Z6370 u40 40) u104 104),Z1854,Z1854⟩,⟨Z2763,(R Z7191 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z285,(R (R Z4149 u14 14) u78 78),Z285,Z285⟩,⟨(R u20 Z1214 20),(R Z5231 u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2180,Z6580,Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R Z7405 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,(R (R Z4733 u14 14) u78 78),Z488,Z488⟩,⟨Z1407,(R Z5561 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6811,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R Z7509 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4887,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6004,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2528 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,Z7630,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R (R Z7772 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z1108,(R (R Z5110 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1924,(R (R Z6418 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2782,Z7243,Z2782,Z2782⟩⟩,⟨⟨Z315,(R (R Z4175 u14 14) u78 78),Z315,Z315⟩,⟨Z1321,(R (R Z5269 u79 79) u103 103),Z1321,Z1321⟩,⟨(R u107 Z2229 107),(R Z6650 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R (R Z7429 u80 80) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z518,(R (R Z4758 u14 14) u78 78),Z518,Z518⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5645,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2360 109),Z6834,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z7533,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4923 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7079 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3990,(R (R (R Z7807 u40 40) u64 64) u104 104),Z159⟩,⟨Z1148,(R (R Z5134 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1974 u104 104),(R Z6470 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R Z7291 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z356,Z4336,Z356,Z356⟩,⟨Z1349,(R Z5423 u103 103),Z1349,Z1349⟩,⟨(R u60 Z2258 60),Z6753,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7453 u40 40) u80 80) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z570,(R Z4782 u79 79),Z570,Z570⟩,⟨(R u93 Z1486 93),Z5772,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6868 u64 64),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3413,(R Z7560 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z936,Z4975,Z936,Z936⟩,⟨Z1756,(R (R Z6204 u40 40) u104 104),Z1756,Z1756⟩,⟨Z2626,(R Z7115 u88 88),Z2626,Z2626⟩,⟨Z3686,(R Z7678 u88 88),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R (R Z7687 u64 64) u88 88),(R u1 Z15 1)⟩,⟨Z979,Z4986,Z979,Z979⟩,⟨Z1763,(R Z6236 u80 80),Z1763,Z1763⟩,⟨(R u20 Z2647 20),Z7122,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z174,(R (R Z4052 u14 14) u78 78),(R (R Z7813 u40 40) u104 104),Z174⟩,⟨Z1167,(R (R Z5152 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1998 u40 40),(R Z6484 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7300 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z365,Z4364,Z365,Z365⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨(R Z2264 u43 43),(R Z6764 u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u60 Z3061 60),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z575,Z4808,Z575,Z575⟩,⟨(R u93 Z1491 93),Z5807,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),(R Z6877 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3460,(R Z7571 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R (R Z7711 u40 40) u64 64) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),(R (R (R Z5058 u14 14) u78 78) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,(R (R (R Z6320 u40 40) u80 80) u104 104),Z1828,Z1828⟩,⟨Z2731,Z7156,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4133 u14 14) u78 78),(R Z7841 u64 64),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6544,Z2152,Z2152⟩,⟨(R Z2887 u104 104),(R (R Z7371 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨(R u45 Z2305 45),(R Z6794 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7494,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4845,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5974,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,Z7599,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R (R Z7743 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1865 u104 104),Z6388,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2771,(R (R Z7201 u64 64) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4156 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2185,(R (R Z6610 u40 40) u104 104),Z2185,Z2185⟩,⟨Z2942,(R (R Z7411 u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z501,Z4741,Z501,Z501⟩,⟨Z1412,Z5570,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z6818 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7516,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z747,(R (R Z4906 u14 14) u78 78),Z747,Z747⟩,⟨(R u96 (R Z1654 u88 88) 96),Z6020,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2549 113),Z7016,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,(R Z7639 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,Z7779,(R u65 Z118 65)⟩,⟨Z1127,(R (R Z5118 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z1948 u40 40),Z6430,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,(R (R Z7265 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z329,(R (R Z4184 u14 14) u78 78),Z329,Z329⟩,⟨Z1329,(R (R Z5285 u79 79) u103 103),Z1329,Z1329⟩,⟨(R u107 Z2237 107),Z6724,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2992,(R (R (R Z7436 u40 40) u80 80) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z546,(R (R Z4764 u14 14) u78 78),Z546,Z546⟩,⟨(R (R Z1463 u84 84) u124 124),Z5675,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2384 45),Z6845,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3334,(R (R Z7542 u40 40) u104 104),Z3334,Z3334⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4929 u79 79) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1729,(R (R Z6138 u40 40) u104 104),Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z7092,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3653,(R Z7667 u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7691,(R u65 Z21 65)⟩,⟨(R Z984 u84 84),Z5014,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1789 u43 43),Z6254,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2675 u124 124),Z7130,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z182,Z4070,Z7819,Z182⟩,⟨Z1172,(R (R Z5158 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u45 Z2090 45),Z6498,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2844,(R (R Z7306 u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z379 u40 40),Z4408,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1360,Z5441,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z6779 u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u60 Z3068 60),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z579,Z4814,Z579,Z579⟩,⟨(R u93 Z1495 93),(R Z5828 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6893 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3465,(R Z7576 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7716,(R u1 Z40 1)⟩,⟨(R u20 Z1002 20),(R (R (R Z5063 u14 14) u78 78) u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1838,(R (R Z6346 u64 64) u80 80),Z1838,Z1838⟩,⟨Z2749,(R Z7169 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z247,(R (R Z4137 u14 14) u78 78),(R Z7852 u64 64),Z247⟩,⟨(R u20 Z1202 20),(R (R Z5214 u79 79) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2160,Z6564,Z2160,Z2160⟩,⟨(R (R Z2891 u88 88) u104 104),Z7377,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4608,Z455,Z455⟩,⟨Z1395,Z5528,Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z6800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3183 u61 61),(R Z7500 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z607,Z4871,Z607,Z607⟩,⟨(R u29 Z1564 29),(R Z5984 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R (R Z6963 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3550,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3860,(R (R (R Z7747 u40 40) u64 64) u104 104),Z87⟩,⟨(R u93 Z1077 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),(R Z6398 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2775,(R (R Z7219 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4163 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5245 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2219 107),(R (R Z6618 u40 40) u104 104),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z2958 60),(R Z7418 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4747,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1417 60),Z5615,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),(R Z6824 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u96 Z3305 96),(R Z7521 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z784,(R (R Z4911 u14 14) u78 78),Z784,Z784⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6030,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2553 113),(R Z7041 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R (R Z7800 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5123 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R u63 Z2796 63),(R (R Z7270 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4206 u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1336,(R Z5294 u79 79),Z1336,Z1336⟩,⟨(R u107 Z2241 107),(R (R Z6740 u40 40) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u124 124),(R Z7441 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4771 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1473 29),Z5688,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2397 45),(R (R Z6856 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩,⟨⟨Z926,Z4952,Z926,Z926⟩,⟨Z1736,Z6156,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R Z7106 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,(R Z7671 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7699,(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R Z5029 u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u107 Z1811 107),Z6278,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7139,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4114,Z7823,(R Z190 u84 84)⟩,⟨Z1187,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6518,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2862 u64 64),Z7330,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4444,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1380,Z5469,Z1380,Z1380⟩,⟨Z2281,(R Z6784 u80 80),Z2281,Z2281⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7475 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z583,Z4824,Z583,Z583⟩,⟨(R u93 Z1499 93),Z5864,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R (R Z6934 u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7583,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,Z7724,(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1848,(R Z6354 u88 88),Z1848,Z1848⟩,⟨Z2754,Z7183,Z2754,Z2754⟩⟩,⟨⟨Z276,(R (R Z4142 u14 14) u78 78),Z276,Z276⟩,⟨(R u20 Z1208 20),(R Z5223 u79 79),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2176,(R (R Z6572 u40 40) u104 104),Z2176,Z2176⟩,⟨(R u49 Z2901 49),(R Z7400 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z479,Z4656,Z479,Z479⟩,⟨Z1402,Z5547,Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z6806 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z7506 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z614 u80 80),(R Z4878 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5996,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R Z7622 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R Z7769 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1096,(R (R Z5106 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1905 109),Z6406,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R Z7237 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z308,(R (R Z4172 u14 14) u78 78),Z308,Z308⟩,⟨Z1304,(R Z5253 u79 79),Z1304,Z1304⟩,⟨(R u107 Z2223 107),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2965,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R Z4754 u14 14) u78 78),Z512,Z512⟩,⟨(R u20 Z1427 20),(R Z5627 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2356 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4916 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6070 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3978 u14 14) u78 78),(R (R Z7804 u40 40) u104 104),Z141⟩,⟨(R Z1145 u88 88),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6458 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2807 63),(R Z7282 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1345,Z5418,Z1345,Z1345⟩,⟨Z2255,Z6748,Z2255,Z2255⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7446 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z567,(R Z4777 u79 79),Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5763 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2448,(R (R Z6860 u40 40) u104 104),Z2448,Z2448⟩,⟨Z3385,Z7554,Z3385,Z3385⟩⟩,⟨⟨(R Z932 u84 84),(R Z4971 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,(R Z6186 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R Z7112 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,(R Z7675 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R (R Z7707 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z994 20),Z5040,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1821,(R (R Z6302 u80 80) u88 88),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R Z7148 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4129 u14 14) u78 78),(R Z7831 u64 64),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z5173 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨Z2867,(R (R Z7354 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4482 u103 103),Z406,Z406⟩,⟨Z1384,(R Z5483 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2297 45),(R Z6788 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7487 u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z590,Z4833,Z590,Z590⟩,⟨(R u29 Z1509 29),Z5966,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),(R Z6943 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R (R Z7589 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,Z7734,(R u65 Z64 65)⟩,⟨(R u20 Z1014 20),(R (R Z5089 u14 14) u78 78),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1858,(R (R Z6372 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2764,(R (R (R Z7194 u40 40) u80 80) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z286,(R (R Z4151 u14 14) u78 78),Z286,Z286⟩,⟨Z1217,(R Z5233 u79 79),Z1217,Z1217⟩,⟨Z2181,(R Z6600 u64 64),Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R Z7406 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z489,(R Z4734 u79 79),Z489,Z489⟩,⟨Z1408,(R Z5562 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z7510 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4894,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R (R Z7010 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R (R Z7773 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z5111 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1930,(R (R Z6420 u40 40) u104 104),Z1930,Z1930⟩,⟨Z2783,Z7246,Z2783,Z2783⟩⟩,⟨⟨Z318,(R (R Z4176 u14 14) u78 78),Z318,Z318⟩,⟨Z1322,(R Z5272 u79 79),Z1322,Z1322⟩,⟨(R u107 Z2231 107),(R Z6652 u64 64),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z2982,(R (R Z7430 u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z534 u43 43),(R (R Z4759 u14 14) u78 78),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u96 Z1440 96),Z5648,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2361 109),Z6839,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4924 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6110 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3994,(R (R Z7808 u40 40) u104 104),(R u20 Z160 20)⟩,⟨Z1154,(R (R Z5136 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1975,(R Z6472 u88 88),Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7293 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z358,(R Z4340 u103 103),Z358,Z358⟩,⟨Z1352,Z5424,Z1352,Z1352⟩,⟨(R u60 Z2259 60),(R (R Z6756 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3054 60),(R Z7454 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z571,Z4799,Z571,Z571⟩,⟨(R u93 Z1487 93),Z5779,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2460 u40 40) u64 64),Z6869,(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3422,Z7564,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z941 20),Z4977,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1759,Z6210,Z1759,Z1759⟩,⟨Z2628,(R Z7116 u88 88),Z2628,Z2628⟩,⟨Z3688,(R (R Z7681 u64 64) u88 88),Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32631 ok32631)
