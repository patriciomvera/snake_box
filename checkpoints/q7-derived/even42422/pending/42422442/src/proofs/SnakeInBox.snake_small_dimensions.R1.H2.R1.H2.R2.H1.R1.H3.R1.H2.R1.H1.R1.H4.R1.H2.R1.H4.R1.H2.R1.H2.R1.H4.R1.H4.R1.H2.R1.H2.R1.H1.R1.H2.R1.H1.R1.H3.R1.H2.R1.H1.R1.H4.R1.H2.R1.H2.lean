import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 15973269542) (lf 57349)) (node (lf 156136825651220) (lf 1008911880586788928) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564843) (lf 9298113868637915480104) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 1130538757541249062) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 1071957877390245924) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 7822194185559232315408) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565910645915652) (lf 9298167915131978907694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 134156391768180) (lf 1892455) (lf 1892455))) (node (node (lf 3154239499) (lf 1008895936393117712) (lf 140753461870660) (lf 3154239499)) (node (lf 25841409253391) (lf 7895981166252251250712) (lf 25841409253391) (lf 25841409253391)) (node (lf 183623811121166) (lf 137997836746760) (lf 183623811121166) (lf 183623811121166)) (node (lf 16443662547) (lf 1099009160089862152) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087250813074) (lf 954870334661230632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 1044920335634071572) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 134150351650836) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3522869) (lf 129755526299716) (lf 1597587)) (node (lf 319523) (lf 963886874261880899) (lf 319523) (lf 319523)) (node (lf 499765) (lf 8264952087519248678956) (lf 499765) (lf 499765)) (node (lf 1585320401323098192) (lf 138001863278660) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10268778629) (lf 3482023) (lf 9076626837863919976486) (lf 10268778629)) (node (lf 101716168335497) (lf 9297969740255699828752) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564253893) (lf 7896161325630509187124) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 6789068426640514777096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1099005860212703312) (lf 1187857)) (node (lf 385069) (lf 864774695634255896) (lf 385069) (lf 385069)) (node (lf 14430150867) (lf 10403020812) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 17181016076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 7822338308443889827870) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248813248) (lf 108861718052886) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 2097232) (lf 13221568645)) (node (lf 99517145063557) (lf 684626311821590544) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3359103) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 7181033515) (lf 8265096187314162008080) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 1008922871206674486) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 127552476479496) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731948680) (lf 774706001822973982) (lf 1108016364713328728) (lf 9731948680)) (node (lf 532497) (lf 8265105198911463276568) (lf 532497) (lf 532497)) (node (lf 102762974726248130400632852) (lf 130852286726156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 129751902421006) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945346069) (lf 1008901980485435427) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 16846258284) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 9076626829067826954262) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 16376512628) (lf 2617434119)) (node (lf 96218610196615) (lf 9297870661063897497616) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 1008901980485500974) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1044953871208480856) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 1071984267011883064) (lf 95117487743109)) (node (lf 130303739125925) (lf 6346436649659320827928) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 8265105227498765598796) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 9002758780282980319240) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425491) (lf 1008893184392585246) (lf 5704425491) (lf 5704425491)) (node (lf 93091568025198314593337380) (lf 7084324430306089467934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 130852286742542) (lf 1761367) (lf 1761367)) (node (lf 7852466233) (lf 1108016359747272718) (lf 7852466233) (lf 7852466233))) (node (node (lf 119307280507017) (lf 105557613084726) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565532881064) (lf 864783491727278120) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 1108016360284143638) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 108863999754296) (lf 1138821)) (node (lf 1288063580368977934) (lf 1135012667535679552) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1466523) (lf 6641611587432091074604) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 138001057972280) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740061028098951421958) (lf 3318163) (lf 8707908128071660404772) (lf 9740061028098951421958)) (node (lf 2751766537) (lf 783705503623921680) (lf 2751766537) (lf 2751766537)) (node (lf 15369674949) (lf 963869282075590708) (lf 15369674949) (lf 15369674949)) (node (lf 7986798631) (lf 1130538762775740532) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 1134986279256612880) (lf 1107994367903793222) (lf 96216999387275)) (node (lf 131403384971407) (lf 783709901670432792) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 1130533257969762312) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 81373255860236) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1008898681950724136) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9297969747952281223198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 138004682407956) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 8707691946493453205524) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 17181474884) (lf 1409359877)) (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 1024061) (lf 954857684640120876) (lf 1024061) (lf 1024061)) (node (lf 141302345490649) (lf 1062957274601717828) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11342585993) (lf 3424633) (lf 130853024432166) (lf 11342585993)) (node (lf 128105521160357) (lf 1008885487811084304) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564253833) (lf 9298122882434240004148) (lf 14564253833) (lf 14564253833)) (node (lf 15638257833) (lf 82472499068936) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973577) (lf 954852741401444376) (lf 140753326932048) (lf 1140973577)) (node (lf 4362461201) (lf 1134990677303017496) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 972854491232206860) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118207768879239) (lf 1008900885470511148) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 7896161313535881281566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 12349300792) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 129752439291926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 134154915053656) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 7895891089861657165840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516143) (lf 8265105209906579554348) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 138003205521488) (lf 1925351) (lf 1925351))) (node (node (lf 3020005387) (lf 3473791) (lf 1044936275599687736) (lf 3020005387)) (node (lf 11745452171) (lf 9298167898639304491024) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1135030259721961526) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 135249057988616) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570224147) (lf 810734798842003486) (lf 1071986469256396904) (lf 5570224147)) (node (lf 12148170899) (lf 6420223629252828135454) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1130538755796418572) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577872086) (lf 17181032462) (lf 16577872086) (lf 16577872086))) (node (node (lf 31337759285257) (lf 1135002774548742190) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 783718697763455016) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272217) (lf 16846323828) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 1071965573032230934) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 17181868148) (lf 10134560903)) (node (lf 1035923583082487970) (lf 756683905859649552) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1130538760896692312) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 79169333936144) (lf 9003074058645175894072) (lf 774698310208405636)) (node (lf 130303739076749) (lf 7084306412609045069848) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9298167936022699835476) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 7969822176946659196936) (lf 16040935654) (lf 16040935654))) (node (node (lf 3556941829) (lf 1135014319085289502) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740181) (lf 8264916051025648255006) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1130485979774369812) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 675621313334919188) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 117653516083254) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845361676440) (lf 1008898681950617640) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056403) (lf 1130504672680280102) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 108862657576996) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 129754720993336) (lf 1138823)) (node (lf 105014031999119) (lf 963882476215304259) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 7895990184446622285868) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 130854233006136) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731907719) (lf 3490145) (lf 1153049058962374692) (lf 9731907719)) (node (lf 57727112224777) (lf 8264925050528321617936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 7822284277342989189172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 9076897071433748742214) (lf 96217938911371)) (node (lf 855780147877691534) (lf 7895990173451506008088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223437) (lf 1130537656016338952) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 107761535320076) (lf 7852679221) (lf 7852679221))) (node (node (lf 30238247673863) (lf 783720896249823267) (lf 30238247673863) (lf 30238247673863)) (node (lf 9002857885867424645268) (lf 963857187447685150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636552766) (lf 1044916484390387732) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 129755660517446) (lf 2483134469)) (node (lf 29140078370853) (lf 1135030262339436640) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 7527136367765052981292) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 1130537660042870852) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3219847) (lf 1071975469710770214) (lf 1006739467)) (node (lf 1044936279962468516) (lf 7896071233846752313360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15637979273) (lf 963875879145439286) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 675614716265152520) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 1008889885857701912) (lf 1108019656671526992) (lf 44531361882121)) (node (lf 3020234769) (lf 8265006119719660945432) (lf 3020234769) (lf 3020234769)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 1153040261258608652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7895918115861830975622) (lf 810743601377476654) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 9298122870339612098590) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 16845946950) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 9076536757075279380502) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3260743) (lf 15973810280) (lf 1105927)) (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7084360467899201519662) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 138004547862608) (lf 1990891) (lf 1990891))) (node (node (lf 5167521805) (lf 734170311808974864) (lf 1107986671322398776) (lf 5167521805)) (node (lf 3020251173) (lf 6641539518842936737816) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 9298077853035035983936) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 864777994370547742) (lf 9076897090125446414440) (lf 14161191059)) (node (lf 1482805) (lf 7527028273677414498334) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 738675560569667598) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913385) (lf 9076626824669780443150) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330573028832560988180) (lf 918841538447507508) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 8264925063722461151272) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 828752501791981604) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 1062931982679932950) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 1384489) (lf 7895963147455695224848) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7896125293534955274286) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 918813493921341456) (lf 9076897063737167347768) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 8264898033328603856920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 10402988040) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040902830) (lf 882780299124572168) (lf 16040902830) (lf 16040902830))) (node (node (lf 117108257235091) (lf 810740302842593320) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 7084333437505344225310) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788998) (lf 747682760227078164) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056435) (lf 91269397528596) (lf 2056435) (lf 2056435))) (node (node (lf 7969822186296669536392) (lf 138549404860470) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 8265006128515753967656) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 91269867634726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 15973253156) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 17181376568) (lf 1204363)) (node (lf 999903581552459926) (lf 1008918479804039244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 140754334187576) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432581) (lf 3309923) (lf 828753596270444582) (lf 84122371432581)) (node (lf 57728185999369) (lf 7527082309176361648144) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 7822338320538517733428) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 783715955561054232) (lf 1098997064119550032) (lf 783705509597364358)) (node (lf 1071961176664227982) (lf 7084360455804573614104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 129751768203276) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650327047) (lf 94568939175980) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 7822284265248361283614) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 85222218137622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249042656) (lf 9002983966861419020308) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 15838576720) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 6198790635077291409424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 9298023798844391161900) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1044943975603830854) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3441021) (lf 9076843010646034153510) (lf 11476770955)) (node (lf 1400875) (lf 7896125277042280857616) (lf 1400875) (lf 1400875)) (node (lf 127556637982856) (lf 963882476215304246) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 91268592222216) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724123619464) (lf 756694358199435294) (lf 9076843038133824847960) (lf 79724123619464)) (node (lf 368657) (lf 9298077831044803428376) (lf 368657) (lf 368657)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 974935) (lf 90169483231246) (lf 974935) (lf 974935))) (node (node (lf 963857191810515078) (lf 864786790463569966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558569) (lf 774711498508697640) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564384981) (lf 16846094424) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 828744800177422358) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 15973843052) (lf 4764803079)) (node (lf 30239724199943) (lf 7526983229984559317008) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744825) (lf 864786790262161454) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 138005084799056) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 756694357259911184) (lf 1071975470918729784) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 7822131139562495524888) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947140) (lf 8265105220901695832128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 747672310303211528) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 140753999085686) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9297915704756752678942) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 891797947900542990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815033) (lf 8560262105793049591822) (lf 7986815033) (lf 7986815033))) (node (node (lf 84122774184073) (lf 1008913530995081268) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 7527082322370501181480) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 972867689868099620) (lf 1810635) (lf 1810635)) (node (lf 3490067) (lf 8560262110191096102934) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 9076545771971115532324) (lf 13356032135)) (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265096203806836424750) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 130857722667116) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 954842291477438480) (lf 130855037698116) (lf 2080514063)) (node (lf 1433647) (lf 774702702415675416) (lf 1433647) (lf 1433647)) (node (lf 5436399631) (lf 1130494775062216712) (lf 5436399631) (lf 5436399631)) (node (lf 893009) (lf 140746615816200) (lf 893009) (lf 893009))) (node (node (lf 117110136316053) (lf 918826688060915747) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 891797948303196180) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585662906428) (lf 118757188632596) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 8265060171711282511912) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 130853025046566) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 101166210285606) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 134151559610406) (lf 90119)) (node (lf 156136825651212) (lf 1008911876090257472) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564827) (lf 8265105207707556298792) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933))) (node (node (lf 9739988966106397196292) (lf 3473755) (lf 9076626836764408348708) (lf 9739988966106397196292)) (node (lf 57728185999399) (lf 7895981161854204739600) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295867589) (lf 864790088797044788) (lf 14295867589) (lf 14295867589)) (node (lf 7047274567) (lf 138005085798516) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154370575) (lf 1008885487811190800) (lf 1153056757691367492) (lf 3154370575)) (node (lf 11142112669538808283150) (lf 8264916047727113371672) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 183623408467982) (lf 972862740790706184) (lf 183623408467982) (lf 183623408467982)) (node (lf 16443662515) (lf 1108016359344619528) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 963862685005709347) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 7822230222052832739358) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 1130531059751780372) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527069) (lf 135249863294996) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 15973515332) (lf 7158066364012550996100)) (node (lf 352291) (lf 1008922871206674499) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802136) (lf 1130522266879852612) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 11342520453) (lf 3252619) (lf 7305793449980110340134) (lf 11342520453)) (node (lf 128105521160359) (lf 864770297587744784) (lf 128105521160359) (lf 128105521160359)) (node (lf 15637995717) (lf 8265096207105371308084) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 666607517010395144) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 864774695835664408) (lf 1108013059601662032) (lf 9346855575561)) (node (lf 4362461225) (lf 918817891968008216) (lf 4362461225) (lf 4362461225)) (node (lf 16309199059) (lf 738675560435449868) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 9002749775282748817420) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 7896125284738862252062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 16845668388) (lf 5973401685) (lf 5973401685)) (node (lf 141304157438144) (lf 10066984982) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 127557845188696) (lf 10000375941)) (node (lf 125906229469349) (lf 7084234350616960499728) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 7896161321232462676012) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1071964475802288184) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 9298113855443775946768) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 1135023662652096566) (lf 630859) (lf 630859)) (node (lf 68726792478765) (lf 129751499767816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731932296) (lf 878296495940796446) (lf 140753462034520) (lf 9731932296)) (node (lf 11215908652483279650832) (lf 9298122867041077215256) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 102762974726246480931749908) (lf 138004682342412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 15973072910) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 8264916056523206393896) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272277) (lf 1949851) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 16510730358) (lf 4764917767)) (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 1135002771930923054) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1130531064315183192) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 9003056044246666379320) (lf 112709673787525)) (node (lf 130303739125901) (lf 6420223625954293252120) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 9298167931624653324364) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 9076545756577952743432) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3556974613) (lf 1008913529518686238) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 138004682358798) (lf 48934106587207) (lf 48934106587207)) (node (lf 7047159865) (lf 1153056754067488782) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007063) (lf 112161125400630) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532881048) (lf 918826688061030440) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056415) (lf 130852890828836) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 9076897045045469675542) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 12348686392) (lf 1204357)) (node (lf 157234323775510) (lf 954875282128011340) (lf 157234323775510) (lf 157234323775510)) (node (lf 2056371) (lf 783720896786710572) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130522266074546232) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740061028098951421956) (lf 3375457) (lf 1071984265669705764) (lf 9740061028098951421956)) (node (lf 7046766629) (lf 7084333429808762830864) (lf 7046766629) (lf 7046766629)) (node (lf 14295801989) (lf 1008905279020384308) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 1135014318145765392) (lf 8560262136579375169606) (lf 87420906365063)) (node (lf 105015105872015) (lf 7084333434206809341976) (lf 105015105872015) (lf 105015105872015)) (node (lf 794705) (lf 130852286693384) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 666609716033650700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238247673875) (lf 1008913530189774888) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 864777994169139230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 1130537656821645332) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 1071957876316504084) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 13288210502) (lf 2483101701)) (node (lf 1400995) (lf 1008923970718318659) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 963864884029079596) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1130533261996294212) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11342651529) (lf 3449251) (lf 140748629082150) (lf 11342651529)) (node (lf 128104447385737) (lf 1134986279256506384) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637995657) (lf 9298167918430513791028) (lf 15637995657) (lf 15637995657)) (node (lf 15638241449) (lf 6124994647185017716744) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898505) (lf 954846689523949592) (lf 134156391448656) (lf 44531361898505)) (node (lf 532527) (lf 7527136356769936703512) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 828747552983023628) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 130851279601676) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532435) (lf 1008900880973979692) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 13154607172) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 15973138454) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 135254426697816) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 8264825971336519286800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516127) (lf 9298122878036193493036) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 127553751547984) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 3506559) (lf 1062950674377605176) (lf 5167489035)) (node (lf 15772016811) (lf 6198817661073102192664) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7822338327135587500096) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 17180983304) (lf 7315497005) (lf 7315497005))) (node (node (lf 10109185075051545919507) (lf 89620801306654) (lf 1153051262549065832) (lf 10109185075051545919507)) (node (lf 16308936883) (lf 6641584558137745408030) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 698139315632504846) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259798) (lf 6125057700878335901710) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 1135002771931029550) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639465) (lf 7084333443002902364200) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905638552) (lf 16510050422) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326217) (lf 9002902903167637831702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 17181884534) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 864770297587589136) (lf 1153051259327840312) (lf 918813498284261508)) (node (lf 130304812884109) (lf 7527028270378879615000) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 9298167937122211463254) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877742) (lf 8707691939896383438856) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5704687637) (lf 774711505823563816) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025331) (lf 9297933719155262193694) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 10403086356) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693418338057388088) (lf 7969669061156398088212) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 117660831105078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 1134999473396039720) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 882796796832153638) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 11006509092) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 15973417016) (lf 1204359)) (node (lf 122606218043535) (lf 963882483530252364) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150015983770) (lf 8264925065921484406828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 138004682702904) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325703) (lf 3514795) (lf 1108016361223667748) (lf 92919001325703)) (node (lf 3825541129) (lf 9297942718657935556624) (lf 3825541129) (lf 3825541129)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9076428662987640897544) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 878294296514854936) (lf 1044953867785797712) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 8264925054926368129048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 1130538755527983112) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566549) (lf 9395896332) (lf 8389566549) (lf 8389566549))) (node (node (lf 47830433718279) (lf 783720904101576748) (lf 47830433718279) (lf 47830433718279)) (node (lf 31339772796967) (lf 1008893184392478750) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 747682760361295894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3129406) (lf 1107966880113098772) (lf 3129406) (lf 3129406)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 135253218738246) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 1135030259721961539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 7822284272944942678060) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668572) (lf 1130538759554515012) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5033271307) (lf 3375485) (lf 8707908129171172032550) (lf 5033271307)) (node (lf 1044928033423917192) (lf 8265006115321614434320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638143113) (lf 1008911876090232886) (lf 15638143113) (lf 15638143113)) (node (lf 15906726059) (lf 7969669054559328321544) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 1008913529116033048) (lf 140753863868496) (lf 5435957261)) (node (lf 368681) (lf 9298023787849274884120) (lf 368681) (lf 368681)) (node (lf 46734814781461) (lf 891797947766325260) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041811574325428) (lf 9003074034455920082956) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 963857191877664914) (lf 95668450803758) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 31339772813353) (lf 9298167906335885885470) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 1269840) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 134155988795496) (lf 1006706695)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 105565935485086) (lf 7527082325669036064814) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925315) (lf 15973179472) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 684626312694005776) (lf 140749837041720) (lf 42334217707533)) (node (lf 3020251149) (lf 711652307632373784) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 9076536749378697986056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 918823944785068062) (lf 1099009166800748652) (lf 12013723795)) (node (lf 64325255864371) (lf 7822176178857304195102) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 747682759824424974) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913369) (lf 972855590743834638) (lf 7986913369) (lf 7986913369))) (node (node (lf 84628054252196339615170568) (lf 954862087988478004) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 9297942731852075089960) (lf 4362543129) (lf 4362543129)) (node (lf 190221686292554) (lf 882795697320525860) (lf 190221686292554) (lf 190221686292554)) (node (lf 3195149) (lf 130851950690326) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1108013062084804712) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401540) (lf 918823943845543952) (lf 1153056756886061112) (lf 918828891648401540)) (node (lf 1062952877763674252) (lf 9297915701458217795608) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 738675560167014408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 972852292208951304) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283283) (lf 92362600939555) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 7527055295275178770462) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617969311018801217558) (lf 828747553519894548) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056427) (lf 101165002326036) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 138546787147830) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1414164371881738282) (lf 9298023796645367906344) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1810525) (lf 972868789379727398) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 134151425392676) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 13153992772) (lf 1335435)) (node (lf 999903581552459918) (lf 1135019267223158860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532541) (lf 7527082324569524437036) (lf 532541) (lf 532541)) (node (lf 123160269340830) (lf 891820488761327684) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 92918464454789) (lf 3285391) (lf 8560118003799113007142) (lf 92918464454789)) (node (lf 101716168335525) (lf 7822230214356251344912) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 7896125296833490157620) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 6124958618387998687240) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 810737553325326360) (lf 1108004263508508752) (lf 783713206245908618)) (node (lf 3154485289) (lf 7527082313574408159256) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 15973056524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 864785690750451747) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 7896071241543333707806) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1044920335768289302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042624) (lf 9003074038853966594068) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 1949776) (lf 9463472261)) (node (lf 99517413531813) (lf 6346364587667236257808) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7822338316140471222316) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1130531063107223622) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3473789) (lf 1099009162103128102) (lf 13624254603)) (node (lf 3154485291) (lf 8265060158517142978576) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874094915720) (lf 1008918473160097846) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 101164197019656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 756691603313459230) (lf 1071986468182655064) (lf 79724123619464)) (node (lf 4362412049) (lf 7896161310237346398232) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605)) (node (lf 974903) (lf 101164599672846) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 918829992434565166) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 7084324435803647606824) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441764505) (lf 15570526312) (lf 119311441764505) (lf 119311441764505)) (node (lf 3514795) (lf 7969822184643240591382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 134156257230956) (lf 1543626759)) (node (lf 56628540203047) (lf 7822131135164449013776) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197728441) (lf 918829986595913774) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 135250333057104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 756683906732064784) (lf 9002983986652628320312) (lf 95117487743115)) (node (lf 7315234853) (lf 7895918115857467949080) (lf 7315234853) (lf 7315234853)) (node (lf 100344237589254090412032012) (lf 9298122889031309770816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 7969741112153366380552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 963859941058854942) (lf 1153056760912593012) (lf 1220629)) (node (lf 64325255864341) (lf 6420241643651337650206) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 85221681266702) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986683961) (lf 1071975468100157454) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462613) (lf 1135006073083625524) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 7822230227550390878248) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056413) (lf 1044925283906158628) (lf 2056413) (lf 2056413)) (node (lf 3522835) (lf 1071975468637028374) (lf 3522835) (lf 3522835)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 1153012775078117412) (lf 7305658333200028598407)) (node (lf 3825541159) (lf 774698304369164304) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 9298113871936450363438) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 138004683128940) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 1098986069003206724) (lf 3154255887)) (node (lf 3154468903) (lf 7084324427007554584600) (lf 3154468903) (lf 3154468903)) (node (lf 183623811153990) (lf 828747552714588168) (lf 183623811153990) (lf 183623811153990)) (node (lf 860241) (lf 8560262102494514708488) (lf 860241) (lf 860241))) (node (node (lf 117110136283269) (lf 918826693899681832) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 85222083919892) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585126035516) (lf 127553281785876) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 9298077839840896450600) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 138004682555430) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 11140726822) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 135251071254566) (lf 77978150488493595035746308)) (node (lf 1279072875734794252) (lf 1008913531800387648) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 2056383) (lf 9298122875837170237480) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 891813891691561016) (lf 761933) (lf 761933))) (node (node (lf 9740061023700435124228) (lf 3490139) (lf 7305793448880598712356) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 8264916043329066860560) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 918833285130797108) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 138005220016246) (lf 7047274535) (lf 7047274535))) (node (node (lf 81604190059559036492267526) (lf 1008913528579162128) (lf 972886377069412422) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 9297933715856727310360) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 1044920334828765192) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1153056753664835592) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 963877533915988008) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1130533258775068692) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 17181081620) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3408183) (lf 134153572876356) (lf 1089541)) (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 499757) (lf 864785690750533676) (lf 499757) (lf 499757)) (node (lf 193520556802128) (lf 1044942876092203076) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 92919001391241) (lf 3375481) (lf 8560172046994641551398) (lf 92919001391241)) (node (lf 128104447402121) (lf 918813493921497104) (lf 128104447402121) (lf 128104447402121)) (node (lf 13356277897) (lf 9298113875234985246772) (lf 13356277897) (lf 13356277897)) (node (lf 860263) (lf 7969660047360073564168) (lf 860263) (lf 860263))) (node (node (lf 1140973581) (lf 918817891968114712) (lf 140753058463824) (lf 1140973581)) (node (lf 3154452497) (lf 963853888912801816) (lf 3154452497) (lf 3154452497)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301511) (lf 954857689941966892) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 8265060166213724373022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 11141341222) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 118757322850326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 129756868477016) (lf 11074117765)) (node (lf 99517413499013) (lf 7526956208386795044880) (lf 99517413499013) (lf 99517413499013)) (node (lf 516151) (lf 8265096202707324796972) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3408255) (lf 1071965575313932344) (lf 1155085)) (node (lf 11611234443) (lf 8265105194513416765456) (lf 11611234443) (lf 11611234443)) (node (lf 614411) (lf 1008923970718318646) (lf 614411) (lf 614411)) (node (lf 7315693645) (lf 15973023752) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 783715955963707422) (lf 9076897081329353392216) (lf 1204243)) (node (lf 1466419) (lf 9298167903037351002136) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1098963530625744908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259798) (lf 134149948997646) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 1008901980485607470) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 9297933724652820332584) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493337) (lf 2056430) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227913) (lf 891795194960723990) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 2097390) (lf 4765048839)) (node (lf 127004935774343) (lf 6420223621556246741008) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441906360) (lf 7527136368864564609070) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1130533263338471512) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 9076843020541638803512) (lf 112711552868493)) (node (lf 103915460010125) (lf 6641584554839210524696) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 8265105231896812109908) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1153012773199069192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704458261) (lf 1134996726899245086) (lf 5704458261) (lf 5704458261)) (node (lf 93091568025198314593222676) (lf 7822194193255813709854) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 1098963530759962638) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825560) (lf 82473304375316) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715094446217) (lf 116559171977270) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716906541208) (lf 954855485616865320) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826971) (lf 1107975678689460260) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 91270471270436) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 118759604551736) (lf 1335429)) (node (lf 157234323775502) (lf 954875276826345539) (lf 157234323775502) (lf 157234323775502)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130531062167699512) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432583) (lf 3408225) (lf 9003056033251550101540) (lf 84122371432583)) (node (lf 31338833158153) (lf 7822203192758487072784) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369543813) (lf 1135006070465806388) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 140753998405750) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 734173610880778264) (lf 9002983994349209714758) (lf 96216999387271)) (node (lf 131403384938639) (lf 7527055291976643887128) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 138004682309640) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 8707529812508821061644) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 1134999476013858856) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 918821190502891550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1130538756333289492) (lf 135804653068487) (lf 135804653068487)) (node (lf 3129462) (lf 9002839851673342902292) (lf 3129462) (lf 3129462)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 118760544075846) (lf 4630585349)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1008900880973873196) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 130855038312516) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 6198790635083801870468) (lf 3506553) (lf 8560262118987189125158) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 7527136352371890192400) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638143173) (lf 918839882200645686) (lf 15638143173) (lf 15638143173)) (node (lf 128108541542568) (lf 6789077433839769534472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957263) (lf 954870333587488792) (lf 135255903092816) (lf 5435957263)) (node (lf 385041) (lf 7822284261949826400280) (lf 385041) (lf 385041)) (node (lf 8929188018558074372242) (lf 1130504670935449612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 140746884251660) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532423) (lf 1008913530458210348) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 9298113863140357341214) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288981) (lf 16845930564) (lf 6510288981) (lf 6510288981)) (node (lf 3260675) (lf 135249997512726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 17181638744) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 9297843639466133225488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 138004279394384) (lf 1892547) (lf 1892547))) (node (node (lf 1140957189) (lf 3539327) (lf 130854232391736) (lf 1140957189)) (node (lf 8633859947400709554314) (lf 6346391613663047041048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 7896125303430559924288) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 7969732104954111623176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 86865915330590) (lf 1108016365787070568) (lf 10134659219)) (node (lf 16308920467) (lf 756691602441043998) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 698140415144149006) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577773782) (lf 828740402130911246) (lf 16577773782) (lf 16577773782))) (node (node (lf 48932092846101) (lf 98966985687092) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 7527055300772736909352) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 16846340214) (lf 761939) (lf 761939)) (node (lf 3457291) (lf 972859988790345750) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 1035920284480454790) (lf 7527028265980833103888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 614467) (lf 9298023799943902789678) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 130857454231656) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 864780748316999696) (lf 1108016362565845048) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 7822176175558769311768) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 698134917183275016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877742) (lf 1071957875511197704) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 878296496611885096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 6641611579735509680158) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 16845537300) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 8707538824106122330132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 123151745310774) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 7527136365566029725736) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 891803996086911014) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 127554355527716) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 134152767569976) (lf 1335431)) (node (lf 855771350710796430) (lf 1008918477656555596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778631) (lf 3539297) (lf 1153055656032239652) (lf 10268778631)) (node (lf 7046897705) (lf 810727101388193808) (lf 7046897705) (lf 7046897705)) (node (lf 5839052807) (lf 8265006135112823734324) (lf 5839052807) (lf 5839052807)) (node (lf 16577847527) (lf 5534662808028219293704) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 774708756306296856) (lf 1062968266563715152) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 9297942723055982067736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448785) (lf 140747891343368) (lf 5436448785) (lf 5436448785)) (node (lf 8389566517) (lf 118756651761676) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 878297596391964716) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930791) (lf 1134993975837900830) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 1130511268676403222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636552766) (lf 140747421122580) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 14496235600) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668568) (lf 108862053679174) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9814001136676590682123) (lf 3391869) (lf 1071984265803923494) (lf 9814001136676590682123)) (node (lf 1044936279962468488) (lf 9298023783451228373008) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845958852) (lf 1135012667535654966) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040943819) (lf 8707538817509052563464) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 1134996726496591896) (lf 8707908156658962727000) (lf 5435957257)) (node (lf 4362444817) (lf 7896125281440327368728) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610181) (lf 85221547048972) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1153056753933271052) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 95662008352814) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813337) (lf 6420241649148895789096) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565912) (lf 2056272) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3416479) (lf 1071947980845924374) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 135255500439656) (lf 1543577607)) (node (lf 30239724216359) (lf 711647909585862672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7896017207143898185774) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 16846274640) (lf 1925283) (lf 1925283))) (node (node (lf 3020005381) (lf 734173610343907344) (lf 8560262128882793775160) (lf 3020005381)) (node (lf 7315234859) (lf 7084261376612771282968) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1153011673687425032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 918821190502998046) (lf 140753462198380) (lf 14161207443)) (node (lf 64324987412501) (lf 7895963155152276619294) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 828747553117241358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 130851413819406) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832560988168) (lf 1008905279020367907) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 810740295527727144) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1107967979624726550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 1071947981785448484) (lf 11208417415)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 9298077843139431333934) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 918841536031588368) (lf 9002902928456405270596) (lf 1171471)) (node (lf 8707709974640019669132) (lf 6420241640352802766872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 1130493675550572552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315726417) (lf 130851011166216) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516071190661) (lf 92369915920424) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 7822203200455068467230) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 882790749048438804) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072701) (lf 108861583835156) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850651272) (lf 918839888039215168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564861) (lf 7822338313941447966760) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 135250937036836) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 118760409858116) (lf 1597579)) (node (lf 8191210140077751713934) (lf 1135019264605519939) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3408241) (lf 8707691956389057855526) (lf 9731907717)) (node (lf 92919941079177) (lf 7896017190651223769104) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 8265060178308352278580) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 5534689829625983565832) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 89620398653464) (lf 1062977062656868432) (lf 783713206245908614)) (node (lf 4362461229) (lf 8264952076524132401176) (lf 4362461229) (lf 4362461229)) (node (lf 7718215763) (lf 1130484879725854732) (lf 7718215763) (lf 7718215763)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517438318590189256710) (lf 864785697394393132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633258023) (lf 8265006123018195828766) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 1153055654958497812) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 16375513168) (lf 10000343173)) (node (lf 95119098552453) (lf 6420151563962208682000) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 7896125292435443646508) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 130855172530246) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3506557) (lf 1108016361357885478) (lf 11476787339)) (node (lf 3020251147) (lf 9298077826646756917264) (lf 3020251147) (lf 3020251147)) (node (lf 127557845958792) (lf 1135019264605519926) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941613) (lf 9127460872) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 878294296917508126) (lf 9003074076237361938520) (lf 79724123619464)) (node (lf 532521) (lf 8265096191712208519192) (lf 532521) (lf 532521)) (node (lf 102762974726248130400632900) (lf 1062934733606715404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 9530114062) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 954858789453594670) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 7527046293573482151976) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 16846225512) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 8560117995003019984918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 135255768875116) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 7895918111459421437968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 954858784151748654) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 138005219033168) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 878294295977984016) (lf 9076770962947600744504) (lf 112709673787531)) (node (lf 7315234829) (lf 8264852997332330070040) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 9298167925027583557696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 8707610875103090622472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1677893651) (lf 963857187447791646) (lf 1677893651) (lf 1677893651)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 972862741193359374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597337) (lf 1071984264193310734) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507029) (lf 105557411676195) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288604825) (lf 8264952085320225423400) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810587) (lf 1130531060825522212) (lf 1810587) (lf 1810587)) (node (lf 3178773) (lf 9076843001849941131286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3359067) (lf 8560118002699601379364) (lf 1122313)) (node (lf 2751782921) (lf 7084324422609508073488) (lf 2751782921) (lf 2751782921)) (node (lf 11953868503918561476612) (lf 8265105211006091182126) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547813) (lf 1130537662727225452) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 963849490866397200) (lf 140750642348100) (lf 25840603750411)) (node (lf 3154468879) (lf 7527046284777389129752) (lf 3154468879) (lf 3154468879)) (node (lf 1504246260973486094) (lf 882790748243132424) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 202317388120144) (lf 9003056017858387312648) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 810731505810817156) (lf 918841537642201128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 810734797969588254) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 137998642053140) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088509751603462204) (lf 129752305074196) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156134677839884) (lf 963875879145439267) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056381) (lf 7896161319033439420456) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1098969578946330662) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 127554489745446) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 17181229094) (lf 1106053)) (node (lf 1302559) (lf 1135012670153392192) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 1024093) (lf 101165472284728) (lf 1024093) (lf 1024093))) (node (node (lf 9740061028098481635332) (lf 3539291) (lf 8560262117887677497380) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 9297933711458680799248) (lf 3825541157) (lf 3825541157)) (node (lf 13758931077) (lf 954862082686631988) (lf 13758931077) (lf 13758931077)) (node (lf 7986798663) (lf 17181819035) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 1134996725959720976) (lf 130855171915846) (lf 87420906365067)) (node (lf 131403384971431) (lf 6641611576436974796824) (lf 131403384971431) (lf 131403384971431)) (node (lf 663629) (lf 1130531058946473992) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 78074720927756) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813060) (lf 1008898686447255592) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 130852286791700) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 7969822183543728963604) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3424567) (lf 135253084520516) (lf 872488965)) (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 918828887084285996) (lf 8389107757) (lf 8389107757)) (node (lf 193520556769360) (lf 1130531062973005892) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10268844169) (lf 3408249) (lf 1044926379995037734) (lf 10268844169)) (node (lf 101716168319113) (lf 963849490866290704) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143175) (lf 8265105214304626065460) (lf 15638143175) (lf 15638143175)) (node (lf 860201) (lf 8707529810309797806088) (lf 860201) (lf 860201))) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 130857722282064) (lf 44531361898509)) (node (lf 385065) (lf 1008889885857595416) (lf 385065) (lf 385065)) (node (lf 16309215443) (lf 747682759690207244) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 9076626823570268815372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 1008900880973791267) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 9298077834343338311710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 16845684774) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 127553416003606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 15973679192) (lf 13221601413)) (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 118757658394704) (lf 1876131) (lf 1876131))) (node (node (lf 1140957195) (lf 3441023) (lf 972878680488017976) (lf 1140957195)) (node (lf 15772000427) (lf 9298122862643030704144) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 1135024762163740726) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 134149546344456) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 810737553727979550) (lf 1153056759033544792) (lf 1543675923)) (node (lf 3691421747) (lf 6346436652957855711262) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 1130537656284774412) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577872102) (lf 135249460641806) (lf 16577872102) (lf 16577872102))) (node (node (lf 48932092846103) (lf 1008913530592428078) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543157) (lf 6641611585233067819048) (lf 4362543157) (lf 4362543157)) (node (lf 14564368537) (lf 16375832692) (lf 14564368537) (lf 14564368537)) (node (lf 3260681) (lf 8560181045397803286550) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 135256305746036) (lf 9597689991)) (node (lf 783718705347707014) (lf 6641584550441164013584) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 130856380489816) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 89619861782544) (lf 1071986466035171384) (lf 112711552835717)) (node (lf 130304812884133) (lf 756688303906160664) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 9298122900026426048596) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 828737103596027912) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801155093) (lf 1134993975838007326) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 7895981169550786134046) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1107970730014720014) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825528) (lf 6789077440436839301140) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007061) (lf 117658683621430) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 963862685005824040) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728715) (lf 828753601303609382) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 101166076067876) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 127555697705016) (lf 1597573)) (node (lf 1288063580368977934) (lf 954875284275494988) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2056363) (lf 7822203208151649861676) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130533261190987832) (lf 14832804045) (lf 14832804045))) (node (node (lf 92918464454791) (lf 3440993) (lf 9076843009546522525732) (lf 92918464454791)) (node (lf 57728185999397) (lf 7895990169053459496976) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 7527136372163099492404) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 140754334695542) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 711652308504789016) (lf 9076843028238220197958) (lf 96217938927759)) (node (lf 131404458745999) (lf 7822203197156533583896) (lf 131404458745999) (lf 131404458745999)) (node (lf 663569) (lf 1098963530357309448) (lf 663569) (lf 663569)) (node (lf 8389566579) (lf 101164465455116) (lf 8389566579) (lf 8389566579))) (node (node (lf 47830836387863) (lf 1135014319756378152) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 954849988058726430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 10403102742) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636552766) (lf 972858889278717972) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 127556637229126) (lf 1409392645)) (node (lf 1351717) (lf 1135024762163740739) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 1135001672419295276) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 1098986071620747332) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 3187075) (lf 8707836071577133973542) (lf 1138699)) (node (lf 828755251310133384) (lf 7822284257551779889168) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564237449) (lf 954868679756480566) (lf 14564237449) (lf 14564237449)) (node (lf 16040960235) (lf 7305586267904576503816) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957193) (lf 963853888912908312) (lf 17181818960) (lf 1140957193)) (node (lf 4362444841) (lf 7896071238244798824472) (lf 4362444841) (lf 4362444841)) (node (lf 1744981) (lf 882790748511567884) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 8707836057283482812428) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 711652314142883974) (lf 1135001675037114412) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 8265105202209998159902) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 13288824902) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 17181098006) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 6198817656675055681552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 810743594062610478) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 129752774836304) (lf 1892515) (lf 1892515))) (node (node (lf 3020038157) (lf 112163272884259) (lf 1098979471933440056) (lf 3020038157)) (node (lf 1417261) (lf 6420178589958019465240) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 8707601867903835865096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 140753462165608) (lf 12013707411)) (node (lf 1089970077883973778) (lf 7084306415907579953182) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704738771093) (lf 10403037198) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805928259798) (lf 1071957875913850894) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48932092846089) (lf 864790095440904244) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 7895990182247599030312) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 747687708499165220) (lf 761931) (lf 761931)) (node (lf 3522827) (lf 1044917583902015510) (lf 3522827) (lf 3522827)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 7969741127546529169444) (lf 10134610055)) (node (lf 1035923583015338118) (lf 7822176171160722800656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 7822338317239982850094) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138004683096168) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401546) (lf 864770297789153296) (lf 140753461772344) (lf 918828891648401546)) (node (lf 1062952877763674276) (lf 7895963151853741735960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 698139315229851656) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040935598) (lf 9076626821371245559816) (lf 16040935598) (lf 16040935598))) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 783713200205316126) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 738675560972320788) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 90169885884436) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 123158389325878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 7822284270745919422504) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1130512369261789222) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 129753378816036) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 135252279214136) (lf 1597575)) (node (lf 999886538786652302) (lf 1008918473160097859) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 810742494550982700) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375))) (node (node (lf 11342520455) (lf 3162467) (lf 1153056755543883812) (lf 11342520455)) (node (lf 7046766601) (lf 7084360451406527102992) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 9298023803242437673012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 78074452492296) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 774702703288090648) (lf 130856379940944) (lf 711647915559436422)) (node (lf 1071961176664260750) (lf 810731499434704920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 140754333794312) (lf 6510223377) (lf 6510223377)) (node (lf 7852564533) (lf 127552744914956) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 7527136360068471586846) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 891797948437413910) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224555201) (lf 8560262109091584475156) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 15570108496) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 5829855753602429288464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 138001997496390) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9597722763) (lf 3416479) (lf 9003056034351061729318) (lf 9597722763)) (node (lf 1044936279962452104) (lf 7822338300747308433424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118760544960648) (lf 954875276826345526) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943787) (lf 90169080578056) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 1134990677303123992) (lf 9003056061838852423768) (lf 79724190736521)) (node (lf 532525) (lf 8265060162915189489688) (lf 532525) (lf 532525)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 974963) (lf 1071939184215900174) (lf 974963) (lf 974963))) (node (node (lf 963857191877664902) (lf 864786796906020910) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825655861) (lf 6641602578033813061672) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 14496784472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3449251) (lf 9076545764274534137878) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 17181769832) (lf 2617319431)) (node (lf 56628540153895) (lf 7084261372214724771856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1441187619047702584) (lf 8264952088618760306734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 134150821412944) (lf 1990851) (lf 1990851))) (node (node (lf 5167751181) (lf 711647910458277904) (lf 8707836081472738623544) (lf 5167751181)) (node (lf 59926403964941) (lf 7526983234382605828120) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 9298113881832055013440) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161436819) (lf 954852741804097566) (lf 1108019664724607092) (lf 14161436819)) (node (lf 31339638464533) (lf 8264898036627138740254) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 882790748645785614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815065) (lf 140747018469390) (lf 7986815065) (lf 7986815065))) (node (node (lf 10330573028832560971784) (lf 1008905279020490804) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288703145) (lf 7084360464600666636328) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 140747555340310) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 9002758795676143108132) (lf 13355901063)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 7896161322331974303790) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 140754334580840) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 954852740864573456) (lf 1153030369411907652) (lf 25840603766799)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436432455) (lf 747682759421771784) (lf 5436432455) (lf 5436432455)) (node (lf 893033) (lf 1107960283043332104) (lf 893033) (lf 893033))) (node (node (lf 117108257235077) (lf 864783498371137576) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859493557) (lf 7895990176750040891422) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713690646) (lf 1130511268542185492) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585663037532) (lf 9932767252) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1302683) (lf 918839882200670272) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 7896125290236420390952) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130531060959739942) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 17181212708) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 127556503011396) (lf 1335443)) (node (lf 303139) (lf 1135019269370642508) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 107762542051396) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 92919001325701) (lf 3457393) (lf 1071957877524463654) (lf 92919001325701)) (node (lf 128104447402149) (lf 8264952072126085890064) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 9298077846437966217268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 83567380447256) (lf 130857453813840) (lf 783713206178758790)) (node (lf 3154485265) (lf 9297969744653746339864) (lf 3154485265) (lf 3154485265)) (node (lf 5704933395) (lf 698140415009931276) (lf 5704933395) (lf 5704933395)) (node (lf 139104664576181) (lf 135249326424076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546404981246148614) (lf 864785690951942188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258007) (lf 9298023791147809767454) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 130852286808086) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 101165136543766) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 16509747280) (lf 11074084997)) (node (lf 125905692598437) (lf 6641512492847125954576) (lf 125905692598437) (lf 125905692598437)) (node (lf 532543) (lf 8265060173910305767468) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 138004682817606) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3539325) (lf 1153055656166457382) (lf 13624270987)) (node (lf 3154468875) (lf 7896161305839299887120) (lf 3154468875) (lf 3154468875)) (node (lf 127557845942408) (lf 963886874261880886) (lf 127557845942408) (lf 127557845942408)) (node (lf 8389501035) (lf 118756383326216) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731948684) (lf 774708756708950046) (lf 1099009165458571352) (lf 9731948684)) (node (lf 335889) (lf 9298113859841822457880) (lf 335889) (lf 335889)) (node (lf 102762089264516544363790356) (lf 1130533258238197772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 127552879132686) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 954858784151855150) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 7822194198753371848744) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 15838961772) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 8707691947592964833302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3539277) (lf 17181802604) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 963865983540707374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 17181925456) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 774708755769425936) (lf 8707908139066776682552) (lf 112711552835723)) (node (lf 95119232770189) (lf 9297870665461944008728) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 9298113888429124780108) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 1071947979906400264) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3556941843) (lf 1008895937332641822) (lf 3556941843) (lf 3556941843)) (node (lf 93089501971846011145191444) (lf 774706000950558750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 1044920335231418382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852597305) (lf 1099009160492515342) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 105564055535670) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845361676440) (lf 9297969753449839362088) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 1071986463753469974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 8707691955289546227748) (lf 22541666230281)) (node (lf 7046766631) (lf 7527046280379342618640) (lf 7046766631) (lf 7046766631)) (node (lf 11953940561512599404548) (lf 9298122879135705120814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 140754334613612) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497675) (lf 1008885487810928656) (lf 1153049061109858372) (lf 2080497675)) (node (lf 3154436111) (lf 7822194189957278826520) (lf 3154436111) (lf 3154436111)) (node (lf 183623811153934) (lf 85221278613512) (lf 183623811153934) (lf 183623811153934)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691))) (node (node (lf 954846693886673028) (lf 954855490918711336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 7084360459103108497438) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1130522263658627092) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304224719085) (lf 15973122068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156136825323532) (lf 963875879145463872) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564851) (lf 8265096200508301541416) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130537658029604902) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 129753513033766) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p39461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5438c8cd6a6031e6c31a52ff8cfe094297ec5490be14bee35786eaa5f302dc07452f78dfe1caa10dc3fb07ea185c10d52f58c1a1e6a979cad515a20ec456952f1829a06c2977c63f0c821baa976c859116e218a975c6772405433e867912122261d8486450cfa19e44643af90c6a19f1d8c3ae90cea5d31bfc8ef474d816e03b23a4c7490c961d32973c6db0f3146b60fb91ad0be109be114869d04dd4b962269236a5c71004177463788e2182430584908c6b18dc2ea8634906323341f9883d10614b861d392df918e209e4558826a5bb0bbc17b82c501d54b6e22686eaa5b3185c31752d7816e03aa96ac1fb01d54b4e05b8116a5a30da40be52cf84560b140114e578ea2395a966d16b07ba05f2965c68d0dd14b261cc825ea58f113422e50dda58e1d7c3ae90dca58f43c43b19144a58b1a5c37452c388d6019424b52c18eaa1d4c86a52bf809605fa95ec2290d32196a95dd1910f814ae60aa857b0a594ade15382eca56b0be43774e93826604d474952b3a5662a843898a9aa5671c5438c8ac2a5630214402c805255722c43e148179146205a407c80f25560212957c085255b212c955c8af0f81230646088c310d14aa60098019022d4a9e3a88e5ca54b0b0c18852a38e26362a436c8ab10d94a8681f875120791c1632d87710e0a17c2407c46b0442203c425825f0e7e125a94fc68d0d594a760028803115e1e9294dc21f242608e245ac5c30f451ed645a87b52533223431148a991721da43dbc7b7115111fe234847ea52f22bc4255295a52a3ff41398feca52b0a2c13f8fe4a52717742f784ec846b087c11a4a49949229040cd8a368e031dc438052919b9636dc3ab8dbaa51f11a432f847ea51b1f54403528ba07e40dc3ab90348e031c042f852898e4a1e1a943c14d02fd4a1626185f709b503ce0d38619043903be077800901e54a0e307848309d94a06221818d041549fe2238103041949f6390871d0cb549ee39c878c8d9b109c366877a907322444498838843307dc10c52798aea48543fd47898c261e2293bc50b225d061e3b787870f121bfc33a865a83030604005818688cb089c01f867d06f60a9c127446388ca0fd423152758032004c30c81168f571f0c3d4c0050f561ea2939c6b50999127e03b849ea4e31894937c79324db45c444547e991561fa224fc4730b221a6c24f526b84520a8c13652698cc208d2933c69304d9499633786aca4c700640d85261829a06d292fc471044e0134011525d8a4217c292dc67709ca124292cc2c305d91f7e45887de9ac7358c6b085f0908f222442352579162201292ac6ff0e95494e1a883e2a4a3053c2095217829a2036024838503051ece3d9880c818707ec061487b913621ea3fbd2170fed493e34b869f06251cc61b7867d0e061cc2926c23d0045492e30385fb189948f600c81b8a31b48f43fb47fd8f721ff2432d18d10c9492635786e8a48f218445952458d3a09b2921c22904dd49060a981aea47f05340d7523d9186222a91dc17102ee008a91cc6510e5548de1618316a46b183c2ab52338d3648c6239849ea45f486c312522d88e61a7c24f522b84521a7c13752298a4215723eac8a30fa9489e217846090c3230c43047e191361f82912c6ff0e51208630584ec8f7b1ef441052238ede1e22910c8b11081487e34f826c90e3230c438521d8fda22323dcc7b910c9486e8c0888ca43321c490bc8c3116521de4498876a42b1edc43a5213908e222440552118c2613ca907c42d238521e642088b110f1483640e88ab0fdd482e0d381f2a4130b0c8d9520783ee07ec08b52058e2a108c3bc52038d5e1b7a900c3af08b947fe40e88ab117147f63db8827074d47ee34a86e8a3f323044618818a3ef0b0c18951f585861b6411f82eea3e71cec83151f18c7e1d1a8f7d1ef0eba1d7c80651efa01e1d8482151eda02a41243b19052a3d7192c32886e8a3d318fc32086e8a3cf0d141b051e58f7622f28f1c7eb11664786101877b018a1af48e151df8d2a1d1a8eec8b323b711143dfc7bf11821e4a44fc7b9113d468621291a0a3b30edc8cc51d7a2e222ca8eac8c523a746048dc51d1885a11728dcc4212371473e21691cd87ba11728e5c3d922d14726115822d0825471e21f91c5a382115a8e1c2c305e547063f98792a37f1d543a9900ca37b1dbc21a86db0f1546ee3df8823074d46e630387150ef146de8cd8456a36b20dc3f6c8b70fd946ce11d91b188620bb28d7c113043546b60aa8218903722dc40d51ab88ea11dc2f851a9868e0d8a8d3c5a30a3615028d2c51b0ae9468e1b3919ea343181c364877aa33f0b0c2188412a33b181c100519ba30220da8ccc347074d465e3038778a32b05e40fa519390064646457880e8de3040c8bc46ef8dde1924378411d81f245e208dc11b0022047241dc7bd1075463e39d878e912f1cec3c647a78f4e225c31e518d9142232240ac8a11029462e0bc81eea31311343cd5187829a008a8c2c1f70435460e2908558a30322dc45a517f80ce045a8bec83522f7230c3fb5179889645de3c99175841a45ce46587ff91261ffa8b8c8c3118145be06282f2a2db230446487bf0f7222cc432877b0b9e13fa8b5c3d722d310ac22e516788620bba3f9c8c1118620d23ddc7bb0fe545962858624a2c717ec20d8200a2c310f4105515f815607d28aec4c709d5) (q (ReplayFast.packedGroup 6 0x93a9e4c42d08ba4f1e20082f2a78b19fc12653c380d2077c0564809807e09223f0c7e110114f06342828504b913d602b828526d913be27785d909e94efe9a293bd803206d29d6c03727594d16345806523224d1412e53bb861a1a649215387829a4e1c978480f861a203a9b5c06326d502e617186b301714ee62b593b78c461f6c44653b5a44211fa9d8c2cb0cb54e862a984909fd3192436e40b981720b3279ccf3927624e842558fe8a76747a494f53b189f23faa9d7c68d27554eb629b847ca75719b435653a98cee12429d3c37d0aa94e9641687eaa7471a5c91853a1a73a3fb29cfc6090aad4e7637d8feaa737182c275539982e60562461c03311854e5e37f9376a72b199c2405369832a125a9abc2ff04b941f62f08632a0db113c10a48af915e41f413f906ca66300cc34188c326574cac24b53298aae179c276531f8bc218ba968c617042d4b0605887a8a51313240614dd79baa375c2f85285877e0f2c5be52698f5e204a8f7c4d308fd47b605d84e124e546be02e82ff0d0a0972845c6fb211541c699493329187134c94748b7a3d64dda45ac617230922c63469248915f0a5413d9070901f1a6413540058fc20012344c689101d22ae33a88b491431a743a3419d80c6067244dc0571135213e032884e913347bc8f6489380a64da2448c05726610e8603283a0911311ac98f488780ca4d5a442c14f25a1220e3a892c0843f087c93448818ede4a2243fc505250908e610f82388467087c1194237843e08da23ec46908f9125e235849684bb088412e483d88a246ba0a5c83d029502d641e80b4900320f440047f5907a1fd2415c89310551f3644987cc90bb224c4484833912621723d8c8330f611f2e41987ca8f5f22243d748539112214a3d6c8a10f59216e450885a903b22ac40e47db916e1f6a3e7c8b70f9d216645b8858905b230c41648239186208a3e9c8b10fa51e9645787a48c7b226431e45d3910e174a43ec8810ba520be44185d2905b21f42e9482b910a174a3edc87f0ba50fce41783f28fb320b41f947cf90560fca0a5c7db02951f363ec814a816b1f3c05a47ad8f9a02d2002c7ad00091e963d280048f5f1ebc00247b18f620012992c77f0cea4c929c9c6510dbd4e462db9318a667019499952ff844e4bfa95cc477257103ce0fb80f2a4e711d493947898ede1e228e8c44d23a1496e238925a82b307e40ac470b8ee21c2a166c22b059909ae114826a84d308a413444cd88ea1332128c22704a1093e113824e8497089c125424d844e0932133c22904cd124623884908d771dcc35d47878ede1e1a3c2c76f0f090d3e116834e8a5b11dc2964249844e092210bc1f7042d08760fb821c842b07dc10a478b8ede1e2a8cbc429232d4e3e03a9244a4d701d4935522b80f248aa8dec61323794e361f2842b07cd4e2e2908592a71306840115387820e008a17bc2a1243d0bc617883f905ed4e160ad81eea70701b491847e5806e1f929c0c01901d14dfe35786dca6fb01ac136c2290d3209b29bdc06b054249129bcc4c909e14dde34a8744a6eb02b49b9c00902314dc6114869d04d14916114924490d722dc43547e588d2197c3f2536b88d64daa916c07924594bf62a892fc890311a4240425f8442097a9b7c12301094ce633a9338a6db00a40e58086a6d7159c24b48758ba621d44558880a6d31a14998536780e648c29b2c12f01094d8e37f93618d3a1d129afc6b10be1163642080868b0f16342c3535d8c1e15629adc019023d20a6461882907e54d66218838ea663088413e9330909f159c42740898cda0222427c46b05021a2c4279357872e4cca9aac6ff0e8d487e114921ea4cf08a4933455f807a02b22adc55b0bae157a997c065265d4d4e337929ea4ab1a3c92a484fa652125a3ebc7d7109d4d46337934f8d1e1ab29a6c3f906214d2e1be83e886d30dd41b48412a65f4cbc994808b8442022a9a4c671096d4d1e326864f00454d1617c8118874311ac1d0931f26664ca6994885289cf139c27085f08b0f161c2f8534380b24cba9a0c703082522d63bf88b50e514cfe114826ca593088402b808b8d124b22044c6af0dc10006044800101154cf6234802d090149860ed9260a6771a343765323a6461b7299cc6ff0efe1ca299bc7ed0ff14aae165841290834aac4205335805a166a999c2210d16097a935c69324d54cc617f825ca65f11ac3438565092d212e42581c3115e1f04043532d8a9a05fa995d22110994ca64448812a64f1784275457f8afe15ec2f853258dbe4c8e32887288b3711a43338535090116662cc85df0b354c862dd88518a42165a3f2c53709010e461d087e4833b11ac24b819d0722214298fc6870ade125a3e4c8890f91228e394834b0dcd1f9611087e48faf228c3eb531d8016001c0d7489b84420a0412e92bb010d1f96342806104bd0e4644d87e4871b0e441fb838ca63745cc10553198c124c5e30a862ea43f01e490f5315834e4c4e30c8596a6234c4464b842718314c4620e84170832308a0dbc1b71ee6072c80641b78392073c7bc41b3836e004c0d9530fa61e4c447f6828d201d4c4614882991fcd4c3e7608ebb051e3ada986d0691fee0d747c2530b9d3e3b1c1ae8eb6a613089c0228248a60f0f541e88b18a60b05340be47338c121cb62e1862e8dcf1ccc321872c8dc71b9c32086e2a607) (ReplayFast.packedGroup 6 0x56be33b86750aa956b61158229062156ae2fd949e835b06ac0d68022ab5317ec3ed55a78a4216e42ab5579870a55e2ad2c2c9062d568e238847509d5568638f87230cb5567e44b926d0c455676325863f0e5d566e25f84b70d2248c2accc5fb2b05085e30c81a7042d565e30c81a7043156562fd95832b27487431155918a1a563e2fd95832b1b4874312558b81f21434106918d0c4d562624c84b4ab0f0834ac2d18d0c45560e21280cf0405560622787a0aaff1ac4266557d8a3616942a0553b889654ea451c8a3070d53c61fc83f504c253c28ffd1ff06c955ee0528142aaf319f4128431984c20aba18ac31908020c52abbc0a5056d55d63ab90d6aae703d41075571835207caab7c7392a5955b643991812921522639c851b098617f4a44556b8c2a16fc31754f7868e53daaa5c60d2a9555a62268312aacf17e490255658a520562ab1c44d239955862179222aabf10bcaaec79708c154fe22587432a7d556e21583d908bd55660388266aaaf1e642315555903a0d82aa9c4470f25554620f823107960d92aa7c6790499534e0ad94d2aa9b11348e5554b8f2e488aaa4c6030ef5521639d9484aa8f0b441af54458e0e5112aa2c42b2905550e4549196aa831da4a458790aa7f066ca9ec7952a7745cc10755398cf2092a1d1c7cf104a0e8aa39c60928e554de34a86eaaa6b17d42d68620aa671bbc8a746cd8c061b32a98c3f105a20d82a97c4c309b954b628d85a30ae954ae30a8632aa531af43c547af8f5e18f2a93c70d232d549639c9523887e1e42a90c6750db9547e452876aaa3b22fca48551ba8d615d2a8cc23b06920e1aa8bc73b0ed1230628d85a30e7215044608790aa2b45c4a89c44b29d95446305862eaa170384a85550fa2e254362258792aa17036c011550984760abaa83c0e50db6531aa82c5e109e121be3de886ea9470ae4a5155038e36538aa37c5ff0ed251bc3bc5469a8d2136296fd2df0f2154060728142a9ff130c26c54fd8d4e1daaa7dc34729c553e612983a4a9c7108ca7154f78886066c39f820f074e209c3fd54f58e761e44a458766a9e714940ac54f1821a0c42a77c7f510dd53b639c8790a9d722cc90254e98206083aa73c2ed29cb19e412754e386c62074a70c8b90ef1537e21486070d7a1deaa6ec23b29b2536e3bf82eea9b308ec1c454d7885a520aa6ac5210b29534e386838aa9a309541d254cf868e1cec12a83a5104e53364638896a99718542df8630a993130c27f54c7a63e13c2a62c6030d8e530e214877aa9831a9c3b354bf80e2008a76bc2e308260d3c3218ed6a97b0bec1d254bb80ce047aa5cc8bd10ba1882a5bc3c10e76225c38985b1291952d607282f2a96717fc90254b18e760e9aa57c85909b952b63a19485868e5212a55c42f290551de2289476a953169c3135175889645d43c854a790ca13eaa52c4c32935528e11782eca943031435e82f2a93f058c100549d918a4604902549b8f26219427f5499871e525e20382eea5c74b8c22e54958e761c4c222879123ae465aa49c5ff0e261de2a48c713232d523e8eb8778a91b1da4a45c7b7118d20ce41988caa9131e54a43c82b119514f6436853ca90b20c43ca5483889a1182a40c44d062d51fe3a18790a8fb1cec0ca83a6a8f7177c2aa54738c2a51caa3cc16b040951de08788b4a8eb0f7423154738b6e18c2a38c10f062d09a63498268a8df1edc45c546d814a04e2a35c877119551a641988bca8cf19f412554659172518e3db876ca8c3108c9028163117a1eec100545f899a17c245dc8bb10b613723f3c7ed0fcd517617682c70db93ece33a872b1daf194436e4eaf80920922755c6730495018e7d98eaf00ca018c7554eaf9f663b5c0308eae9f67015402b80591f654ab602b868b010e4ab424b545b8cd64fbaa2cc1d925e1515e51e8103146d51563399453807e0932a28c05302520202a27c1c927da2014000518780de461aa26c1350001512e345825ca8934fbc09792b0a88f1f240005445829e0d3aa21c071277520362a7880ca6b701bc9ad81b8a883186410c543f825e00029dad3b50f8550f61bc8180a87700b40e7858d8b1a166aa1cc14314d94e5629d9394a86f1ee4417480f80e2203a0f3c1e7030150d601493cea8670114126543186ae08caa17c8130f920212a16c2890cd20d74040942b900a08daa01c049280550a630c9184a84f19cc94f5425853e093aa11c2cf028203baa10c703069d507e0218184a83b01d499f541b802605f2a0cc0490cfa0e1412754178cc24fbaa0ac67f009a1242939c0bb24e5504e41b84568d6f1adc1665411805a021aa07c6510c821cba9b7c02700a64dbaa06c29b243d1f863f082368e9b19ac23f8235099e0b3c3a6540b890211fc2fe851b2813137442d882ea80f0a7c933540585b20362a01c2a90ce650061bc824ea7fb0d649fe53ff8cd611fa9fec669046d47be33591eea7f7131c35d47e18fc205b29fcc085257609729fbc07524cd4fd634f826aa7e74ab404147d18f4a1f4406c53f180ce04dc05b9344a7df00c416c8234a7db00dc1ab8236a7d721b443e53e98cfa093a9f3c5d50b2d4f9631f824ca7c710c48e153e181ca13ba9efc17923054f760d18158a7b719cc12653d9889a45aa9ebc60927ab155c9e9c5df0c5d4f4642487b3046d4f3e29b8480a79b484c24053cb8cfe))) (q (ReplayFast.packedGroup 6 0x11cc67682290046009400185eb19fa34ac6978d37052651443e192210b3635143bf95e11f6605ec2ab4cfd99f6129c25180030cda33b434f8cfd1c3e381c723829328a21f0c92b95fb2bee3faa67eccfb094e128c0fd81f908e633b411480231c5a399c26980251c220a4ca2887c3244247bc9d68de30092361a67dc4a70bde177425184ed000619b4676869f081a0fec67d8d031a2a1d843568d0f053e1dfc677c2ed0dc533b6b06945b19fe33b4af880030cda11cc2f781f90bba17ac0fd960f0d5e5854113925f004613b467e80490dc2134c67784a7047a340c2ab9426ac2b000caf8960f0d5e19b42f7840d07f6177417684a32c2713b4370560fa8b6342ab06d45b2be2000c13893af1a15516eaf885ef03f217742f581fb2bde516c13e829319e6349c6f88de724be500c25384ed1bd6155c6b88df309a614dc0a18ab6a8b757c4001866d08e617bc20681f907f617740fd945b2c1a13b4b078d40a8b757bcaf880030cda11cc2f7840d03f20fec2ee81fb2c1a13b4a2d960f8d5e1b841768227004608f49d7545b804e11cc0fc81fb28b6089c01180492c1e015c04287c32442394c7168d8709a64eb42538e66ac1f516c0fd81f908e6089c01180491be237ac6b884d32c261f0c91093ad2c1d584e00081cb2c1f129c6f9545b804e583c6f88deb1b9e516cb08d21323dd583e0138057010a1f0c92b8de328b638b2b06c4a32be357cc20681f907f607ec69c8d051c9637d4013812f04fa015caf88e2524be0bb46ed82b305b2298c09e94490c72573aaf8c05704fa04bc01384d3010a1f0c3e09221232211fc31c889104ba57c46af55d586265752b05c027005a34bab00c6932c01580eb01832b064229f291cd2390dbd58262fd9607a2ca5816a87888aac0729dc19b8a8aac030a8c356528da51a0362affc80b108e11faafec02b004e348aafdc28928b555e60249578a55f01649579342abf309c435655f7853e1ab2afac11f027157ce37d8db2abe30be4aea55ef826a04bc69a55ed8d2a4922a0bc28b282d57ae2438022abd31a5c924530580964c12af3c059092d57960fc804902fd514601681cf287e5142af1c6af25794e9e0fc85dd0bd605fc9d3817ca7e74fcc44455e18efe10341fd93250dce577e12282ecab87016414695c2abb70a04ae1c1cf010d4d1e0fc81fb268d56ee206840303f607dc34686930626047aa13c53717e94a6e40280809cf311e4aed929b08fd38a609984d314fd2ede1ab8bb68007000c6df494387f6102461d8bbd02d638a460d83db070d000e4a183fb081a0bcc2f785dd0bd6000c73c82dd284e56ec020803d09e6155c04e95df1c3e570c0998a7eabbf0b7426b8c3b14fe577c0998d7aabbf14dc6db55dd8162049406c55bb800633c2a13c3fb081a0bcc4a18dc3000633c473c80411b5617742f7804109e60b7426b803f276a2ef404e84b314fe56fc0928133101e356a9dac09b14fe04cc6d94e798bde17746768041007e00f42798ddf0dee34e4ae184b31a3634bc2ee85eb1a6e155c29b8c3a8007000c6904dd980b207ec0fb811f061a349c13e8d738d16573a001c003100f1bdc6dd4003928600946b98665051256ec01282890cca4fbc40387d5025e0b74a24800301b21354ae184a31c6935ce09782dd128600941fd840d05e617bc0fc85dd03f6376473c942724be012412082a909e6570c1388c1b2bb635c46ba8d7300ae198c1e693b50101576e2ee85eb02d6058c61d8afd0b8e155aae8c47f2b6f21040424e799cf2509e37c8fea9cf3509c6e14dd99b86250c1fd840d05e656dc73c94270d1a09ac17c8293075e04bc16e83fb081237643e29353102e0e241a183c7176d39e66e1829f1cf2572e0fd81f7061a047a73cc12f05ba39e2adbd5b7053e0a8c6e855b79b861a3409782dd2b6e56e633986acab6f203c73cc07d07f6103417985ef0bba13c409e8feb09aa29fa6ecc12f004a17bc2f285dd0bd60214a1f8059039e375c2538dd89c9f047c6b14e2982ca2bf269ec69304d5250eae589431cf20b746a049439b7e0fec20682f30bba17bc0fd81f91a7a497c2798227004608bcae584032b720c4c4a14d3dab960fec20682f303f2100c0fd95d11bbe5714adb83130452008c69e8d4108e2135c6d54d3d88e234f471484d31c9d56de6ef8e79128726540fd81f7023e07e40fd95d90452008c23889429bbf377cadb8d3caba3572c1fd840d05e617bc0fc84030bba07ec2798471004608a418995d52bb226546ef95d11a79377e16c82dd1bbd5766aeb82ff1bf1575e2f785e50bba17ac6b155d583f607dc08f55d39bd60bfc6ab55d19a4e346469182ff05b62652ae6c1f903f65732ae7c1fb03ee047c90382f902424fe2ae6c24d044e191401155cb83f207ecae480232b7b1934ade55c98c9e195437455c7887a115aae2c1f903f626844d18022ab87570c26a84d11a5d570e69a84d71c3d250e0fb89a31286040c6ab84d71a315706adf84b119e733cc139828919ed33ce6e7827d19e556feadf828b04fe373aadfcddb04e637d2adec6530dd156ee02c9448ab73191423895b905ba268c26b8dd3049a0a7c37b8e24ab73348c126829f0dee34e24cac1f903f626544c98022ab6f0b6c691545183f607dc00094510242045c68c48818c2210cc44055b586f6092aad9c26104c648c2ad8c0d70405) (q (ReplayFast.packedGroup 6 0x134c01982d90cd633f6aff823499f71bec00187c50bde17740b0822919fe13b446193af101e348420681f907f607ec71284d3006633ec2398023007e00f41768ddb1b020b643358e7899f7357c27c8e38918735040b087c511860a7467d85ef02c21f142ee822919fe13b446183fb081a0a741768e53000635cc6a248c39b6605843e288c3007e4d1c99f48c382c21f144618cfd0bde17741148cff09da000c20683fb05da35146978d269ae73504697cd2f1c5935160fc81fb0046191432986e099fb0b3c67e8d2b807e5732693c6fb1a7133f66a08cfb85b2378a4b6cd3505b23faa461c7c50d26058415293ab0005205e6d082871b511f164b683fb081a205c1768db302c2000c201831119fa1f14aec89432b7e348c16c8d27282e202c4238cfb1186574a67dc133008233ec67f4d279abe0bfc6fa4d239b9e0bfc6a849438d5e4cea3e2ccfd08061034188894307f6205c17681610f8a264c16c80d71baa26ec25292928f8b05843e28cff83f207ec238804100451f166d98cfd026610344a183fb102e0bb40b085ef03f217942ee85eb03f613b43e280231a1656fc2558ded04e6375a67ec403081a0c444a188171b6605846998d271a32348c139812d05fe11cc0fc81fb19fa008c4b780a911c133f604e80a314c9250e6d9896d128613e468c4943881a25b42f7894307f6205c1768db302c2177467e84ed19da134c6958cff05b234be04e8e289a5734acae24cfd88061034188813303f207ec02093470046195467e86f32bb134ae16c8cff89f2354267ec8e1015257044b74ced89f2355a4b6c94307f6103440b82ed1b6605842f785dd1a4225b46768cff09da56fc0998cfd1a17028c04e8d0394da035c5314cfdab7e04cc0fc81fb19f933feadf813303f207ec0208cfd8046368416c8cfb8c7602a446f4ced80060fec206881705da058404484b1252525b620684032ba9250e1fd840d102e0bb400185ef0bba11c432286532c25205e6d981fb03f2497c2f785dd09da058469081fb03f2089c01f802324be36ac09985dd0bd6134c47a80a912fa369413f827b1b7636a425994030aae36dc6b58537141d1f162398dae8c7707e40fd896b12da008a0b0c1611ca6058467f80032be633b467e866d0c7609c413e8d0f1be118ee00186af2be633b467e868d0dda058467f8e3500b21f1420684030c760c446b98df08c77000caf98ced19fa10341fd863b102e0bb231dc0890c764a4a40bc29f275d058628381608f8b07e40fd95fd24be582a0b0c0032be633b467e81611162342a1a1c3db055d0586af780032be633b467e866d02c234cc1a1827104fa343c693434383f207ec1a18d2324be582c6a084f91bb234621a1c059000610341fd822f00560bb404287c324424ffc6978d41011218ec69384f90d16573c68c4161abe633b467e80030bde10341fd85dd004e0d0c1178cfb05da058427680891c5905860b0834305120fec206822f05da57bc676881714fe571409e804b091630ec4a187c51af1205e23883fb081a08bc17695ef03f207ec24380230286237a3e2c289004e0164a2480850c721f0c92b82332b9e05ac6b893bb1b0d0d0eaf98ced19fa000c2f7840d07f617942ee85eb06860bb46eb80271bc60224949863b1a550d0e0b080272bde000caf98ced19fa19b42f781f90bba07ec92f84ed1a063514138829f055237b47028057010a1f0c3e287d3102e57741a14d4583f607e492f82271a8a2ef44be84b7004601241228d7917b2058c0b58aeb0b8e2fd26a2c27d1a1e37b2681c0590bde17740fd81f924be13b40b080272bde57cc6768cfd0006340c14980850f861f143e988172bba36441a1c29f044e07e40fd8d450d5e1a3404486ed047a08ec17c802313a20f1c1a14d918bde177427680032be633b467e866d14da04f4add86ac9a07009c6818d1509f24ebc6a2c5ef081a179420185dd0bd607ec0fb83131c9d34563368d0f8d261ab2681c05904e20a7c1548de709f21a2cae78d5482c3009c00195f319da33f433685ef03f217740fd82cf05b2343c3e187c124424a5c68a8d4524be13b40448d030552381402c81609a0707ec0fc925f1c5a340c70893952b6a3a026a2c5ef0bca17742f58dd71ba2016469582a324d649146c888891bc934ae02c8cf31a89345668787c305b20b3c01380032be633b467e82931a2a34ac0b08de301124a4c31d8d459b9e13e434595cf1aa118ee23881f903f608a4af5416188d6488416780270bde07e42ee81fb24be13b40448e2d08fe18ec3338e812af205846c34d2ba4420b6416781f903f6375492f8e1b08d211fc31d86671c8255e46bc81618192058268ac2932bde57cc6768cfd0bde07e42ee81fb00b2015c6f68dd524be0a7c27694389a1f0b6416795ef2be633b467e8d0f00b2015c02a8ded1baa365c14f95cd24d601247028d79052607240004d0f804e57bc19980849a07378c70894031b0d33f60fc81fb1a7233f416c8d0282c348843d4816108f933f669c8d051c9638e4af781f903f633f4681cddb24be12e267ec50700b2009c0fd81f705120214a248e6d0f8618e43e995dd1abe573c08f830d1be933b6af98ced1b7533eeb0895fa99db33b4001840d07f619b467d86af275e0a7c17686e109464a4a67dcced19f60a8c90f4cfb9d0e33ec25385ef0bba128c27681fb03f2) (ReplayFast.packedGroup 6 0x1ec02280790df601f46df854d0f86488492b8d2b1ca6572c7f59423043d153603c80850a9a572c729454d80a6356a045c167046d000603d807d1b7e022c0008025005a00ac014854d09d236aa2a6c1fb01e20ba46e98d6f0cee12442a684bc9227244c68c400184f636fc0fd80010df6346c09080eb01d234ac16782e9109234847f54d1b8df60004062827b1b7e07ec71a8059010a1f0c91092571a5603c4167821f1a3e346a695c4cf251e244a000cdbf0d5e09ec00380431a66000426780e31a56488494786fb122534ce0228043000e09ec16780e11a56495c10f8da09a5734ac0fc81f70f8621340428087025206ec6d78683092e158490381b11a9606f46a64d2b83f607dc02c805700a637b46ac830d022900060228043008e031413d81f701de048469587c3010a000402c805503764c746cb4d2b84f636fc92b8d2b1aea374c33082370dc20d7433a8e2e9a5748846df8d1f1af24e5472086750dc1347e13d80590d0602143e092971a3e125a690c7b3043d022e04581351ca50e460039206811701ec1c88e3d018a09ec6df81fb00b21a0c04287c30f82488492b9297092e348468f8e2d011613a410f82cf01e1347e32f86fb1a3e11fa690c0c5008e01147168de30cbe4ffc37d8d1f8986502a68dc91303f6346607882e91fd5244e2748e1e872336fc012802d0056022e0fd8e2d1bc613a417480f080f701ec0458003081a100c038831300fa07dc6a2408b9b7e1abc001807b00de01c46a0827b01160e4471c8df51b360e84a9b8e728723350403d800300de0144003816104f60e4440987c910a60214000960b004e00a40dd8d331a3e346c489868326d634da1c8c27b1a8201ec0458dbf0d5e000c03780712a6e34646f68d970722390a68cc00300f601bc038827b0df637c46cc83a11cb5022e001807100a20be40458e391bda34649e0408b800601440b0808b1a7237d4013868b27f1022e001805102c21bec0454d19800601440b088130f9202140138d20811734d46f88027285e4f0203dcd4100f638e46ac827b1a6636fc9b787c1232246bc6f68d2b1c7901ee6a0800300a2058413d8d7b00f6022c01380850f824a5c6a980751a9a1bec68c4d53800601d46df84f91a3234ac6cf4d198d06014424b856111121d2472d407b80f6009c045cd1909f234d203dc403081a0c4403e800300f61a0c028816104f636fc2f785e50bba17ac0fb80850f824a5c24b85611bf2354c6b181b30116359c34a92fa811702143e09191255e022c6ae81e31aa937e6001805102c209ec04287c12322100c206831104f646bc3778df89af7000c028816104f634e46af8027010a1f048c88d7b1b3601d46fa88918d1622426bdc0031a8201f40c48d7b00f537ce17c92fa9af739b434c8d61a49236fa6a0c403000601cc2068079062236fc31d827b1ac235043e091911bf2224c7364d41a6de34824b6d22f0ef509ee6df896d04f6230c14b8e6d1a571a64924427b84f633c24b6c96d04f609c4695881719e2000c03a93af1af525b61388d2b102e000c13d840d080607dc4b686910d261a3403d83131a89205e02288169a5709ec679869312db19b4afc493d83b202b240bc67905d2093213dc27b1b4a01ac49e8271000634ac40b427b927a09ec6d4493d84e225b40f48d41127a491468a92909bd7481c6b8c137000524f66a0896d04e224f405093472755350604a896d84e225b46a0806b00d2364c13f8d9b275e367a6a0c96d03f207dc0d78d8e9a570ba4695496d92da2616003803b000525b64b689851a82019c035806d1ae256fa6a0c98512da09c40568003026e3504adf84ab1ae312cc9d38d7104e63ce26a0d34704e21034201826b062e3ce414593af1b7526164b6898519fe08a4ae0498580d657024b6c2710cf2093c12682e9000601ac4b684b1127925b6174800300ce01b4201840d00d60c440b0837908ca09c42ee85eb0aba26149d795d901222a3451e8d4112d926164c280029ae317ac2ee85570bca06242ca8df31bda37ac6b885670a6e070459d4e1183be4c749e14e0790824db23f0c66906ba1f82702c0f50271379e53c80d71531379620683fb03f603ac077804505dd37660fc81fb045201e40114dd78cd600e495882349bab17bc2ee81fb01de03a402384ea9ba309dc0424dcf800e047a6c8c071023d361e30394c29af709f46fc4d73a2fa115a6a2c14302353506aeb84f91c7934be03c93f49a17181c3bd4cfb9abe09fc6a9498580d624f66dd827f1b49244e0fc932c918709f414b8df48f8b225c8b99280800b00140b6463b8d2e4bea1abc1c50ace4ab20b0c0031a4204940978d4f00ce33c2001c16100061f144618cfb06ae392c15293ae86af05843e2822919fe33ec69a88c303f207ec3518357101e356c092863b007e008c48982951c0e49142328e571cb5244e23981f903ee24f446e80a7096a244c4b689810b7206c44c2818f1b3125b629781652bca35ea31dccfb1a6a1f144618357101e356c0928161045233fc2f785dd09da10341fd82ed12da3fac1458d0b0c750d5e0b087c5045233fc67d8d350006230c35785ef0bba13b420681f907f607ec150829d05da25b41ab80230c8a1b821abcfeb1c0e0fec204803d013635ec1c393b506ae034453c4cfb82c21f141148cff1a4233ec13882a5053a1bec7128ddb1a4f)))) (q (q (ReplayFast.packedGroup 6 0x575e28a8ce0abab10cca6e55d3a356061aae7d3371cf157363d09018ab971c948f752dda5ba35440ba8386ab8b106c69b55c1912e2fa2adfc0470aad56ee033806f03d956d60f18218ab6306a424d8598ab5b08b49e25507887e541aac1c6072a91552e3dd8d44aa931dec8f28d44aa6f46043f686071a8a1dec06286bd27c554162ea9504a94346043f684310c0e35bc6a2877b080e5282a98c773058e104aa83c8b3117e0e6c74c5389834a4e22a7ac1a129e553660fc8349233d534e3038429297e0802a61c5c103e5508e2cf81f2a157044ca114fd7a1563f5c1cb90d2a8df1c4c2d8946ea97f47948cb549f8e1a4ec2a4bcd37197551fe24195a6a8b7461405b9290a8b31ca41c554558e520e32a28c3d3077a2c9aa27c3d1077a2fa2903c60f240d512e1c68dd30ab551261e883d315e150e621d843d16f150c60d68218a85f1abc177542d880e0fe42069394a84f2d040cd8adca84b101c1fc8388a84704440115417843246b40da540b85964eb29ffcb27198a063c5c953f786961c2a9fac38907164fb6024824c935326a44d6865aa79f1b2461f53c58692008a9e1c60f090639b42aa53c1884e181c72b91e50ef54eee42d90daa76b1c341c753b182f247ba9d6c31326ae0c5a166c4c709920b329d3c5dd0bde375427853a1a06e3fac13c8ffaa73b011c25f5395a3924ec4209538381f22e4a9b7c43d08722e4a9b5c04527b54d8e02292f8a5ff10ec97f535780e24cfa99dcc6b064a2fc2996c3e7264708ec15952ff88723182958c34b082503de07b820c85eb0bd41c751af886246ba957cd3717f14a4e6b99280a52308648c2806f023149e60238490a4bf12fc9c184b4a45f01ac13351a3858610c400091a305d9481e24184eaa3df120c2e3855aa35f0bbc86ec3670825436e284952e9f67148c2aa4e9b858e4fea74cc83b08ad3a1e8cb815b0e1a156a740c43d041908260c682089cf303e410646bb858e1aea739c19b041539b62f384ea9ccf1b1caa44e5b82f2156a72bc6072b05394e16191669c9f468430391e52b050bd620382f49c970b0c1774e47888a53d2721c0352859390602b95da9c7b107ca984e398c1a541a71ac29f27ed38be22487929c230a847084e2d8842527a714c43129b1389601a94309c3f00dc9e74e1b82a606d202ec05d26ad365e2128d969bf31114a3f4d45885235126fac03927fd37c6032944a9bdb01a4a2c4deb8b0a4d8a6f1c6732849376e22788b49a5743743a887590eae436a41ec1f71079348633c8d2a86e30dc46904d1b8cf6346a6ecc4731bb1374e02693c49b7f10bcaa54dbb855651526d7c04d25fd366e225917b22e2366a6cfc44f2b2d366e6b8820b0e6a06242cb4d998bee14443124d978c0a56c26c9c6170b8a18c26bdc60508ae46d4ad84d798bf610842d98623243a56aa6bad50f116535c622587909adf10a430387ed23020804a6991969acf17fc0b284290401358e21981790e4a0e2a1cdd17b22e2082c1cd87909a6f181469b4d619116188a6afc5fb0c45357693c820a873b45c43c7839d1051356e20083f505dd0016058802f000935660c7820a9aaf188c6aad26d0f21354e26185fd0ba5354620383f704760bba6a7c313062e02dca5f4d4d8862525c1c44d4b883a524a6a2c60704051e2636d87889a6f03441014d358ad61f6a699c23b056d34ae02282e904a1348e26f84e50be10eae016865f0d060eac04387c30f82488494b84810b46579a1d5c683005a197c2d885ab265612021d4c3ab07de0ea2690c14f2841347e02b93c09a37012c9d04d19807219ac2404ced80d205340ec81b494cb3a6c1398e9880a307e40fd8050930b19d4991427b80de047a000c00104f633c246ec3dd055d09ee46e827b11c7019c6b8427b91ba09ec048898503f207ec05488e3004611cc69548e3880608a4ad6896f1b4a0bfc6a748dd930a09ec6df81f903f6299400192d501d234dc26784e9059e238c11480231a4237ac1528d1911b9238e532800303ee4b4c5328003130a36fc69b92d509d207ec07482cf099e09ec20681f908060c4468c8ced1a462384471802299db09ec6df898514ca000c96a84cf09d207ec07482cf19da33f42558d331c49346668f8cfd1a3529964c28d1904f636fc2f285eb00da01ac04b809500ce01a42ca8a6502c24b5469b84e919da3ce2532c403081a0c440fb8a651472293c538818f1b260bfc6a64ced83f603a416792d5099e09ec67e8cec9a434b546df81fb01d20b3c2678d3704f634d46ed8e2519fb19ac67e4d199a3212a46904d4181ca1b7269cc18d1b1d34866908d192be638e47258d3909f237ac6af4d3980ce13e46af4d3783f60ba40744ced9c3633b470f4d3583f603ac26780e9059e34cc32f8cfd273934ce37d8e1e99fb00e467e4d2b9b6636bc27c8d4e9a4300042598cf09a3f387c0968d569a373fac0968d509a3300046784913807219ac11a40019b8600043468d6091271b6c07446858cd6513a10fc66b27d901ee0b58165147d01461138045004500066dd807b1b7e07ec37d8001004a00b4015891280031bec000827b043e1a140288073112637c2342c21f0df600046e18df100ae1a1468c48939ab604a4a1788929a3309ec6df840d080618ecae783108a9b04a4042421f8df6000410f8e5300f2572c0948d5a843f09ec00084731bb2) (q (ReplayFast.packedGroup 6 0x5b9e19a8cdcadcb123c0bd9234adc7120cb6cc60f09e6179c2ae561bac365b62b70ce5723b61faab6fd6b9007e0e1ab0dd4512c355b7633787292db7192c35656d9a8a232cab44d6892daf10ac96356d58dc6417ab69c49909795b46339866f07195b3e44b8b26ad9b0d0419c8c36ad9710fcb64c4572d8f1fcc44b56c5832a06345d756c38b721484b60c48324695afe33a86dead7b01d418a56bb845608a418956b9870e5a4412656b796062da43e28c2cad6b19e436f52ab8ee64aaab59c5210b725ac630784830aa95abe33686ad2d5b192436f56abad4601d418856a9888639e21cfc4451ae20e7c10552b18ee24ac2b53d4bf180d5a9619f833917855a8e18b826d06214976307925c9d6f3b0475c82791d6d5a860038118a53b590c01d801101d133962d88ce4832306440c5929cad3f1bfc8f88728ad3b14842dc8558ad371cec80b5699a8d615c2b4bc5290be1285650a8a19004550ceb489433070d5a5680b8d9f0e915a4e4599492ad230e1c33e838aa7eb0e2433c93f4ad1f232c3ca42cd859a104ab46c44b1cf15a2e01e817ead130cb4137833918255a1e08e8b78ac73232c3ff8d588f5f45c46b8425bac720e2212cc25b04b21ebab42c06f035d5a0e462964ead0345c43c7567f80ce02b2b3ec619043959ee8cd9196acf30d0461b831f18d5151630081650b621512b3bc44f230959d630784eaace70594a8e41d587aa07528b4c44f22d159c634d8746acdf2da4b0f8c12acdb1cfc28d85a3033615d2b35c7bb11951eae3d58086a97f52fc72b5665889e472ab29c7f52ca559760678c4cac6f17a42ed8556a5bb11248bd80f685330a6475d8ff9050a403a8b9d173063e0c945e1517397a20cc4609426f868209bcb1b86bd2cba46f48b992dd199e181406893bb073a5994b34c7a111014eee9dd87f0acbb09bcb1b86db0d7a1c9438692dd22e60d045988cd52cca333c2d88601073a034428a87f10fde216c43684dd0ba21502b1bc4312cba08ec7259636a36b46d422b52ddacba08ec8b9826f06820f6c5028a012cd238a41a592dd0dae1b4432d80ab0d520adab34d17306822804502965d07b608ec13792dd0da25684b1b82630d520ac2b1bd173068258da96ed2dd04de10c43c491730f414b76b2e812107b608ec21892dcaccb599459856678f42488a3f3c7e703ad59863009660accb059466a47678ece14e43b554a3818a528ab31c601083659860b28200acbf019c0358310acbb45ccb2dc341067e2fc2a6ec3bf0e76405c3a3868f0d3a403c13f8ff8a95f101c1b782eea89351245f883d5166145ce218826f22e60f5c22e83d708620ffc20094dd08c545ce137876f22e6595c22682c32cb21af436d91a3018a0cfc5f48bf90a2a11148c784c3118a1814a5756598ede10c48d782ef0bba0dec3c55657867e0cb45e85651a2e2593e220918eac8f10c41b39650aafb0594abe563f8922505402382eca2e747448b9561988620914b0c51738862585c8b9472388621c8c36b8784ac730ffc22f56258022099a8b9c33f22e5584e34796250e8d0e7606881fe84df0d04137839d089a1144b07cb9d2c1e32cab06c4291a6d0e761a0839d2c6d54de214919c873b09bc227955707b20f5cb2c832518c22de43e28b1284df0d04b23826f2c1a0e742228cb2873b0e743c9531b88964c6ca8653b5a00e0e6480c4eff9dfe0a2c76a53838e72331299dcb93270645e28bbc44b22ed0e7646284292a6d09be1a09639073a584c1378b9d2cae4cea7b1cf6302523c12137c3412c720e74b098cb30e761e7483593b504dd584e1ec83d7245e099c03a96132c7e593ab2ccb5715e21f145f4565787b62cc4b2ac7c519650e761a0964718d60c941ce53b5868232ccb2586190e7635463a4906a873b0d04b238bf12caa591c1a08cb318d658342148441047610c48038d5105f60e743f588b327695956b23879cab0710a4ac1554b818a552ab29c8bf0ef959461708412ac9f2f446308b1316f201fc0c68ea8ac9b09cc75b564b843201bc8c25649916645c46fc5647886259163cc8460ac8700ec05647f78fee1ddaaa4c729071135463038429080e3544aa491b2ac8301a40d7563f864a45cab1ec73b22e958e61a09638ac771e74826563988621174b1bc32d18d558d605582aeaa3b10a48ce87f52a3958ce98e8069015958c629685f0ac5f232c6b8562d889637e40cd931aac5758ac14682811fc958ae75c82751d6d0a6614c828305023b0214ccffd05323ae28b9cbd117d22d5c2209172ac531e6422f56278d1e1d2cb12c6430d59588e1b68412a6eb019c9ba56218e7641aab0fc44722e5587603481b4a94310a4a50561b87822cc2b06c34119ba58341eb833f180d586601d82ecac1b58341a08cdd23a258628bbc2c3062203d48bb4d4d848e3532b0ccc07064a3202b0bc44f08b94df618b937d06215856035933eac27099caac807504295836b06961197663324b07c73b01f245d2b06c34119ba113c8b5517381ee45cca86560b88a2467a8d2c5a5234957fe0c683a6abfb180c26a877aabf7001c1335371a6e248ac13380750b3157e621c83bb08ad552606286bd2a9157ce1f39018a76b46748cb815b276957c60ca8743075157860ad95e0abdf0b1c17755eb883a1de2af2c6ef20c9578606281fcabbb03148d955db84c60c4aaecc23b05e1) (ReplayFast.packedGroup 6 0x280272fc45103ee048496b850f001608f472f8ed71c95585e1618263061a196c36993faabb71dc41a68412a92f08f401d82aea8c3195c010834ea677006400580eaa6270064075481faeae064440f842d2906113413787992e521084989933b2a1e1fac12c9496a67710845c98ba5088a1cecb908d36a627108436d91bd1c961c34117916d04b24cea8b6c421172611141a383b70e760d84b408818903f5d5c0c8842d2ac607dc22682c304de04848b6876f08260d1440f931319162c7464e83c10c0a034428a919d194e18648ed87eb10ae0e740b28ca30c2214842f884c109ba1af48e18e4b01765cf2989c26f03225d5c8b6842d03ee1134161876f0826207c1a2956308425d4c9898d372cde525c59b873b018a11140b182ed045e1e44a10d1f906bd4c4e13781912eae45b421681f7089a0b0c3b78413103e0d143f59171085a558c44b87ef103a1fc442d9753084232ec59380d102c60d7c1178e4b0d7a5b9a900c70328425be400592d6a3c7392c3c29223047e1c0cb0b481f885a07dc22682c30ede104c1a2956323ea1b6c8de91c31c961c3438180c5045e1cbc40f8b1d28c2231c3db8c8b2bb650841e0873b02a614948ce8769194e167c989481f885a558c21091e31032207c8b887bb03fa058cb6751e3884211349008360a2db09bc8b68cab085a478c8b89461912e322a8b6c42d2ac65dd4bbc80c523861af4a3084452ef2108444b850f024a45b4bbb976aaef310846a281fd2eef058c5a25775885a558c3f59171112e5182bb9c79929ad5dc620b94f8ad0f0cb4b43576f87625b2abb6c0bd05e55dae10081fd0b9e04cca4d576988365d42bb3c5bb0ab15d968dc9763916645c471757618846399abafd72b23ca52ca74cc4291d315d761e291b51c593a6646288cd06b63a62badc22704520ac2bacc4c30a1213fababc6ef0a1e40eab84c16b2e115cf611e80eaad2b00ec07551cd889e47328cec1950f610d5645987eb084246741aa9196acbb113c2168460a8c3332459393ef8c0e51820c8c33903224fbaa7cc43f2d294fbe61b843f04de30842108c2d2cba5b228e9c4572d0220d24d3c8350e2f45c4a7642598e7653e20c8c33923a609645e18c2d088a09bc6108347085e10844d589a72ac62c0c0b183b50e761e4c46288c72e461fb440d88270e2e07f41af83a727de031c0668190a4d311ac93455558a1e13ea16bc2d71051226e345889a8fb355543ec55db8dfe1d1c8ef95daae730f8cae6572d878e2e72a7cc445076e0d1c6b89175290a231c07a82b9104e53e41885729823a2e1ab73ccbb21b7181486d566f9a6e07f40b18b3684b3096419c966eacf305ac38c8362ac231a4432d425984b259e29c0c70d2e7145ce05581f08e230ef464542c180864e04a0f4259a3a645cc5e18c13089209bc61084211356269cb0883af07ba2c0c6168163068e463c39d88c5118e5c8c3f687cf104e1c4438b81fd057e0b041d283a7019a062c12c56178c221cba8b9d173019e10948e9842f04de538c18f8c572c2e0f74589816303fa1efe3df87eaac2310bcb0b54e38892111463051d3a9c6474cb08526980ca49a46f851d3adce538c5b48c2d04de308422191d30ff239e2b73d4e31cae5cb4b9e54e3a9c65ca4b738c4cae53538c1379729192a0cd4610572988525ca4ba8c43f2d4f474c41b9695878e115ab2ecc2d076230da1adc42906b5538eb53826f29c65974655842119921cec222969507ba2d140b181fd2e435a043f556959992111439d8cab076e5a546558347084231345a2816303fa1fac3f78829103a551ab70c04325f1538eb5397512dc209bc6108c2d068e181c38a83b72e42367c624873f2a86538cbaac59f02b6457a3d8c4450e864b846fc415f82be05a43d856e184de5c6cb705753879a0edc5935751875e0f74b90826f2ea25b86b708c8aaea30ebc1ee971b2e4148e633a9238ae4309bc6168c2116061084b908163068e1c54b84574f8d4601f41d2825305655a9eb538bc2ae8b19e4ba2574d8586470cba5c2ef2e930114ba3c673049d5d1601f824eae8746e45c35741a3c25cfe462950cae7b09bc6108b871cae112cae7573ba2f639e2b9cc22f06c15cde3fa88bf24095cd68dc91d729d95cce33786ad0c961caab98c67305e15cbeb6085e725055cb63fa88bf23710d6e3f69181233a0d6c8cb57218c0e5c829abc69326ad5a9e603826f17ba1c54b53572b884218040b58200aa07181c0b59502ae535c6c61b5727906e5c9621c8456a3c310a430387ed23024782b91c347118a231c40d88270f6e0d8c1d381c10ed15c867168e5716055c7e01e817cae3b58348f28e669ce7110c739571b8e2a52fab8cc63f0e55478e214860723c55c5e303949da93a225ab8ac153069d5c4e3f68200ae2301349e5570f8cde1caab86c0c509dd5c2eb858c8b078632cab85c3b307723252b84d20d06c55c1e005801301595c1630394e2aca7181c21496531a895c0e17982ef2e0301149f456ff8bc213b2b66c45108b94e0e39d9382ad1345c43c6426f84de5a24b6647af8f5e20d2b44c26f2d120f5cb5256fd887e1e4ab7dc00702fd4fd621993f50f155be618883172def56f495e56f5862e0c4c03892d2ade71d24879439b888a0e6c3f556f18896082ab77c4330e4a18443c556ed88960e6ab75c44b04195ba635383bf1c8d))) (q (ReplayFast.packedGroup 6 0x5e9611397a4af63365c5b057af81c6008a9ccc34927315eb633c9452a7bb0d249ee57ab825204b475e575794a20cbcbc154a3aeae528abd4c7ed04055e9e0548140af4b08a415757a381e2050abd0c7ed1b2d52662189498a4f319dc93c54d187fe0fd41c74f0786920e3a748c03d071d2ceea6883d1077a2d32093c3f5070d048e783812702463c4a095c5b31675048e0918ebc824f049c0958e90ab0b46341054f079e7a3c1c0988e96a1bb56141054b3b8b4e16b459d437386e64372bcfcc252b2a2a8abcecae7077a2ba2bcdd7991e2604bc75e5799826604d47485797880e0fe41c75795866a2d1a9e2d1c9278a104abc9c2ff20015e4642e8624af1f192c31f8728aa93089c1169548af1b16cc2d68ad8868708ec1a155498cb2191caa4578b9a9610748db57898b5a2bb2bc3c43d2f0b18948c6820caf072d3c5b0833114ad5e0613f8df0a9a32d3c1df8b8a88831104a68577f8b4e2c02bbec43d2b0d5dee1c586ff28b35a44a2c577990ba189abbbc3bd14815dd620c841d150d5dae1e08aa2a77b00449de575797e6109c5dd54a397de524c5f9435f88421fb440d87cf040a528c1af57538026001c0c2420f8336083aba8c0a50281533e1d994ceae870c845e84f638c2249f43c34d0b88521fb48c08d451a1603147b150fd8e3243f2ba0c77d068e5704412573d9c5e475c73357058e2a5c12b96c6051c595ca68eb877aae431fac71653cf8e1a4f3aa13c3472b814ffea1393fea57719b490144f59a3e4aec27a56178cfa1caa7cad6171f2a32aab0bc7152c2d5c76043880504695c2e1eb834ead9319e412856c5ad925a12a13d6c5284d5be6b858be917ba0ec45f856a180125a82b73c009000e045ab67d7072c395b2e01f80acad9300640098114ad4f0d3c20956a582a65a06383834ea8f310843009478a9d75944a75548ba9161daab37c19b0f61596e1d98449299d50c630c9430acaf10b4ba0560fac1e06460c8965aac1f583c0c894d72cad58e6210825881ef112407b56218ffa5d62b0bc7131945583eb52819184e20642affcc5707623182a4bc41d0ef51c1634d87048ff74a043fd8827292d570615d841f0f9d525e39d877ca8c31f14645477d868e0ed4aff442388461df29e7c15b06c54ed620f8258a55f112cb1c94eca52747a49bf520da41a338c3658c4ca41b1b1c9e74789886a1e22900c29b05d90b9611e82e4a3eb171c8af51e3886a104a8cdc4212d4d45b6307848309e5456e17686af226719e436e50fd88425c24b9550f38032004c08c481f8d7a207a84bc3b5074d3f5e320872a9f2b1c646744f638d7a0bc2381c7030e553cd69068e2c9e5b10a4b8e42e581ce0bb211fc7090a520d3a0c8d757047e0b941378bdd084206441618f05255e1fac8b895c09e0b10d436d97032379207eb81878485cb08fc603826f17ba1084172975117e10b960c897732ead08febab819104de207c11f82e50e22583c7828c8b08365b2a782c43f082e115c41a88370fda45ec69b8e79086a2e9436d91bd1c961c34117916c85cb207c11f826f1e0a112c38882e51956325464584292d910b9613787111e0a112c796841708ae20d441b917b22e21fb46b8873b05c93cb666e971719651c46796871119293cb61e383b719653c165c38b9d2e5a2ecc210843f08ae466cba142e597260b9409296ea9df3112c9494e5f868e0d82385c52b0e152806787813320151d3e0688ce085cb3514664423f832208fc21a975708a2207c137879f1df20b9472f879f08a20b0c3a7923706225b9c131829d23d61d1c39d8f048e9f08f4500879f08a20444b738f3523ee56f48f5874e9df33be40c89757103e08fc21a879f08a209bc72fce5f2dcd3be60c89757103e08fc21a8f2d1df20bc42288f6323ee22c41584f63aeae064440f823f086a3cb479ac79f061a4192782cf05025e3cd2796c79f08a20b0c1379237062247a48f596e70e56477c79682a11ec53cb6137873b21e6425c8ad83bd06b2325277cc191047e5d5c500881f086a1e7c228826f02225b9c77c91f72b7a47ac72f94970e9d397e72f83e29df35d5c186881f032208fc21a8ed78f3e419272fd6212b2e1d223a7d00720324ed41cb906b1f5e1a540d6874e9403114432786550dd25aea11fc1912eae0b0c11f91c308a207dc40f87a11cbe1dbc36884132cde09bca3082c305da08f411390ab2dce143c0a98f2d140204bc7eb82a71df1397e0c89757058608fc8e184512d0209bc0c89757103e1e84161823f05da08f41138ed708a207dc85595db14025be48fb4a01853a143c796812f1df108fe0fb975708a20644161823f0ede104c40f826f0f421e248f186d10dae3484b3781f708a21dbc209812125ae143c900804700863fac7ca90fd0f0e44cc29d86112d9d08fe40f975708a20644161823f1c965a04725826f1dae07dc228879d14020b0c72f96e723ea039c36990ab2bb6585c32d91f70d2a588211fc1912eae207c3ce8451058608fc91b8311053a47ac8ef96e71ec71cec7b1423f832208f41379757103e04840fb845114023b5c161823f215647dcaed96f9a3be207c3ce96212dcf0d04659566fa46e59bc18856cf86ba328ab40d23706221abcb37c2630dd13b5e4ec8a05146a27bc210843f23c20ec4a09423f8226044422881f7058608fc11e80eb0046576cb0b4a018682) (q (ReplayFast.packedGroup 6 0x14bc6c181c9010e1f0c910983508fa39ac26786e48a9f343414f829b1c1a1dc43b78e130d3a616c73a43ab9a1a0eac709869d0a9e1d7c3b187591cd26184744454f9a1a0eac709869d0536382c70b43ab9a1a0a6c70c8e451a1a0a6c2a783ab30a63a2a1d5c0591a1a09c43b8876f0cfa1a0c1c283ab28221f0c91087290a5e4a3a1d5c3ab0392070c6bf8d691bd61d646c646838ee21dbcb0b454f9c8a38c434181bb039e07240e18e231aee36542a792168d073914718868300b209c46988e332bcd34c642a87cb010e50fc37b80291a6238ac6bb8d21870a3482719c5611a1a38747194e459a1a0a6c6f74e1d8ee24d826f7c75f1c3116063b885809a1b34346d34d499a42050a689c7712ce1344637d8d009a1b38046a48e1d1bde34443a88d0d1a25160634d85810e8934363b891df1a1937be8388dee9a9337bc8388e1d1c8a1bdc40987c900ae4d943b9876f1a921d446a392a71cf9352670e8e452326015c37b88130f924d9442992c30ac21d243b9876f20ba3524953c2e92d694a3e32f933ca32738746f7822720e2464c238867f0df61dcc2f684110bc6176c71b8e590e0a4a9a8c9ce4510261f2440892211c3a09c48c986fb1c41464e02b802d251e021428a8e370dee3954af48e50a0e31dc43b790709c8b38748c98e451c3941c61bd96169c8b4ad468f4e1d9bde0aa46de4e039c261a5c7374def9bde380415a4def8d52089c339961130ae38643b987711c26196c7018e1d005a09c43b887471bde015c72292c910261f2404281351c6d380ec34985f04e241c4c298e02a0e30e6439c9070b0bf56f47425071a0e24b0ac2bd85f1c02341cc2b986b8d1a3432c34c7710e8d615e3b99856ac231dcc3b884732c21619e0a681dd036961963b8876f0e51618e3af8e58b0c319fc3b8876f30b1382e3b787511c1638542a5978e9c33614c70c585f9c021a8c15a585d89ae11fac2dc7550eb639c473198598a961ca2c2bc6e91a19615639c8c5e93d71ce44f5585387fa10143b7845d0f3561462ca8748b09f39743ac8e08b09b19f4394584b8e1a1af43bb4e0b8eb21d5c7054e0185560a741538e011b794b1631f87449c271dcc3b8822708e219fc32d4e019c021dccc2592c51c25612e23987730bda1dc420885e30bb6089cc2587050cb61a5cc264e338eb238cac26c7591d09612e33c867d0dee5e063af8e7c9c031dcc8c986ef05f2612cbc091fb1c015e06bc086fb1c6d5e06bc0881310a64b0c2b086fb0eb222dc72e584b8df63822700c7591c01464e37d8e5480bb1a2c139805d2326244ac0cc42f3031612616d8234b08f1444363896cb08b1b2c3648abcb0873adc14882851fc95a3e224927f0ffe5a3ac09c43f0bf2604ac20c5ad307f17d4311583d884e1b244b6583b885a4782bc3c0f90a1a5e1ac1cc3bd2e4960de30b844f043160d6016866309015c7616d82892e395c061bd9700a6cb009c13e93649ba300ac6e852c38d164b0ac19cfe71ff209dc75d4239807208e2c18c8c52302361abc8d7912a4560be3048554b05b09d476c582b8bce17642aa58298c2a5352c13c60f0aa909ae035826aadf7004cb7d58259596047451c582381ca0bc212dc42b04b560863658bc4b03f16cc3135431889e50c2c0ecf6f1ef23dec14484b31d3d606e0c6844321b960663cb8786a30718242db918285eb10c411d82f4ab5f181c310921b232d4d7ead786dd0ee64d7a99bce2d266e3562c0bc347233960561ec9556b02710743118d57111a22548c0883b2bd61d5422b48ad90ee22b2c08c61d0f414fee36793fa8e431b54390878ab01f1874c06c7a10f11602e2d3876a90630aec4188e2eb013169c311580788420802c02c0711a79600e39c8576b00311246ab424b8492092c003863f267d0e76302839cab9705e4ae543ab80b20eaaae1c02b2b85083e221820ea9eb05c4a7a4d938c12364aad5c4212b551c2e1a6870aafff103400086bd07f60bcab5dc02b1fd54efe03793be8e9b00e43a64d4fad76353aa56c445295952162229484a70f01bc9c3468980ca1a224b6c5f912d95ff6245939900455fee2228c58afdb106cbf655db83f2576a6a6c66f1a995fe69378622afef5fdc078577f8b665dfabfbc01902fd5fd62128202afe710dc20957f18022001c07857ef9b2e3092bf6d1b504054f760b793dcafd719ec24857e9a3ca1b32bf3c43d1ab15f963f68d45018a10c417984071add45be6b78d45080e45babf1c011000e03a2ac2d5850c495f8634f865aa4f313a493c57aba71e164a74bd7ab1d2e04d479e57df89421572beec4330f155e46bc888ca9aab355431257db978a0cd453a57d987fe0fd41c440ed8032002c07657d782a205fabeac27305123b62bc1c2272f055f4e2e384bcafa310fc93857cf817a104abe6c40727595f2eacf8a54a73314949cc57c98a4a06e26bdc4251af55e5620d8202af0708ac1775757af065e5419d9756af2b5e5452757c78d7a00029eec52927b95f162259586af87567c55257c18cde19cc1c457bf8312165296fc5f90bea335a1d6c44525be0eb2bded7bd165a16a466957bd8b5e168459757bba82a0e22bdcc5a70b5a2ea2a57c431295d5ede4b5833512ed5ed621995a10f1541be30984ea9db70d24205834b2c613b368378edb04e63b32837c28904fa41babd9c41b2b8d47d61ed817923e9) (ReplayFast.packedGroup 6 0x344629a853729a5342623a847108ee183c2aa967509da1c3435e80c52ca5340601d939c99f31994b8e498f8d5e1acc18b49818c7e1924370497997b60594572495f80aa257a12fd36904bd257e01581c3051a021a49ec1df2c39212e02a93f28ebb109c36485f90ef51d06331898e8e6f1cdc7d0856920651cde2b385651f590eae33283aa8e0b1824317468988c6117421787988b030a2c143900e8a9f257c08189c288231834c0c43ab85b60a1c11a41e78a9e104472481e71c260eacb8886891c120dec72c875d0ea61602344c75b0ec6160672e868f1c99153e2c084110a9e39322c0c4ad03cd153e2a784111c12618cc3081e68a9f10440f3854f095a39322a7c54f08220eac0f38e5d2e220dec3a88e588a9f079c70986950822395223ec429236e361a208c6fb0822079c2588dbc882310440f38e130df6153c71d868d1c7d10460f38e1308221dcc23887710cfe4af434986fb1cdd10460f38e1308223444c358d0688231be40f38e13075604d437d85811cde39ec6fd841108f916060f38e130d020eac3468e6b1bee205c69d8027256a160223ec8170d1e350c74280270d11104613e8dfa83cf079c23e8dbd0df6104235fc0691279079e0f38db08b0309f4097805727f113ae13f8da68823079c71b847d1c9a13ac0f38e3708fa393423987730bda10442f185db044e19f43829071309d13ae72c87510eba39742c08e4883cf36d43b98737259613ac6bf81e70df239aa0f3c4eb1afe1cdc0f383ab081e0ff43a086bf018a0bcc425803f23d20932425c6f51aed1d063b9840f080a1ba4377869906211afe0f384930756203c3a0884b052e0a5467c86bf1bd1212e13f81e68d7f019c09b86bf2d951d0613f8d288e6f13ac6bf86f91cf51afe0f484b483cf36b4275846b07561dcc3b8876f044e079c01b884b0cc61d04339898109a22fec4be897908fe196c41f86810d1a1a3c35f8e850e6e1e9a4c0c7410ce6212c33181e7006e056c27583ab130261942979637090241c44248e090f9634242598d009a130164698498182b6176c3b785e90aba34223a0c84b03ce056c27583ab0bb61dbc2f487410cfa15744c086f51a13396429d8c010d8e2fd24c0ce4d1ce2134429d8bf48e83212c33181e7006e13ac23583ab0ee61dc43b78227130239342688bfb12fa25e423f86bf0cb620fc34091911cde1e9c95e86951bee39d43a0933293031bdc425c4eb0ee61dbc42591331ca1212e684884b03ce056c684963709d6124c25b84b51afe2602684c1e709d6347469686fb1afa351c333853b1afe39ac4c08d089aff1dcc3b791329afb0eac2698bf50a7639f474193af1ce134b63b8876f309934760f3815b09d6176c2f4855d0cfa41c468e85b9075634b46be87390b8614146014d7d8e722fda696c67d0ee61dbc36e8e6b24aa417268ec7730ede1b7473f8e0f1cf61e643ac9391272e41720f3c4eb0756176c2f48d1d2832079c2aa8db51a5a134c2e1850b17f134b66da83ab1a3a50642f485db03ce1554275876f1afa34b42e186f50f3239da696c3ab1afa34b468b86790df639aa696c3ab2832351c6be8d7f102e34b26bfce0f0ebe39aa6a3c3ab1cfa205c6a34d7d8a5e0eaca0c8d7d096635fc68488170cce39f2684c3ab1afe205c6848059005a4cf409a95b69afb19cc1d587730ee21dbc11384d112fa16e42e1865b17ee1a3c39c87991d1d079e0f38db4931f00ccc2e41e787563474a0c84eb0ee61dbc6be84d109a6079c339898f0dba260633983ab0ee61dc41138e7d1302196c3468e7a9303260425985351cc9263e1d5867328321dcc3b8876f044e35fc40b8e7d1a12199c02c802d026a02143e19221090239ec346865b0e26263a6bfc6730ee61dbc36e8d3e83cf134c26883ab2832079c69683ab2832205c70797811cd534b66968d470ebe34ea0f3c49306f2079c25a4d7d9a3a13ac1d58bf51afa35fc1bc81e69aff13ac1d5876f17f61c4c68e83ab09d61dbca0c87731afe39c437a91331cf935fe70a83ab12fa1dcc3b882270ce6196c349868f1bfe3a241cc8be29afb0eac275876f17f617fc4be84930ee61dc42f185e9044e12d4339865b0d1e164c5f1871317ee11144604d1d89d60eac6be8d1d1b0635fc5fa83ab0ede2fec83892a29b0735f468e84eb0756176c2f4855d2c6e19f46c68d891b0534761d584d109a6361440b8d1c9b1b16e45fb92550e7236326c4c7730ede1bd436e8d849aff13ac6be8d7f0ee21dbc394849307561dcc3b883fd0816089c1c5824f001e00fc32d84b90d1a36226bfc3ab07fa176c3b7840b0bd219e433e96911b0a362c2ae84d117ea2fec38d8bd89aef0a5c6844d6980b200a4698c1c9010d212e33e884a9a2f0124a004d0d85024b22425c3ab0ee21dbca0c96370e511b963b7879889d70eac2f685db09da205c2754683844249a22a7ce0308fb089c339961087570eac686829b053e089c23e867d1b7a37bc6e443ab875636c223ec7730ee211ccbf043ab87563804686829b30a6345a1d5cd0d053e0eac3b8847d0d021a1c3a38e7488fb343414f829b0756383402c827108fa19f433f8e711c4e1d543b0802d1cea398c70e85610b0a579c4258d9c88fb343414f829b0756383402c87710a9e389c23e8e710eaa228473a447d805a343414f829b1c1a09c43b987710ede585c394823b070a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c512435f8c9a194c4d68d3b146a10bc51689c7119e27642398021001e1bac1968327120a262c6988a190c0a0d7c499817d079a3e2a1afca2d138e112446789d908e647344b189ef2a1a0d1c1db835f118926b651689ad138d34ee46789d90c0e28b44e39763240928b6322800f119e28b4127898b0c9a005c32b89ef267e1d1c39d86ad0d4e42e4139908e945b233c4f7844d08e61934010800f0cae1d1c39d8a2d259a3e0a516c45d085e35f2467c42b145a262c1eb92c7145a262c4d38a2d1316233c21583d708ba10041ff89c72baa26b619089ac945b09c432686450d5a1a9c329864d0dd241424d3c3d708c525a621f89a688e711cc499896902c627624b4c47302b625a4467847108ee1c943a5c6110ab911ce6bb8a0508e60ef44f744739aee57343268d3b13b20f6c00b933f13de262c23981e90cae1704516874b0e7e401413e8ec89a7734ec23949a7882e269ca7c4d89868e0edcb374d858e760efc12a90a09b071ce48ea8d709aff41dc13e8ed09afb28d4322865713b21cac38a83b721e135de6bb890508e6171c512816b13b20f6419696d7138d35de239859f02b635dc512816b13b20f64aa689c70b82029c51681eb1c5e146c39c81892a3535de2e384729a7705ac2e38a249a6311d423886db01ca4842239c8cf02b634c4512847302d62762239c64d0c8a11cc2388d7d1aee0f6c69d4d77920a056c322865708e235da6bec15b0c8a195c2388d47120a35de6c4826f02d628942ad8d310e55351e05381f49a77029c35684ba9a6311c423b8d2d8c22155a50fc41d2bf1284e90e862692d328940b2893292171124bfc48f5aeb221843f54893ac5660ca39ec5130c4915de936862089af135c509864d0c8a11cc238890a89af135c306800f08ea11c400e85770e7a224c27645778ca6193426b86e90c1a1dbc509864508e611d423884770d5a12dc13882ad054a34b42f886150aee11cc4b488f5143d34b600b800f25aa000a50fd107222e44b499790a892d3433447ac50f0a0e23d2485cd7f096d034e0698f1889af194c322847508e202cc26b860b0e7a13b496c86df01ca25a408e890a89af02cc2398471096e194c32686e914261914007801d0dba287c283912721f2135c7958d7f01d5344630a85929a1345c4b7e4a1388e611c425a4a0f8e6e3e924e8c6150b29268e22187fa92fb113ca14492d8ede1e6a493c6e9062923ee22692a4919f02cc51a46658cca6122421c2d92ca51fbe22895968fab110cac2474188a2461239ec60b2b451c3e314862b0be114ee0b28f7889ab35dca9b4495afd2365a17ac223044a1f3a0c9c60728d2361a059c19301660bd4512873d09aa1dd4a8e8a250c8a195c29d87292079119e299882c85eb135417a8db31b6a1fbc82042f58326008400782f508e611c425b80a702fe02a425a873d09aa40d4688892d0c9a11cc7bb902b039a07048058fa3275649ac81c8ffb0cc6019434585ab2656387a17ac4671b1a064c17a8a0e88cf195c3ba81930c8a1ca439e8d110e26412217acf2d11f5064e0c985c31a7507562288218832702cc0108017001e007417a860f142a1cf40c988c50166075217ac0b31a6223140eac89713dd057623a84710c1e13b2059c4d50c0e18940ae80b308e222343f691811a8a361c06286bd09dd057639e815d111a064e3f691811a8a135c6c3415d89aa181c31240b389aa181c31288cf0e7a1354303846708e2222c446888f10c221c43f691811a8e1fa4a9b8d45232e361c50780370e821c3433386bd1b0620fc421859f0b8e16e43ea92050e1e249c50989d102ba064c24a80d9016202cc27f4193aa6e05746a280c502b6233c2338e57018e268c3d282f5025e064c0ea897c914f1c4cad7473d89aa1cf23b2c7750f311cf6238901a8aef193432b874489ab15dc26a873d1b3a342239ec50b09aa1d9445344d58a16135423887650e7a28946d690291b561fbe315862923551cf626a850b0e7a170c6c288c524f628b23b2c7750c8a195c29787290ec91e9e3f7886d0a7d1d96238871320491cf62de85c10b7224ccb398a248d8710ac23045779afa1d94684850b114d125606486c30f4a1e9c0c984950e7a15da684c4d50b86363450748a7944a28643078d2c8ecb35f46a3888d114e367426a859f0c0e59cc3b285c10c4624ca3b2c71309aa167c303847308e2188c6848a2d09721a8c39c87649b3b13542e48d8d2ce6249a6cac43f08ad3426baf96731b12029c49944d59a1211c423984b5096e1dd432686450042003c32b86ad01560ab405482ab09aa24141378d890e5605f4baf855b144913563ba86530c8a00840078657003a34ec0bf8729071a363436e80eb09aa283cbaf89d09b1b182c69644d59afa13526c4c90504de276226ac4711b1213548104d8988e23c42684c4711a1222343f691811b0636146a291971b0e031435e84ef0e26283a6bfc0a90d593426303862308e211cc25b8d090b5a16cc49680a71afd361621487ed230257f46a24d099a1211cc23884b70a1a141447a85b3014e249a6c1c7ed23023a1ca9b4d7f8a1a23ea6bec4d309a2560a6bbd1e51b0d351e3f691812a6e14ec8cb4d3b88e211dc3048d3b0aae350e386815b29a534ee2388477305d34c623884770fda4604a9b919702b61c342ae4d2d88ea11c4ad184ed1a531af468ec0c52b05) (q (ReplayFast.packedGroup 6 0x10544b8898d0c0e57e43fa88bf0e2a108aafcc98d0c0e195432382270406579e36f943091bb08a411388dcabc719547478659044e3c648088fef28625c3c4cb835920b557460068015003603a400155bd845608b421697832f8e104aadbc6db086a5e0aad7c44f085e4722ad6c28904e63b8248dc16b1235531e30594c69d6f610c75b8ffd04ee3fb2ad1c3b12b0956861a383b12a05563605297a4ab0b342cb93552f887e4702a8ed5231a162312a85c6c913b553264cb8715135d52e648d8715126951c64cb8163122951a64b88715131950d63648934a8630b7416c8feea85b24d44ed83c5140d50a64ed8719144d504638989d29fcf3f9c1398ff8a12f0d1c84b54018a0e53229fdc09f047a0aba9efc72527bd44f63489366a1d31cec55450d7a27a435c3a990e8a27b1d543ad913ca7f3611453f86c7150d229e2d688a6938f0fac4e34317862e43c418853f3a78a5a8a9e5d83b11190ac615888af12d54f16008800701d54e76227955ea333066c1db873f088646626b9cd7304154e5e14e9614a72b181406897ec8eaf405c8068757201d4e2e30b91e4916b114445a48f591ea34da9c4c2cb27f54e1e0c785a921b94da6228810f04294d963379224a6c31c642a0532f8a5206ac2cb532b887e0f4c982d4ed0fe6135a96ac4f70fb623143c652cfb06e49f46ed4e6f85860c448e18e6f05d9057620d815c9e57156498285549b7b10fc6d1c4170c0e5d724d4c1e71352368c795828b1b794b2e30b88b5001e0862964c0a503e94af68bd927ea56b106c1e992a7a36a598200ec60102d60072952d26b05ee12d2170c2e105ce104a951c0a1012a008a947c02d00ae574293ec0b70086003a934c7252d3949366e997ad09dd48ee1c68dd32db1153634a92230d5e061a029c0530a99485e357869701010016a9b80051a89484630a938aa3cb182c31951d5808e49e4248867b0f15461e35880bb0999003e0079186a36f003ca1851ab801e5ff28d3c00f2f69464e00795aca2fb003c9e24f63801e3d8a899c00f271142ae00790aaa20f003c9ca50f9801e50b26a7c00f1a9d01460078050a1e3003caf141ad801e06b285fc00f247542e600795a0a153003ca85509b801e4e1a847c00f259d196e007927c830f003c0c34081801e196a011c00f0045015602a81c3010141c63cc960e9c0f381ca1a4d7d8bf235f2812c02b00aa021a689c5e30bd2344cc284f6b9ed61b243638c1a9ed7327c3658c229137073c44d4f2b8ee61dbc789c66d0db93be61dd8ef89d1f19b436f4e518d260a94b0a4dd180ae374267ac1e705160a5c67a4df78ee21dbc33d98589bc30a2c1398df69aef24e44a2831b127d34fe6bb8e509a4b079c69f8d251bc134fe16d82d91a7d33be0f3840f0bda0ff42ed876f09da33ba692c2dd1a493a2e2688be29d1314343124e878a4216dc2aa4e8382ca07fa73fc00f05e60bbc05b924c9cf7101c1fc83869cef01346e993e3279539d600780dd2f5d39c67cf8ebb037a3dca5ebcbd715d20f1c5724bd7879a0f4c5eb497982c625e22d2ce710b4a2ffc2d48bfc8b4b16bc2d28c029ce32bb457885a115dd39a6bde8e689cdf003c33c95e29cd7003c02880029cd3335466c85a5166139967328ec104fa3ff2732c29704fe3ae272ec15b22c539562b7902c9c9b45c4a924e49883660e2722c5f51c3338643104e3f8bf6145c312888b22f65a3271dc0d11e25230638985ff118138de21e958a9b2b16cc1e985fb1b2938ce28b86269c63043c22892369c57105c1e284569c4f1144a384e238c321d026cac623112a20ec26bc41b1b29003e26b800e935b3af432bd00b03923dda326c7a120c9135e326865709ae16f43a289ad2b7a418a70ec3eb04053866b44888a940b16cc5024e158a2e384e22492709c1f11348fb4e0d8b5a567a705c42d2ac538262bb88969c071884700d26d24f537fe1f587929bf72234c0f4def884a59826f5c44f0d1137a62258d589b631ce48a048af915e0a1c1458273213520c622488309b5b48142d394b8801f003cade8dab8a1640ea6d3c4252b26080a6cec5b30c45363622480fb293535f63da877a9aef079c16d8fea9353103c4d44d3b81ca13b269ad7d51fd534c68eb86cc946b21d48d24a2d8bf65fe2512cd3509f528662229270940b284cad549ef885a47323a0c10f0e8127aeb94950c93b3031409f4807900e00024e3d7a9111926b639d89ea9353079c177498b88965fe24b1c15b018a07fa499d58d1b2d241621282dd0405233e0f3840f07fa0bba45dc1c91ed520e620e8e668fcf5f9c8be95c68e9759840b287e68ca720e422b4645af42223223bc0a7028111d684a8273217d11ce307855c88e3141c26188ba86bf180438c91a682bb08043f680b3906e3652010c7191f010076b9594ef0a81005e283952e801f11cc329864d0c8a11d432b847106be281420d80b3146a003c4828477106e1fb410081fd1a6e17cc06280cf143213cc36d89a8801f0d7c50280b3146a106c23986530c9a19140108017001e195c00e8477106e05743f689a9040234c43028a1482bb0d7c502841b08e620dc3f6820103fa365c30080c5143205745124477b07227ba1afc35f075e28b44e388cf13b21084239874b08ee27bc1a383632ca220623a5c9c70042003c0be83dd064e262a23bc47108ee1c3438a8719146a) (ReplayFast.packedGroup 6 0x351267dd4ed112e279a4add4ed12b5247639d891c93cb182c96c4383801a007c24196c130560e0c0be49d3aa1e20d24e1c38702f255224ded21b301126c62de863493431c14304947a932f10e421d88250a9e26ca4cac5f92bd525feb3d845692df16ccacf49398b561cfc3b4492988364a9a48dc8250836115c41a883722e21fb4a86890d2cc6255a48cc91513321f1449f48e58bf6115cbf68835018a45ec702820c91bb4604ab34825887a10e44a547fb8b661df62fc86228e5b056c8c1454f845208ac228897089d716bcc1f447588ea246c494447582ca058c4e94423932e0ece20b843f238253e21b0c36106820cdc46f436191da0ce44ce42d185a2264c19b89b685a30c84195899c85631964158864f0e8e0d84168844d089e10dc1148015003e0ecc1eb83d9035e35dc211896f12221cec0c68fb705fe54f2211c229044e1cec2118919031a3ec41398fb6884708a418d8255122a06347db43b385621964327874706c2113411483b308460c846c2896a884708a4113896f0e760efc850827321050ece16884750562113421183b313260ce447043b386420cb446f436185621134396899885a30b44158844d089e10dc1b0893f128e252c4a282bb068e107c18d8939076624341da882910321df21d9c3dd0452089cb1a436185a20ac422683b306c21fec4c9436187660d841588437104a13ac18f854f132d13ae47288df11a21cecba043b386c20ecc275882593320c7c47344eb85620d841d9843709d6239446f83472b825a0a275c32d07670ac42268993136211344d9864f0452196411387470e763fd4118896f07ba58d21b0c2d10562113421b86f1132626c44d9841f068e1fec275896f04620ecc1b0881922e2463c4d947fb889a26cc4d88347086e24640c683b50ff62094a5847fb889a26cc1da8347083e206c3bec16306c5153e3fd891489d7029446e42db820654fa168c70d05621134227843707ea08a411384eb05a2265c49f899913261c6439d8897299e2694463896b0c22209c3c3877d08b258d448a42d189d61964158864f0e8e1c34208844d086e0fd42a782d10f0e17cc30882db139a274c39d85ad1aad0b6e20f8719137a0b6c4f242d1889a1164168872d864226ca168c22705a20c844d842d18e76107c1db948505a2420a2a7c321138513ae158844d299213ac2a786bd0e5a60c444b454f8cb2193c3a3844d09d61b242a7472d8e2a27322d2c41f05b5153e82e87150e762732275c32113910b6e15d948485630ac43b783fd2c8a13ac16d864705621dbc32a86df0a9e1be469f454f8c8e19643b7872b0bc6176c73e872d20b513ae16d86470cb20ac43b7872b0caa532436f8e7d0df2396216dd16b259a11d416d82b088eb0f5cbad42db85b625d432c864f0e8e1cec6e642db8452089c2758de11bb90ac6114800d04560054116801b056210bc20980010006574435e80f11b7e0b6cb77842308ea04dc1888015000604dc00086bd0bde17942f581f70452007c83780a9014e129425781af0b2a36dc09585a50a9e33ea23ac01500060314114822719e60acc4bf898712d616b43008da68847193c32386ad07ae0b7605497a485b70ac4006801b002a08ac116842f0826000c07885dd00021af43c585ef0c8e1964397848320dd0ac6323865908463d04158847505b610ac22d82dd0e5626844ca94351f3a058ca854995934252e43648f6e85bb3d0415882db0856268423a84230c8e08a432c822703d20f7439582dd28d2416c2ad84b125290b7632386590e560034113801b05ba029c07442db88ea108c115822d0826089c16d8da088eb0ac41158015003e08b423a83d9085624544cc841303ee24fc0d78d3888eb0ac47a086470452003411580150cb208b423a841300065744395813706222654a648dfd05fe359223ac6470cb2116c39594c9134211d44b583dd28212686006801f03ca05f223ac229044e11d2158cf4108461af43278647001a006c84a89af05621b1c4d08f230d590ac611482270561425684a8227045222bc13892cd8c9e191c3564f6f844e3dbc4ed50959e82108c364898d2eb61af4006801b0d96286c791c0a9096203a427742dd85ba0b6c7914f4188463d04a38846308564b34a1490949edf058c7b750958c8e08a432c82270e5635fc4b582db212950a61148227299251a416d8ed504fa41ea966c647001a007c32c822711ba4b34395942929920b6c7fb5429844e4254a148f9c9edf0b6c7b754719e821182a14c2db28e13d06211822b045a3d042098f4108ba089c1148cf30c8e003400f86591b420b6c4b5916b11ba4b34a64872b282351c47c04f4188b63d0411382291125416ea14871528213d0622d97a5131a1b244b54d7fab5a35fa4b8c10f0621108e00091c90846210e138864f0c8e08a411386ad2529108e21586470cb2089c2118f4112e226344b5872b0e2a210a7a0c42b2bce1954114800d04561964113801b2eb6578cb878e8f01d204dc8088fef1ffe416c1888f4106b20bfc4d855e78856003400f845b259a57e44ed89972bce560a421c8431fe557e632386590e56089c9864423885608a4006801f044e108c4cb896b055e237496695f91229108e2158229001a007c1138423055e237496695e72b0624d4afc89daabcf195432382272bcd57e632a864702c61b7c7be44238856))) (q (ReplayFast.packedGroup 6 0x1fd445f8d870d7a459c9f789ce8167181c11582271a8a38b406291b1139d007e11495c91c1d006e3b789db06c10036211801b016611541b080b308aa08ac11388df0c0e003435e8d87117a1eec6a280c505da10c43a28e2d11a10036115845506ee003400f822705e2459c062817d0e8a35143fa88bf232e1c343d1930c88eb1dbc21a97830d7a000416ec2d1082502ce20d82dd0de6153c115822d044e02cc3b784352b6e5e0c17689530d7a031430280012fe65fb2059c41b044e153c4b28d0b01650b7616e833d07a6244200dc42311b2153c19e84750dd60ef44cb841b0036029447395b7104a23944b248e78caa191c115822711ce031417882ed086a1b72473c9970836115c41b87ed2fda00542f98944803708ac113898d086a56dc1768a2712f500560068015003e006cbf689870bf62852375c9970456089c4f88975086a56dcac683db05da278c6fe8a2688eb089c11588d90a9e08a43ba8d0b11aa1fe41fa8431062211d407a88f3132e1baa46cc33d08aa089c1b0841b11be23641d795850682239a46cc229044e0d04b1a88d891e7106cad148df8682241a211c2b1133a108c4b5895b0646237c4c982b1133a25ac2a7841b127e0f44379c9d32b8d108e479890d1332108c15883e31232195432786590e8e1cec379906292330ac44ce864f0456196411689190e8e1cec0fb84511b9a41ac209843306ee1e72211c2b1133a0f6c211490d8c9e19643a3969b133123ce158899d077a266246ac6550c8e08ac11382ed1a825e0a018c031251a08d2421d03b2046134482c46eb841a252a26ec6170b9218ba168c84311e6235426e854f0dd6255c21b83f50456089c16895b705da031419589a48dd7195432788d50a9e1bac47982d12b6e27d447bc5072075137646a88f3108623dc50d8957086e137430995b71416106c3d08457106a20dc8b887ed128a243448d93911239251600a801f014a55ac2e48143037257840f644dd91aa0fd44218a1b09ba255c11486550c9e1ba418a80f5128a10dc1fa822b044e106c4c38d7b08ae031441a82ed22e2279a4abc2dd12ad25168bc895289bb195432786e90452005400d811f09ba5e4c7a144dd91e608ac11389452a1a0b4446295b705da5e0c42c89bb018a1af428384c30c0a1372513c0c5130d286e479894f0caa193c11486e908a60c5407a917885bb0ebc16e4a0b866e25aa4f3d50d127d26964dd89878c0a5fb2480c5c90c6923de32a864f0dd24192479c64f0c8e08a411388f311ee09c4356890108b222ba47bc76f11ee23cc3cb842f11aa116415897830db60b744c3897512f617ec2888a1892031dbc47bd5bd056123cea5589e691ab0d844bf876f0caa193c006801b085e269446a8a0b120217ec2258a1b239217bc51386eb2ff249c44ed85ad0a2203a447b928311e5289e2178dc294371954327865925b6239c3a391f294171e5c4bf842f0ede193c1158659045a239c3a3873b1d1a104c22688e105f2279e32a864f0dd641924bfc12112fe0d824edc44d2b7926de1a0832d136d27362108d3692b75edc19d8331133924764ad92af0f8a279a486c90d123a35c24e1c37d07c5255e1de897486c3003400d89c312ae0d824d7c7f32c9d25fe4bf89ae938708ac11389af06c210d417649af8456089c21782ed056126960fb876f2b5d25fe090800d003603a44abd5b701d5251e0f183e6926b040c2838f54922b183496c482586ee28c23a2c9cf08eb27341c1d6c71c910dde006801f0e8a20941c185b702fe0ddc23a85b720b6191c32c87291f010dde48a88250e8a0e0c2db89a50c8e1964394801f001a05fc116822706ee0e3a48ac8250e8a0e0c2db89a5075e24d421f8946870724541c1895712fe11546c283f51b412696323800d003e1964113817f28a925fe1c188250e8a191c006801f0cb225fa4abc383104a1d14323800d003e19644ab897f8e5605f48c1905b1b6d255e1c189151bc10e0e48a88250e8a24d41e98957070655243048521087e185420d84571b8a20d21c1c745104a245449a83d312ae10c41c189ae92af24d4323800d003e1964395817d13b6460c0b1905b1f190e0e1fe83fb104a24d41e98745087e18546bd89291436289c3058521070617c24a3c929144d245621f89148e5b1c343964915875e106c8e2437788620dd41bb9183066e2454b3989a4904b1d1470287451386251c41283af0b7e106c32386590e52255c513860708fa115cbf686bd106e03143f6820102b6369c4d28495298e282a4abc6470cb21ca43a289c3128e20941ed83af0836180422b88370fda08040ad8da71aca1d144e183af2f16209621b95971049251e1d78e0520b6106c4a38a2712fe10dc21e959712ad251e20d894713b65cac87e87ed07de504a4a3c41b12fe5d7c21b843d2b2e251a702c5bf2631270e4e187450b7e191c32c872b0c9e191c11482272c6a1ab444c4dfd878e0ef44e64dc5a5b2366c4b249c393860fd421884551b41370e115822d1b8637142094de188623612468c34111a136de23a94d29b4f08b411393589b4308a411582d12b920c4a6c2c22d044e0e246a183869aef056cb894d65935e0cbc4c64d3f8c2e08624e1c22d044e270a67dc43f26091d1632c864f0e8a10fc69f84d7106a45c467d4d3f887e089c1de89f113ce1ce4a76951d118a26643f68ff505b2) (q (ReplayFast.packedGroup 6 0x21c042904b1f0606ec0908049029a20348338667267a14bc0c1836d06fe040417dc1291e8d0406037863b2d8902be114900505024ccc1c98df105f2221c1528ff5258602bc080905c815f015c06c9027005a0884331983508fe146c2fe84c3015e21f43e192151c8215d20a5c2f90203250c83140af89863eb411380d9204e11a428d847b0bfa21f490a85751c3e3e0c0a580490f5202bc080800f1e8d052e28f814b1aa50a963a6822981b2409c17d82a51d9200b41519017053e3fd413882290f86488492b8d190756244c9fe852f20ba0b3c1ab906684530ca47c180d9204e0bec1528ec9005a0a8c80b829f1fea09c4114805312be3d1c7d6927d207e349c78f432981b2409c17d82a51d920a8c80b829f1fea0d64194439580f2501a1acd03f026a3b2217dc2fb243e40ca1abd32520d50bee3e3880f20c50366401905501b212c4764423585561eb2098c37d07c90366401905511da0bec4019055046a3fd4a0190171b96012c1ab8fad1c6a4014140805704420534256904b039e089c0ad8dcd08d60d647a3806f24fa003c78f80af017e009ca1f87ab11364ab43e187c10ac2158c3e9919126660e541c981b90f9a084c97e9415099e40fc09880d9084a0aec1f94359846a3fd4401905505f60d5c7d68e35200a12b48259403202e0a040e788910252511c409435785f6200c82a84ad209608d47fa9403202e073c03e818903e60d5c81985990e6e213c802829f05262bba1abc8030946415211ac80320aa23b4144880320aa12b48258059005608d480283571f5a071404387c324ae418c1ac87c79e8e13e481f4359861a250c332905c86af08d4802822905f6200c82a84ad20960d64267802b00fa012c0a6926b00ea405c01195c3015e1f0c3e9903f06ae08a493e8f1f1d2650121acc74d05f6200c82a84ad2096012c25190331a36419c1ac90170ce240fc248852f054649ac7d685990e6e0a240e2902517ee1f1c43d85050b690d66334802b2b860d64146942a8f5b08d47fa474d846a401231dc11904225f3a17dc2fb11cd13de37b905c85f723b481f82fb06af13e47a342fb9f060bec037806700e601c47d68ec920664014014827d06ae1d3217dc74d094640cc31d8ff509623b246e59407200a09f47c181cb0052167c6e68357255a3eb42b0856320c640fc13e8057010e1f048c88df105f24d6c109821112860bec2358221009a03d427b88f3055207d40da93bf028a050c3d580c523da1eb421185f3105d23ce8c88df105f24f6cba3843111e64d14a2d976c91e710c40a1810705be45f231dd03f0c761d36256904a8c7708d4802859f1f0618ec2588ec9051204d40e5944d0f86418c92b880f061a0a8c8af9017147a0c84712463b8d2608a401a8671024212b482584b109463b240a190330396016467c8e4320c6417483386af24f213a432d86dc846b08d4764874d206640fc37d84ab20a908d611a905511e6409c335805704e640fc09a928f1bae418c26784d1059e022482e42358e9a40cc37b823520ba0be431d906291e7239c3a688ed894640ca11ac05704e6347c8c882348e9b23b43a68ec891db40fc01588e70d160194139813520c6374434687c30f82495c8c8866504ba37cc82e48e7a0aa200e37d903e8e9b1d3481f4235805619843e08803010a0ce411a474d8e9a1bec82a474d84e613e47a388ed1e3e00ec9f88137100620fc3a688e691db09cc69388e78962409a454c5f90e2a22a4902458d805a1632472c00b000e06d2470c1f921525ffa46fc5112fa1236620d801e91ab3e1c0de8ee885c3079c17048d18b764f7a44ec61124d120963008e8286bf05ac1af474583ee582a390c3b5302d1afe01e86be8dd716dc90846858c324cba32ac6091d0d194e3098720847319ac11c46478cde4bda116c4010459138e27191868a9f1b4c74d447583ce377221dc3b72e45108eb25941688131dbcae9437788123b6a1b9c3ff2f990d861e0947c86a7079cb234329851a1a1216ec66d1a990b460f38372845b103c87c422baa2a222a00fc6530c45006e95e888a802b10d436d94b4801b108c115822d001a005421697830d7a000400d82d10165006e00d89c906c20cb4483401b8456089c21682ed018a5e0c35e9582802b0034211822b044e006cbc182f122ce105421a80c50e8a00542a78a06802b1d140628377003e0ca421d832305ba039400a83af06a62634ac6942c86a7031411482271a8a1fac3fa88bf232e0d4c1ac882905f63f9216ec9070c0e0f1cbf6401f8a9e272200dc00d0846006c16e82d1003d0b7635e8001045608b4059801f803e0cac4db88e081671dbc8f1401f91aa10c43a2832b044e272447989b280371af4211801b018a007c17586bd000208ac116876f05b9007eac18a068037108c115822705da108c35e8435140e10c44e7975f13f2361c45e87bb2a6e056c3038e2d1242006c32a86470db9006e32386590e5647ba006c423001a006c00f80b30456089c476897f140e11d41789167018a273c2a7c6072e6e351223ac8ed0d7a25fc5038229044e0cfc4bb8d0b1b0e227445e87bb1a8a04cc37e86a301560aca00fc01f08450d8621688d480370034211801b0166276c216876f11a902ce2a7894f06c202cc5034361845608b423a40b3844e342cb9f401b801a108c11582270036007c50389210166) (ReplayFast.packedGroup 6 0x11bc236939112ba20ac39c88cb0f19142648b8a0908d211bc2368607105a215c29e89f70a12249229ec6070ae6254430b860b0c5e1ccc2cf853d13f524de235846d2aa9064e234846d0a2a064a492c0d109b5245e48b846b08da143c27d87b91192225c4f049178a1e4e742b98dbf0d7a1e5c4c989550f120ce44a0487d8b8618c226cc46908d611b443e8a0909b227da43ec46f08d611b443e8a1d09f6181ca1b487d88d211ac236887d1bb603d430280d109b6215c43084fc90fb11a4235846d12ce136630186c709b24bb427d45738ae624dc3cb89e7122e23bc4ef89f710fa54348bc931b118a03d40c487ed124a248c0538e39027607b44cf80c502b610940fe49258ae624dc3cb89170c1a4abc11a89fe8af311bc23587390af1245e4f385730c1a08d448b88fd2c5a23a248bc5730c1a08d4a86833708da11ac46487b90a0603d44ef887d08ee233441d88cb0ffe112c4928e39136e245a4f3c44b08da03e44f1c50f293524964928d591421277e235846d0a0e529ca8649b787a6135a4cec7970c69264e237846d0c0a0344a04493790fa18d22b9c937132626742b98a2e933b26dc2f982348ae711ac2d5899d0ae5264e4c9893693b72314a7649a5883a571a4c9c87d08de11b4303882d0fb61fac3fc95372de211a423581c1037a407481684a51d7d15ce237846d0b561f6c4398572925724bc2d1892a926f264c49b846f08da181c41687db116623144d2919693a7283421489c988de11b42ff882d2d2526ee05381ec934b1d4c6b84937926e26942258615145e544c46587ff1cf2242405389bb01ea05024ddd51311921ee4235846d0a05269643e89a5136d264e4c989bb145e21f44e449b788de11b44db49cfa90e1e4a4e4c6150c5e40d43058507143926ee237846d0c0e26de41588cb2a19064e363819293671c34b5949a58be618ba4cec99712d525963ed896490fb167c2de85c910fa264c49749998bfe14f24c9c46f08d61ce44cb857090fb16f42e1899310d621f42cf8573132f4854463951290fb2884300887c9327170c2de859f10e6264c2b986011441264e2e185bd10e6167c237846d0ae628849f5887d8b3e11a423781650a7d14f6234846f08da1c4c29e887c8ae711bc235818f0ae525964398964931b0b7c168497f8f9a08724bdce150b9e36324bbc91b243a27324bac6030e7925b6236846f0fb525ae2e689658e7215c24afd1b503f9256e214896c92af183ca69919702b622f4aa5932892a71b3c040494f877a0f041db8b18929718343c5494580864c4c0bf493f8bf2527232cc0390cb1248621f841d302617e422b875b0ec2523ca91491d9ace16bc509491b8bee1cf248cc27d051241e2488c0e52a0924360878314920f04dcb2148e1851608da006c00d11c123ce006927c91db003495148e7801a485a2a6c00d0a99226e00692ca912300349674887801a39fa427c00d1ce9003e006800e907f00348db482f801a46aa406c00d234d200e0068f628fa7003489947cd801a42aa204c00d08111f2e0068cfe835b00340d647c9801a42fa3e3c00d21711eb600690a88f57003484d465b801a196a0c3c00d030d0206006808080470034011474d85c2093232ccd190cd64f42327d3410f0d18ee1448ee48c7309f476a42b194ca09f41448f4a801b0ac4006459ba8625fd21f9c60d09b9003600683f28b1b1cfc04343f38c9e19641f989de85631634158400d866e00322c6c2cf001915d6363847c89a717e4744447b8a2e60f21f9c74707571cec04343938e72021a1b6cd4b1c9a22ca1acc5210b6e165a1abc45101650ca66e980490ab50bee765827d200d0a9690f97aa84bb184c3c542358b7a4c5a113c73929da16aca4540578946015c11a903d094e089a02bc4ab1d7a129c81a825d28063ddc0e5805700f201cc03b8ffb1d2e05040f6827d1471015e2558ebd04ba500c7bb8029094e40d4251901b044e40f42cd88490f96015c13e82a480af40d475e8f7726da015ca068ffa84bb12ac75e84a7206a402c14981cf04ba128c80d8227207a163402b82a5a80e3fea12ec07300ee3a5c0a081f3147108d625382ab1d7a0a7c7fd80570552402c13890352876128c80d42278ce6089c80d9035046a0aac14f82a91d7a3fec805802d1c821f0c3e092212322343481d80870dfe485c81c8663306a387c2978f77070a1cba11ac235243e3fea11ad035203612ac75e94191eee015c13e936d1c0e1f0431c86632322097481c82f9128640ea114c0772461060e02292d68297031409c410186d61c0a043c08711cd03663bf8984815f19443704087845240143d680870d1a418a043d5b9010e3b2411482352009021e0439017054a3fd433982a9253e418a043c229200a015c06c9027005a0a041528ff5015e204440992210f92214c7208087209606ec0e481c31f063eb40a684a7101a40cc83392c30cce11fc99e84c30bfa14c451a40af84524014140805701b2409c01680af107e212494b87cb1c82021c042904b0376070c09082fb1f5a129c81992c30ac24efa057c2a51fea08a4802828100ae0364813802d015e40cc253904b266a40fc83381010c72198c12e814b20b9040606c902708fe387c26884d31f0641746908f1e815f0a947fa8229200a0a0402b80d9204e00b46e58dcd110e37c47d682f9015e21543e58e411ad2)))) (q (q (ReplayFast.packedGroup 6 0x247a284c1930bf611bc23685b3276d11a60c985fb08de11b49db84690a1216cc491446988d214240c9846f08da56a4462950d12a114260c985fb08de11b4ad493b7106e231420d843f2a461d6c22b4469832617ec237846d2b5222349db859f08d21fd441b85091d1223bc474841b087e115c8b187a707720ebc0ad88fd11b6069c8b94509832617ec284853d136a11de08784768a7b064c2fd85090f4e14f44dc8e2313fd14f60c985fb088a11bc23693b70b3e11a43fa95a9106e106c22b9163075e056c6a3446b86f6459a234c1930bf611bc23685d28327064c4f6819308d20e0c5014469832614fc511854308d224c423585bb120614f42f98607146623444eb8579138a38bc4638827100220ac4c480a503e627b40c4873b23b120ae0c9853f144614f43038a3308d224c42358579138a17cc46889d72cb627b2400c1930af2271429f8a230a7a181c51985f308d611a449888d113ae0f744f6965b131115e60c9853d0c0e28cc3028a170a7e288c2178469126211ac9639563075e26244f686a71366391a29ec19313da11b42378469126211ac6cf882b12c111ae235819310d228aa235c1931456150c23489310a7e288c3028a1713da111449285790b3e06240cd8961014e120c22782150216566a234c19308de11b42348a170c0a174c400846b145625944b0928113d911ae0c98469142e18142d5893a88d3064c235846914561ce42d5878d127651ac4b54469832614fc511860f08d2056ca3f4469832614fc511853d146611a4210842513ae23e44d5453d88de11b448a44699206064c234853d146511a60c989030a7e288c3c988cb0f76120c307846908d607f4062895921ee13bcaf491009207150c0c9844b0892258471189c48a87064c29f8a231206150c3028a17125624c413789d70842058c1e68937122e218c3dc83ef103623241b1927b0e1a5acc515492b832624ac5158d9f13ce2582495c739126e21943c648698f4e27b22a1c96d10c624da29fc1930a8624c40b2860108d211bc49588690b6214fa4b2c46b08da25f407a89648a8718042a1819308de11b4227896113da20ae39d882b2c5d150e0c985432396275a2a1c6010e32150c495886893b7171c0538483097d274e20d819b1ae5272e358922293931d4c3bc454388d211bc0b58542937f058c1e691a892cf113c30c896712f926f630c81ad043926de20b9838933f120cc1584ec923f225c48f4999816e07b4add803b0045264e2dd963a92cf23cc10c496592da218c281495d8a161882492c46f08d624924abc10b020e008a4a0c5f9137a48121d4c255075124962228743124924ee237846b08da2592495c46f125524be3cb8788925711b44164915aa6e181c9d246318c1a1e5c318453d8c0e14f2396d1810fda54dc396919686b318541ac490f8f92008c247855691f31c948de450988de11b428448d78e92021a43ac50709f51e9e237846d0ae7521c6fc453d88de11b44e7419383261154484853d0c2e1ccc2b98a2110ea183426e92d9125e167c3d3487590ea14f22b9c19308aa15cc3cd86350b3e24aa2b9c53d0c2e1ccc0c984551212183426e88f9125514f60c984550a7a24242b9846b08da10fc4ae94ed11ae232448787b9067a140c49d80f52ea124262de823525ea18d246bc5ab125515e6a76946b0af121d629e86170e82064c235846d10ea272c71788c71192209c3dc850301ea4b440c489f30e760ef417f83a890eb14f430b87410c0e25b44628e2f112e26d229ec5730a7a21d446b453d928214f42b98909128224544ab4959890651fcb59815b0efe5c340fe49578326250429e895713ca28724abd5c50fda20dc72489f2925710fc495490991ae245448449418326167c2de85c30b9210fc4958a210f4e24ba00ec71900391e9e234846f0c0205943d396628b1b1d242c6492b88de11ac39c8925ad3253b248bc79310ca24da29ec8750a7923e62d5892a91a7120c4ab870d278660ac35e8d1d250521d61a0819290e71f6c4ed453d8ae6235c30b853d0e6623e229ec607032611bc23689251a95064e48b853d273a064c43989090c2e1ccc47c89990b4616c447e8d9f11a521ce48b853d273a376c07a86170e8221d42cf9511128210a4439494188da256243ac53d0c2e245c39987411bb603d4c1b8189273a11b443a85bd2a2225044acc9cb143a255622489498a0e526a4a0c9170a7a4e74c1b81890c2e1d0439988750852245c29e86170b7a54449ce88738e6621cc237846d105a274c4598e6690eb21cc237846d10ea266428489be90eb11bc235846d10e921ce3038601145114f62b9887312ce181c48b819311ae11a4237853d12b21c4ca4889991172167c2d8886d121e150c053815b02d607d41ec894890e715cc48b846908de11ac3068797082208d431a870d12ba1ce42cf85c30b9215c44ac890f10e621ac2a24917832623bc2b989510c2e1ccc4fd9477137211bc23686010a13521c71744d98fda58320c9c573122e14240c98967306e185c0c487331452180426c857312ce185c237846b08da182ca8882350b3e21d651788753005136648b8509032615cc50e851509b1064e21489c91282185c39998370312181c4aa819314192556399846b0c16544411a859f1442600c4b688729283181c2b9846f08da14f44ac9491124b20b4459453d8ae6) (q (ReplayFast.packedGroup 6 0x1d242fd80871c2a258248dc91b0db6470c062850f0bf61894445888d22e21fb44f08a08944749b4c0f491b924a246c4458a2122e2225c65c49238bf6248c7098b109443222c44691710fda27345044a1d9cf6536c1c6474f8e9e24942fd80d11437384c6384a19847646cc178877f284902be32180ae942f098c1594965833e259408d8f56942b1a3418a41259e5204947a94a13825633945a04a11825640d2506c4830b8612da3b6c7190ed9282e07c96212d19191632283108fc704ac3f1454f8a9e0202504c8971911246e48d86270b662cd20b3c5b102cd281e1dd97ec94071e8482049ff80ea24c24e2c6d70da2020207bc0f70ff51ebe3d78e4881ef067c07b8749138927d639d8cb081ef03dc0cf8989085a1d244fa956313f7021c4fcc33f13d127de8f5834e93eb067c3a48087065a25824c4c989033d27ce44b8cb093130d044c449f1868e0edc87e49ed867e0ce45e0432592c20c944f4c73b17cd279eba693ab275e1a4c70749e18842080a4efc6432725228e33d88a293af4f1496949c59c9e25ac04349b98b9254424dac0ef135724dc79049a9a3d65a9a382c5c50e0926262848cb092f71c543898ca092eb3a248c696a88d9b17e4312921b0d9925b63f6916e92d71cec615496581f203ec5bb49618e7661524a6c73b197124ee21387a689b325d426c888c926f03440678c3c924b145caeb40f78ff603dc1a0819e832705640114005832600120afc19302bd1e960c987a48c7b064c31e47a983261ea207bc0f7033e2494597893b126e253419c8b00929b2534b2b8ada929b0b0c21682cf099e11340fb8ddb306e044c70d850f0826079c46782ed09d23fac710833f19f924de4928b350c0624dc0cf493b924a2c44495c32d033d24964a680f71256249449d819f1c9e258408e8b6692c3595c21691e1118a225c5c8493b8c2e067ca888733306e376c089844d1c9e143c6da893b30ce3dda49dc16302ca32844988c42924b24ac0cf80f712d6046c377893b124a59cc5d4492b833e03dc4b2896d12c2595c22595cf125525b62268ddb306e044c7968e4f27de30f464d842d12624f644d48bf692cb067c07b89652c3e25844b5c617089e60dc9de929092cb3cb463849619e5a2e8a4acc16302ca3282069c0ef01a525364a680f692a31e6c319494d833e3cb4666967319a624ee2e188d2926f583406886c72775249607c8f4289a712d434d925e81ef03dc26949178f1a1a1c27d40f781ee245c492819e926353640da49258bf2174c28b85f9143232c248bc0f7033e0d0466d49158a12331207bc0f709a733ac0cf8b4104de4fbc65340f7924a245c0cf80f72b22134c9e58b0081ef249448b80f7122a067a495ce572c1a30f248ac44f03ee14344958931085a2452498d59127de307a495c42b12560b0cb6b82d105de34a4176492b8bf25644bbf959f1855249648b819f124a2c4448b85f91c2a067a492c5170bf216ccacf8e1318bd248e312888d0fda384cad58c54922f2d0c2fd85b32b3e331a481c50d12f51fee2848cc681ef067c07b87fb168233645d7826f194e10f4715973b10691fee48b87fb0bf203dc0cf97871205247e2fc97d0922f067c07b87fb120617e459785170c4a222c8bd92811961240e1a08b9a8ff72ec407b8cdb1686106c77c8cc681ef067c07b87fb19d62ebcb2b8ceb189209bcb8d8ca68ff71fec63e40f7833e03dc48189171686595c58094bf27821254aca870d0d7a2cd42cf93c30255245e2fd950f0b66358248ad1e11bf523f68f0888c81ef067c48180f7168623f458840f7833e240c07b89030de231fa481cadb176217e42d9959f17211fee3788bae81ef03dc8bd888b0ff503de07b928118bd23f696e888b09a523be39d8b9091d316c438994652921236eaac826700ea41b2434c451116a08640d087cc90571414a524801a3ba524a3fec10324fe1ff4a00416782ce4d823f1c5cb20991df673385112ef222f20cfc19f14ba1df456287e3273a2ac420d8417154d1f8e56387e3156214fc55347e3958e1df4562882b085a1f8c54791e1118a20023f1c19f14ba185c71788c52302465c38987e290572b1c54191a1116645c4400c897154d1f8e3998abe8c8b054c32247d187a6007a3d3d493243661023bec5fb0a162864553464580ea06d22e9c50b2fa115e6285983c81fb016c07e802f8fda46040174543906a222c45984570efa1d844ca419f833e1bc4547402f832610a430395370406399c0a3802f0fa10e7e225917b22e20e7c414453f883a105e44b87f33071067e20b8a9d0a7e2ac40cf83b1154d105e29f8ab1082e0cdc54144178a7e2ac420b833d14e114fe29f8ac729561e5cb048ac48a7f595c541950f0a7905a6b7881692dd514f630387eb116624146c345098e920eaa237c6451b31105e21882c3047646cc5538e4b018a1af4ac18ac70db62ae41cd93d915610e6e302844b130e0e6cbca419f887a0cf419b8a7115060b0c0cf8a9d047646cc06284311c961af44c3847d15721b6c563419f882e471a0b4c1930e2a016c9f791b929a622f40a381690f76067c6a292c10fc511b6307884f091e4ca2234ce6f25c9064e237846d032656a4462950d0a1211a40c9846f08da56a4462853d1b3e225c4a6453d832617ec237846d2b5222344629809112e27a2284c509032611bc23695a9118a) (ReplayFast.packedGroup 6 0x38222cec89715f115ee1968339181911a62828aac869b04bc75d42e58e4a157211fc4212621037e6c2905b29ae08fc82d8d850c3a0d34aa68d9f089a0b0c216879925ce037c3b78f05241e4aa444396f508d206a48f585e505c911a622682c3085a483c46789a92de90d366c2905b047e55346cf842d2ac63fd4226842d25ca23ec8f491eb21e239bc6f28fb6847f361482d844d085a18741a696d707ae08fc2ce82c30a1636cc16882ed13ae4fca1a6cd8520b6187483d834d0b3a47421a6d07b1b0a416c22682c3085a187428587990ede47446d984130af60064005834d255203ac234507b9b0a416c11f91d0a0f347ac55c92731cdd3ede22682c3085a483c467933b2d4d3e760008f9d2ffd08fe0fb8d8520b611342168fb7047d41beacf8a4092db46044b64f1faab23c7a835cd2b226d419e02084909d9340dc13f8ffa9d373a6c7645063889216cc5164ec99d9202b24b6d4df12d937162fb8dc49e3f589478f5007a00e1bb2672c081138a339282dc50b1dd1415614b82892121412e90f903f8d2612e2819c6f722513b967728598a04f3d1c3565025a11e0bb280ec675071d3c861ee8f20a02f16e42c95007858e50ba172c2c323be0d3c17285eb082540161ee82b485cb17042cb40dfa5ca23ec34c954d058610b43cc91e925ce47ac8de8f05241e0bbc39782e507ba098406f93970b761f244fd81f08b3b4b9c90782c3089a5bd4073842d05de1e648f591e9237a59648ef824f0e5e0a6c29088fb25524b4c2bd807300de02cc2f2859c9feb5b9c96b8e428af71134161842d07ca0d3c8f58e0f2dea480211fcd8512fa04445108619089a0864161842d0c3a1e643b780b303063fa436b85210b1208fc2bd963f2c3212da538c00b047a29c20c1c2c3085a060a7f4c7810da2517a7dbc2c303ee288417280e71f0e0f927d8c06f24813eb600081611f3b1af46f24f8d8e322eb27c3c2d105d93e0e579949115d93dbeacf8be49a5b14846964f638b665e227abc1c31f993d2e33697309e8f126434785989e8b17549934f43853234bc25e4f41897a12dc338929e9e7b3af413e8ffa9e53113c6cf83e508b93c8e32191f09e430f64ba44f1fabf626f25eac3c1079a2f52774c6ef20753a4e2dc8e929dcb149c3a34edb8d364d5276ac2c501853b26020803d0aad3a6e034806d29a93a4e32d84990d5212ea746c23b14393a1e25b84bd008e1aac2484e839e8a04a4763405d9e7a3fec7f5902b00ba406a73fc6a90cb5396698e93c51cb139f62cc852723bd060e907818305dd39d600c800b21e626f2736d74b05e517a620985e92d02165a72cd313035d0a367f5828d1dce09dc84c428d851a60b26ebc5eb1bad395e02097ea9c9b3fac726828f04ea429a726d0c904f24262721c2c3085a539c9074e41a06e402c1418ffa836f06dc74f8ebb039a3afa71ac97d1b0938ae31f8fe89c4b17ac2f44281a0163af41408ffa9c431134161842d241e37844c786dc9c3f449c703c6f7223d38160fc92509bfb51741784dfb847650948d94cf599ea341a4fbc44d085a4b9447d89f723d647a495596f693ef113416196a325ca004c4fb4df39f1e3bcc0de8fcc9bc30bcc33c82ec9bbb576c36945e98bd208fc2094dd78a4e08fca9880808f7b1ef444a4dd1b04e0e1491a4dcd8a16384a6e5c11d15a937162888e1289d713ac90e8d668037006c8b248d18c2223426e1c4b5008212f26dbc5d71cd9369e0bc96c29b434c749434d858c3a35a63d08d658a1641026b0c69b0d1e12f26acc1732d81354e290859300ee2142501c61d14053536309880c9a97119cb9544fd8986141427e4d298bf6174a43fc15b2d85119e3f6888d30810e762fd80d109860e74233887e93971fb441b97708813272c2044d27ad66350cb614d218bf65e1a68fcb992e562dfa1abc2c306ad34761f1894f2031346624584ba9a1b1f242ac4cff83f25a5a67ec3e3129e573203dc07b148e058c54d4cf9897a12dc338849099cb0b1c1794ca18a0a2af25f0d77714852ebe1e9976a958f040c5464ac5929e0f8c8054ab98d6a2ac605f84cc929f2ae44a78ab0957f16b46334ab9929e0f4c1e38b1695632c841e68c82954f4c0c64b871319212a761e08be0951f16cc51b4a838b662912538c34f0c964cfa50fca1f076228fa532c5d727cd29762d68aae946b16b452d46d98b5a16cc52346d38db21b4c0404a338bf217d45614a31ae8e5c4425d4a2f8e261502515c1e72c4528a621f84492ff525fe228897e86330064294945e81270f6c11d8093063127ee0d489fa944f1b5c3974a218c3211448c2821903561f3250dc5ad173128262e095b088830efc22049fb8346008a4fcc88f07961a9ca3149658e32225c39d83b7291924962e0802311da55c2491c5052a69246e03980228e9f1cec97088968c7718ec83d473d922a2624a6b873d0c3a24540cf80f70f1224944b2473d922a2624a6b8989089e067c30e891501ee1e2449285fb14361cf4aad8a210c491cf60cf891501ee1e2449188810c3a24942fd874f14361cf4709888d162231dc3f68824922b262407b8797122a246c0cf8749010e56444b5491b931203dc3cb89151312282407b891b085e558c3a489fb033d246e504898901ee1e5c217819f0e92021c48d93d913f128264c480f70f2e067c504832d18f9248e28b89229413))) (q (ReplayFast.packedGroup 6 0x1ff458a4005828e0012599c33715f9287e0c4835887370e6c50f8b3716562ccc1a08a44966751dc1958b0c943f2ccc93492350d8e180c21f834121220cdc52088bf14760cac19e958308fa20ec51e8a39018a482450f4b338736485c5998b4528ee0cac58a52178736485c5908b27065651dc5845217a3ba53121cdc39b242d49a65998341149948d67968a4287370e6c56a8adf0d8e10fc24a958308fa2b34195833d018a4bcc567920915950e6e91a839b24a22ca21cdd25116660e6c19580c501ae2c5458282c323660cf45795251aa1a475ca625235889648d45908b29162e3a64a865235a46a2ccc58f924788365dba91ad21b163235d4bb0521b8c061074a839090a42f2ce4595853f1645484639f88a8a40306540c78b8ca3e717e4a4b51f182c6059464c51ef8b5211143a189f30b9a355a511c4f7136a461c65c850b1446225a8f6c50b1c05478ea8787ea9abb110c39f8d5c93e737e40ca89f2a3b30b2401151c980865fda8e2c195031e2e2a8e0c1950e8646922bdc57b2c0546de17793810f153cc62e58f30a36b611c61c51b1832a063c52a47e38c3a1f8a8d7c29b29c946ae1e68a969feb101c1fc838a9b2b460420e877b003e1af41d797e4936b36544da4e1387d634da4f9c7432a3526d64f98511136a16a42fb8621111645c44308a25111935e6310888b22e222343f68d78936b13dc4da4d799a6e0faca7649b5833e245439e89b493e735e44f94a25898628943c64d798b5227fe2fb8623111645c42888861235527ce4f985f709ee35e4288846f0c4a384c61a888d18d21fb4228810f0e824da41618e2d0bc60c444ff8c929af327cc27b8d99111622348b887ed1af2381c6cb88971855381e087844f085a0b0c8e892e511f646a48f591e921e20a6c7254d79912e381a4f9c4f70bee35e42858625111645c44f98ff51bf22e2a8d5c4c30f1a4ee427d49c99bf227228d4c10f2d564da28c6c0910279461e3a483929feb112c9c34e079c5e317a4e4ce2f16dd0e7e39c980085ab14f420e9507073e0b546c34921883a10fcc0989210a8620dc8b891811392548a541ccd10af230c227bca8309ee381c06f8a452b222bf2703ca831c0e388c2fd84f72c0e2b5a541ce07230e13dc54185fb0a2e388c06f958f1fe92a0e27b8e07230e388c54185fb2f85461e28584f7231a17ec8c3518d889616cc937862682d346e4459917b02d1461e4b78b8ca2df112cbc250f9884e20027fac887184d38ee91b87ad086a47ac73749339c922be227bc50b126613dc71d493389ee17dc7fa85f712653fd606f8625111645c444b8a7a94072ae48b784cc89ef13dc30c87411c0d1b36054814289ef43e450184f71fea2b5227bca0321f2381c36684f7140643e42378acc89ef0b0c2178511089a17dc8c386210b3e5e34a5591d10a4218441d7918d241e0bbc3c5970105361c347078ad325d21cec27b8e46a31b184435e877f000215642aa80b3091622128c3c88b22e2225c5694d9d8c3a5dca366ce07140643e456f85050bee1894366888d30762b325a3d1d1085a0b0c7c38de1241e37f41f286dd05361abc7074a8fa72e04e2502c7510efe40f2501cd99140a2a3c2898a02940b381c6ce80df111a1fb4b028a8f0a262d1c9ec833914092d1e6cb833f168d2a3eb028d9d0bee2a3cbe54e3b81be03bc71d516f85960c4a83dc109021a008a6cecd7920f636748c3888d112a1fb441d97b1066e39245af507b9af2381c8c682c30c3a1e8467e843122de1fb483d8723110258fc81491a916770f9c59d9018a3530d441618271047646cc7fb80c5104a19628b7c88d1b3141ee30e8cfd20f645ba6cec5f71b3a22343f685b30f8a5fbc1e985f73036188c44688950fda20ec26b97eea34f2f5c1e49306a347225c5a65185ab3e2e3a6bcd1851c0e46342fb916f1af216ccacf846f16bd35e63b7844d0bee10b416185b32b3e35e48d18b7ca2df17dc8b78b94a3475b5c8c7d4d92cb21af436b800123464ac43d6810d062d4636b0291878bee36728c2c7751c0e18743cc94d7290610ac3ba86e320be4fbc7b54aeb827e050401d80f0875346e439d8b1b085645ac22e8aeb075e0ea28b7c511110d458e2828e08a26714142bb51298892509a893d21d1bdd18f6429863c9207240c52c511f8dde1e648324e079c0e3734586850b303e222c8b8889718b537362fd8dcca20316cc2d68afe9e7b12cc79e50f98bee581a502cb5d140a2b3235cc6b9099943de36386cb160942fe36386cb16d52b96576816b15c93ba60b9817b0045381e2888ee88d731ae420944698a1a11a2538c00714e120ae224882a8e9f11143a749d38886274a4cfc60f133d1d3633c874c8af70d042bd4bd58df2381a4dfc421137d28ae1ea8bd486ff0dfc51550b988625462470c66111c116362b0858c8e7b037c39e490780ce241a855c2a1245d3eb60908fac9f0f4744161844d2ffe10b47c34d73887a35ca722c5a11c8942a646791ae92730f0449c47e1806a1f82850c43d21b925e60dd8978a13703840a147d18bf210742d987d091b317ec46c4fb787763eda84cc5b32ff1425621987c70f0d424636394968a3f147c3ed5083858a0b1c266507b8862342c4b6823b07cd3fd62fb88de9f6f106cb924de582ca32426d9c6bd0df9275e3d691b29353491ca004577889215dc3c948878b66) (q (ReplayFast.packedGroup 6 0x14543fe8c6a906730dc365923518d62bcc3029237173a1fbc66c8cb3002e20cc6fc52378c0a2bcc61b86cb19661cec6b888c510b2005a91ac321186d145628a92348ae7146c2b95235a89e45da90cc0f50a6514568f3851524130cdc8bb83bd1859479e3d095e4a36f1cec425834706030c041d251778836471a87bd3dd01251456161841b2dfa23148e387ed0a2a1c4283cc4212cf13fe621094790e325c22720d47929de0d7a71dd59d24c92c568cc966d162938869b48451021e06840d291a90f5a51b228ad5dd0a2937ee04680229bc3141ca7f4dcba6d2114408781a1034a38ea6a1c435236d21c639f966d0b4621c4a8f40938586024a68ec10328011d9e353876693af05bc0ba80228127024c4eb4bd787362da25a3c39b0ffa304a59fc33d06562f4259ccc2d166f0c846304b3388020ffc1ed95d4962b33544408c9480ab1ea43e1805495e7035c61b49d3877a274a00ec51b0b460072112c223044a20a2574c0fb01f22b3a573c7392a5a4864a4948658f1a2194a004ac58e7255b4a964a2f8c1a1e5c31949638a3628ba4aac73b164925263a4912c81a717f406948a18986141c450493384760f5c8b58d5b30965f6247bd485068e551a450c10329350fc639d83b710960d1ca5e430387e20c0a439c73916211efe30485588f5f2bcc1dc8b288e0f08ec8d98dfb1a8639ea069c51b10e5015e02b8b3701a6292c1378b1d164e11143df89cc85fb034c52583391605034e3d78057166e034c261850707362c0c7038b130892526c07a897d1682163459340d380ae034c3d78b3715ba0e6c58182fd089a0b0c8bb87070bba0034403826115fa343a383c0b3164e1cec043870711410bf61cd8b030c0a10bc5899553118a232c3f687ff2dd60c9c17e8af1164e212c58e89a707ae20f2425c421290920f650c89631d191f1e32280b28f5f015c598841b28a2471a02bc0d300ae0a7c1d0c7972bc90a7e3cb94aa80af015c14f83a115f60c8458543a1853e0cdc1958af4853f0a7c5958afb07371b2c302839a853f2ccc1d0829e8a2b1814bca43a1866e24cc41a883722e21fb46cb8514853f0cdc1a08a3a80af015c14f8b0d06562caa14fc0570dde23da14acdcb1485017639d87ae80af015c595841b238e0ef4591405781a61f1c306805d1212245414a8afd00ae1ab4347839280af01744848295058610d43b786a91f3a015c30b83a080af017448482950d52183428380570da21ba481d4057886a392c02b829e852b212c3b783e70a0e252481b900b0c2e20f4228829517ae24c410c49498a0e609481b82952015212e21a8507109640dc3bf903d20761d44af68086874322d4228811101662c547f4870913890a7e13884350f16392c8e1829f055208ec9e2933b129e06bc9aa8f9f20123fe41d080869097392c11d894880bb1834a3b890900ba2bf4425929f11ed212e09080a9028244f43a481b3010e141c75e8ac51f4640ac11d96bb10950176484860d12aa18a42e182c315ce201c59c8b3f0efe0f9c02e84a90282050c086922d018a038440b8b471cca5f6421b8ae917ae261a02ec2c315ce201c59c8b3f0da20b3c25c809d01222d1c47b86e9061e1a6409f88170a0e01725a3c2c3086a1dbc0598b47246e04247f4815700452d1e8f590790be2055c2964b3f8a0e40dc37b9038967302a459c84b892ab0b0c3068b3f07ce25545738b430efe22625a1c4350f165bbcb814955896a497c26986970d3e255472086fb20a12cfe05484bd167356cc15a932307c52c561618e4b2386011414f8b14965b52bcb814b15a5ae0c4257ec4350dae19bc3c54ae7886a58fc8ea8de092ab2ba457383bd0ead25261f1894f11eb404442dc6f7201d1fc61a08ae88f8f034c30687c720821bec832868d20ad1f1e21a92230da21e1c3e38d1c8cab2cb40b58b188adb12fc34884b687532f5c1e5930683ff2c841df8ae881a707fc06987988737035c6cb87f110b6005a0ffc0d3166e2d1436396d501a60e6cb2e8add168a494459b40d38736034c0ff83a915fa15b419c8a448adb1b246c388b30ada0c84586456da2e251dca868ad687530e6c06981ff0dc615b436383a88adb531424a88b322e214547178af48a2b51dca868acc875303bc78c80d10751136e57c825515c10ea606b8a3a83ff034c0ff83a9148a136c1968b0c89b710b48f088c5112e2c8a1d4c0d303fe0ea426d8f2d298a22cc8b8964f1481136e7968a3c8753034c3639583018a2d1a0ffc0d303fe136c58686f115ae113cc1b81891c5e23144639181104e0ea459144dba8ee595c56b41ff81a607fc26d85148a67130c4a44515a98a22cc8b888611c5e2b3c6ed80f52801136e92880d283ff1b1c000842d089a0b0ca3b91d1075e595c21494c52b0622e4062881d241e3e1c1768ad1045e0b8438a91e681a72ce40ff86e3160a43dc26d80d31499136e26d83211629136e226947715be0ccc579916b16524ed458f41ff967207fc52684db15be376c07a85150986526c1f588f489b72ce45058a4c83ff2ce40ff8adf28ee376c58a80f508f3130c4aa41ff9672482459c8507089a0b0ca8788570fd610b49638b390c0a130ca8691792636231446480f50fb61ee49728e2109f647a48f580c50ada0c5c0ff89e109b62d0c1778b1f08f214cc1bd8655167d40766fe84072039485e3528496a413) (ReplayFast.packedGroup 6 0xedc8db46f18dde29c4378901294e31cec3c788c7104e0fc4450c8a119391e065c98a712a1915f601880db018a10d43b786bd05c60ba43c0877f00022f5c684844d2ac64b1c05989f7075e0d1408681370f5a055c70281531fd207b430d857d2d3a021c39d8c8b1ff233025ebc0e101b62f5c72187d320da03d409b95591e37367c3a493830dde142448c8f029c8738845c98e3d96ae2e1cb2d8b789c431e54a8686a71192227c19386fd0a0e31ca5ebc3dd014a27bc1578d9102812d0e3088b4294e323143f68c8b197610843028202833300c421a83b900ae5ffc5388031086a0ee402b8bd727920bcc1ee82b903322d1c630884b18ad2f5e1dc8057033200c421a8bd718e62de46308c57089614cc42580f5057204e417680a52e892f5eabd8b4796720c9c3cac7950a112ce61938b56877300c4c0683b894e30b0c22695631c860bb4059800b14e20d3c8f58e0e966f085c9ee8956942b10fc95a49cb814a5b7a4e0d3ff0e924e0c7e049b3883e0aeca564967afe203c43e495be90630424ad247ef93965caa3cac10317a1096622682588edb2f741a38be88de3315c1db8c608d9f4ecc935890c8c0726049d5450997a211e45fc439b876a491a131d48b0f19065e2d8876c81c70f9447293bd01e204ea02ac0f512f900c6904805501c630dc0cc805504c6038c02a9209186e2c0c227812118261bbc616883312fa041c41f8031184245ac5e18f1f00930954800403192fa03d4224842102c63dfc4b3804900963c6c7f890230cd65214b2d8533057e00c2071c19701c60154227916b1066388c378419780aa098c8dd40e380aa038c0cb81999b3e20ca0cbc05501c606ec90483b9192a479c0878e2326d233640c481a5034232cc3a1884f068e11143ca946d118e5be48fe40e380aa098c0cb819900aa1bbc419897d020e20fc0718e211e360b4c190884b18c10d961ea82fd8d4e089a0ccc0550332098e711883283330bf402a8197089e2ce4419873b088a18643c78219118e062441390971c41065e1f19209166232541e695cc80ab01549048c3706ca0664aa68196833301546109209186e2da40cc844d2c7230b20ccc055032f0e6c5b4405580aa14241b29209173a55341908b7880ab14241b2920900aa55340cb833317e1065e1ed80a5037655341dc861324121e8487b86cf1966425439d826322ea0ad407a8a1480ab14241b291bb07b201545a38613084a065c9fa870d166e5ba4ba14197868a0d2c4188c6129ba2f4202ac3650a1246ec1ec812104e2029421288330dde270459b90130e764c6c76296ed010e45d40cc81970fd61fbc07f805502b6180a284c365241214245ce842f06422de4ab1833316ad14261b28509136610bc226956317ae0ccc5ee4bd7883e0ccc12c8be8936706ec90483b9192a32cc388841f0c261e84425950d04b223141fa881b0f0e1c3471e48f78b8e4f0a284c5090de30cccba1450986ca46ec1ee8e210dde2cdc1db901286cb0d94b5b439b8de2304a1b2c39b06ca2f5c5c9850917262b7444b88c50fda37bc8fd8baa87370d945c3841f15ba0f340b18b93112e231440d88f686cb0d941cd89b3255e1f14662950d118a1fb46f791fb198126ce593962d2a1e2d043f588a523f61cec8ba80f5084a2cf430097f50402031409d8af10ecf0efc3b3413b815204ea1cdc2fd0f8a0e6a1b2d23724d249b49379461083e112c95787c5079a33140b18793118a1fb440d972b03fa330420f82d913660d92937d26d28c2268c1cdc39b197549b62268b1d276a2c9a934d2690642497a934c3211625497e63089a318ad491e1e68c8aa46f48245989655173946ee904832118d5440e1f691ba968f2d1c88152358b56284a5ebcbd71749486ea978fb6a3f71c94b5942cb859647ea881c32118e543de219966689e736bca9c84f2a173029c09d50918b8e120cacd486f86be21bc83c49c186422702710c32118ad353636a8d4c9b9719d44c786e09af7029ca614d4390361f3c15c8d42987f1ce4a468e2e95e70ffc203834b062d20ce3a49383010d1fbe0f5858503e91e161e3843f1af514563e481ec87731454667805707722e943c28d09065631ca3c2c337187d0ee628a8ccf00ae32ecb168ce1066e30fc20d832b18e6471c1d883b9193a43dc5fc460381aa07f228ac0570a2a180c66e84291cce22cc8b88785173a5cf463587ef19b237e465947858a2a180c9288cdc8c07145402b878510662bcc6848603176534261618e2095e7180c19b8c4c9067145441986038c06424468488b290670cac64047858a2a015c3c2883315e6372c90d833d17d1372e19e8c0695e72bcc049c3db01252bce57986c7087e1c4423e4af39992491cb168cab21ee33aa3c2c5150f0920ce3cf86e3241a417a049c09302de42e23c2c41b0c0a0cac64086c713d5145602b851510662bcc58a8dcb0f0a2e7287fc0db0f5a27ec04681f28f0b0b0c21a8bf10f421a9c659873b077e35c472388c70e1a1edc3c387850ed6184436b8cd52c7e14d487f934f22052c565f8832718d52bce5f88333186d20ce28a805710662bcc6e58b9d1966110c21a80a50f421cec6b888c5118e206c4139215162a336487b8c950e2210841a39079074e33540c486110b761e1c9e781ec95e7145402b8c6b08922bcc5ce86ef19661e8439d853322b203d410b874895e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f62fd959518f325bc6054bf392de2a225ebc64b2e312d1e2d98af6967f187437787a124ed15de2d385769673461c48a4b378b4e171c8a0434f8e120d3a599c0d1019e306a596c8af10120a62516c5e714592c561df94fc95ff0f5c1c54a7194e256545824a7194e2229e28b88a694e3393c57f4a2d8c1e120c2ae4a1d8b3e5ac250cca812ce62a1a4ffd3db112527d65358bbb08f62fca4e2c32717cd27064cf9158935f235c4cfc73913e925fe2fd851b0b42243c72249298bf60e7a487d2d50ae124161e095168f2b46f436d879530450b362f682cc914346043f684291a8a54dc3bd80c502b61af491d489d8c3214f44be817b02e6255a423cdf91641202e22490988f071124516474b8b4e380a391c5a713fd0e7e2d3839e88db042c08394f50f9211b44ab47178e92258404346d78b66169c588453d8c2614f22bec09b028514f639296ef0a42348c9144535966e05d459b81a7013207b2284c90523e5111e22a85a713110ee630986db21ed0e6e01d92f885af602438b888a858b111ca7442918c0e14f423e82d72fd90a3e307890e832702640f28192850b52cc38d816b23fd0a0e2419283098e13bcb5f899e81ff03fc02d802e84ef09dc768908d050a41da13cc00b000e06e213bc27704f20a447704277a16e09dc77e426584ca0a0c147827521650a0e844828320e5099686f907f04f24272131d0451d86072c7be426180de498c13d41d79ef23d940e28e9e833300246e7408f813a024401140318062023c29a8031301a023e01884350ede0e6c13281f7011e0b0c713810f08a20d5c9588e6f0622536407087ad0d32098403a89c512fe2cb42ea97dc811f09940fb839b033206ec018843503ae113cb2e845d011e1bbc1d7857d058a236c1dc87252dde0d4c1c7840706920bb4070889d12ae1d2439d8263217a0bfc7b043b991b61bbc36b9000858b00c421a81d704ca113c22e83af073606640dd965d011e07dc3b7836906f20b141dc96ef02e605ec1718957107e04e4676906c877315f437781bb2df6099c36b907507720a2c14490b51dbe00f425990b1107e2cca1dccbff06d60ee428446d78afa11143c988c70f6e1b5c63c8bd10d4e1cec2d8876a8daf095417f8508877303d44be8c0286d74704a358df883af1ff41cd87a1110200c411d81990376586c1b583b908921b5c6678cd50c0a05940eb46d7935e3eda0ebc15d19aa1cecb2785b1118a231c3f687e9104e1edcb3081d70ed60fb4ba743b998d631e497f892886d732cc97f836a84cb0e6c01884350ede09941dc82c32dae11348c743b98736099436b89a70772066236bc03104ca0e6c0cc81bb011e0ee62be87c516722de2047c43504760f5c50c8a1d01c20ee41a4808e87730f5caea840122d509960cc81bb2c3600c41cd82650f4206640dd88812be60b0c1dc91b2811f023c0bf43b9818a0ee436b4265833206ec132944907ce57321b5c929198109961cd81990376586c3d088810dae0664018839b04ca576406281bb2c360ee2132c199037600c41cd87a11066114c44087232c3608ec1388351059e1dbc35e800120323fdc132878306d6270c0598f85006a08cc40588470e963ebc98e84912052228482b894320c922863f2904d210615fa3a5c18d037a07046598cc108361d2a132c1bb1102586c11d84350f0e17cc132838f080e46cc06283b98f8a0ee2132c1bb02b636847d7818d02ba32ca047d6ef0e4a286471487ad0696023c4e282652a110ee6659936f07711ff659f8b148daf2e745d583a3887e24a21cdc03107360e8c16181f71c4e0d5c9b491eb2e290e8e0cc86d70746322a36bc1990dae11144d18ba50c0a29c43c946d799762e4c302950f2e410e6e45081990736327462b8c8b0892593c1e088c7104e0e8c29980f512fa329c17f95f087471f145c3439b806222840cc84350ede0e6c4e087fd03ee113cb2e861912fa3ca410c964b01ea041c0c481ab035a1eb411e809b05e20bb436b8fe90572375c35482b304a61084a718b47068e0e8a5a3c53319751ff63fe925f16f11ff63fe965113461facb968ba48ffb32ec3fe8b92938306640dd88a113820f949c18b4718c21c8463e4b4788921e4446288c711921fb441387b9168e331467091b728012d1e0b184210e4232ec3028533040a03d4054814a938337ac0d989c0966706ec91a426398fa2f4439c85ab0d4e098a538d66b1c5922860cc81bb19f9207e84185f08ffb554c46287ed2e591bc60f9837d03d90ee64c38cba83330ee437881988f2b0dec34446f1806214d636d80e505e246f49e484650285066601883b9086a015c0cc965d28ea535c230846308020f6440f8e42833300c41dc8057033255341ec91cb07fe100421b844f1666358c37786f122ce50542be873b0f1e14d43ca8b568a6b231c3db873b077e1a9c19394c121861dac29a8c788de31af45a38e2116f115f6630832717d1066601884350772015c0cc80e10afa1bc4161844d2ac60bbc12787818c7e47a49d646f18afa00c407080db018a10d437887812b021f4c836821901ea04dcaac85d50f164fa478d47818f0238f4222873b0f1e23143f687950d4e0efc723870d0f1618443fe8c5728f231e23fec4452cb622823c0ccbb17261ff463046f180620f744f791cf086e1e0439d878f118e232441387b90de22e945c38b792802) (q (ReplayFast.packedGroup 6 0x247623f85610c3a172c095850b20691a1e1a889b508565b32322c4070c89199e6a297f5150d11fe6c28351136a114423f8e2322d61d24703808712d60ccc4f4447f8c3a1cf423f84f7033e03dc48a80ef126e22045098f3088ff11fc49580f688ff1cf46c28351136a11fc71a81110226199c1a889b50db2142c313888d0fda460448e897d067e4f64343497d94321d746f78ac28ccf16e4b618b6d0ccd2476538897c8d0f1b64313888d23021fb47c18687123a56646b38bc492fb2934a488a46923b30042bc8bbe8d0f29d448e8a6e88ff36141a889b508fe14f6215845108c111fe0fb861906a226d46c2873d12fa0444089853d0db2142c23f90348a7b1dbc774853c8ccf05cc011447f86a226d430c845104321cf46c28351136a25f42cf91fb0a16044426781ad0b0616149ec8025090e021c50284b30e7a189c80d8ebd2056223402c86870fda125c606884d244211fc6fa865d0cce3fac687903d06f60a02502c4b9253a142c2778a05206d313e7728594981b17ec6068ae194720ce45704c0d981a05947b74c0d840210945dc896f15c11a5e18891eb23d21a5c1164bf3821e11440fb82c3086238c407292b11cdd2dde16184312bbd2dce16492888db31b64ac8910096db1484b724ae995d2515a597ce73033645ec44594a93012173430f8d5c917722ec75949b5803624a43ea490bac5a330a3f1d1ef17291e0e8f78b8a8efb18743d087e28037144c3ea877d0f06006c485492b922a1f8e44087e29217242c5d185f7136a14441ec91cb07fe38bc46288cb23022174a6286211762358cbdc490b9256242c5d8832116ce03945b6832716a9242e2fd890b2f7216cc39293b115b5119e24a8d9708ce2b0a586cac31c1a2aaa3c1c7831b8a1f52565c00504151e0e3fb877d0faa144c3c18aca920702646fd47838f06240a47bc5c111ed1e0e1ec87830b3e23de47b80a70f6a0504566c8f303e5240e4818da70bf6242c70a8a3495971f542898b0d165e17ec8318acd15be45944468d0b04760c9c5654b6d87ae1c1a597cb0d0bf613dc5b68b2f084a45945b8c88d0fda21fc1004b6d8af22b7a597c57922ca449c5d64b0d89ee47ecbc68782936b26d456d4af594462cd23d3cabd0f4e2ada567c0df156a125453e4abf8852561c86e8623243a001249dca7d12762aba529c5ad1501272e2d68b64939304fca5d81429323288c56d496d918a38ba453c6c9084e27aa405ca23165d1fde00d87d48efb1f543be801b8bf6006a3bec5130faa1df41958b9a8efb144c3ea8b710fee0cac5cf842910161df42cf8a1b02f21484b609847172d1df621488a70efa2e5a453c50b06420c9c4ad8b61169e1af407295d8901717ec4058ad48fef1f5419585130faa2dc43fb88d10bf6286c48547f789ee1fdc07286db2bb20cac1938b4e8fef0cac1908b608fab17ec3ca85132c0e2db23dac0a702851e5656787b507b210ac4e485f90a261e543ea88a702f225b48e583ff086e0e1c1c58717048a1c349ee85bb21fe07bc9e481890d7a1fdc105496d87b205e421591cb0e2e0ffc2dd89cb2329229e1ec842b23960ffc2148d6f0f4e231444b8c5c8fab144c56789c90f6a1e542fc87d50e7a08ae11598088fab144c56789c90f6a1e542fc81bb114e14bc2bc899114ee10a428b8625111622348bd87ed1816110c3ea80050419229e4b68c0f114e29da4b6c4270f4e11ec546479587b210ac3ca8b5b16de25b446288968f2b1e541ec84270f4e2dd438b817911ef17046a347958f2a294c21387a716ea52fc24a870d27622dca002c05b000a08023dac513159e27245868af50bf21ed44908abf17e610a4693984718c91ed609085f90c4622348c087b511ee10f46ca48f7a98a52446c3919718ca319c35e870d11ed1ed62fc8623111a46043ae87ed0eea1ed44c8841d2efa4284101805b005f02c40174b0d95ea2c342d38b718e7a15ea586c5f90c46222c8bd857b0e7a39cc06f8b0d18b12bd62fc892116e1272656785132c122dec6068af516ee17ecc04888b22e2272257ac8d116ea17d457a4c0d96f6169c2d68b7711a22dd2586cb0d13112fce2d38c68961b34844e98a88960f066c6ae47b598da17e43da875d18192b3e2898b072c122b3a583d6090bf616cc57ad59f16dd1e563ca8b5a95c717e42fa8c7a8f2b037c38b46d783663eba289cd291b9a1b5c289879518a2367c62a889d8e72169c28585fb1c311e56b328794910f142c70c479598b217ec44b8795119631a442e98088f2b170429a45139b9a34a436b851318a2367c38b4513acca2a2c3ca8c650a2617dc44380df1312169c6bc488795161e5463285132b1e30323cad6650f2a31b42148a8b0bf65644606873d30121e9c4468c672302527c8cb47958bf61874b348c670b5a567c62c46d78bf6373469486d70f2a142c5838887189d1e565868bf30856113c30e9645089e45ac30e8795113a2b8c1998af4913b113c30e8795113a17ec63e8c78913b1c5c3b781f7113931f62d985fb0c4622343f68def2b3e31725f9c61d17e61e8c377927697e72c2c2d985fb0c3a0ee4b348c0d18ce449c31146d79b9a1b5a586c4f714462c343918b10947b14443a546d78dae28f428b85fb2b1e18946708af48daf331436b8c7d17e61b5c7198ce19c021cf263ecc7d17e533166628bf38bf62fca662c5b301be) (ReplayFast.packedGroup 6 0x191621e88d88b9b110c0cd8b070b9a4372149c33b065e543cbba8543150d06a628680f92f0905d62d68cae82df05bc311888b111a45ec8c0801f0702562cb5483eb195e524c65a401f887a007c19d977482df4b7c71b8a32825307fc0e8812903e607d40b78175052619140d48931267e18fc34993ed261d0a4e0e88129232a07fc14947e394d2017453547d1a43e4cfc34984bc8f3b5b5c3ce429385261d542fd850b0c4a222c8b88d710e7616b45f247558b5a2d4a367cdd311460e3234ed21f0d3a4cfa322c1b90c8a01d44ff459b80de5af2094c1d1025210cc2cd844d08be170459c459b8b821eba149c293307e222c8b8859b2b2a225c5dc46978eb2402a094c61d025210ac22696288253167c0ff8128852729bcaca8bbe825318743d18ecb20325d5c14985fb13ea5df4094833714c51916987829900ea06e499f800b27c90e0649d8ab483ff07443e881ff06df4da40d281a1021e114404c80a50d2d07fe0e887d126d206940d084512b2e07fc1ed81e383c64da4087845102721a5c3678309008e12ea0ffc1d10fa24da40d281a10e82175408781ff08a218741b7838128da213c21987a121ee372c3c3438183a21f449b481a50342043c228838103ea05d434b438186de10cc3e881d126d2114408781dd2d56191409c436f83a21f44087975103a207fc30e879d20321144acb8749010e0dbc3ad904c86df07443e881ff0c3a1e7408784512b2e1d24043936903ba1d541b78e7b23510dbe1c0836f286604e23aad0190eaa41a2194c37b06511f460ff845103a2565c3d7d18713111e0e5dd8e4917711df62d68a6e8b37225c53443b9866e0ccc53541ff88a2472c0e8c1ff0e8a07420ffc77d0f0618743d1859b06a226d423583b9058603948d983e70bf640640ff89210f5d1df63c1877c83a313dc3c183b903a2264459a880b164a0ef46cc889510765eca3bec59b06a226d423582c3002a13dc3be47838b3611ac1a889b51b3a5b5c226843105861dbc8c7446b88d6166a1dcc59b077211ae3a2873c877311ac30e8351136a166c51183b90f32535c21882c301ca46cc1f3901907a616cc2fd981b0c4623f465a446b8c3a0d444da81d10b36288c1dc879929ae11ac39e87830fc610fc3e8446b86a226d40e8859b29ae0b0c07291b316750ee616183b9237a1b6c23596d68b37166c51184f710631d143a483ab1649187e2928d588b37166c6b245b98ada12fc356866f0cda4f0a2cdc59b06a226d42dc80c303a2187c0d993990f95030e16481090992037406147cb811e05040a1810d109d19663a289e88c3f1874502859b8b72196488081d12f1a167c30e86e506a226d43d08799085611349ec8a112a1e1fac2cd921f1a1e28746e184bd096a20c403587cb22fa0c1409f903b018a187cbfa459b86a226d430e87a127b20744bc6859f0256543c3f58f63089a10ac3cc910114324ecc8138313263a3684203824d071e1dfc2fd859a8d3b1a742cc46598c3a1e843cc8a1106a226d49ec81d10cb24ecc687831501ea24dc2fd86231116142c8b890351e7a468a32cc351136a4f642268351136a07442dc8a111b56287450c8659307e222c8b8950d23452876186830726fa050250cd29528a63992508c63f0c82353232ccbe515da1f145a94627a2ba1ba22dcc6270a5e0d4450888810b72167c2d380f70a425acc24196c3205237441be8ff720320a1c32c45b9942241343138a110b722204509c74501ed284659c86270c3a28168fd879892fb46c452449378bf65f12313c61d0c4e35a2498c9ff0531189e1a889b503a24f6436c850b0c4e22343f68c0d067e24ae2fd96072f95249e24184b4923b493c9b3490da0aa3bfa447c03f1d211d162b091868d2f4764b5146879f9a15bc8824645880e50ca301c06b0159172e14590368a7b10942fd820088ff1aa43558080861348b434b831485cb1bdc82b41d19b0a07441a8853d1369074630e87a103a20d449ec89b48427144428b8a4483a318743cc861d0f420d444da82e50a1611fc2b084510e92084c04387252dde18440e882191f464e642ef856f0ad21f34815903502f65f7a0e8c351136a0b940898111021e0744511861d0dca11fc2b0845103ee24c418496cf15c2180c1828e648427187410942e58c3a1e84215879903a21b9423f856106a226d422881f720da19149558745123a5bbc4c0941d124d084e2e58a1083a318743d08351136a18740e8821308a21a1c30793990f9a05ec24782190bbe0b943cc468788fe1584095861d0b960d444da8213022607443a48fa5010e15bc81693a3208d084e83681d186a226d4109842b08fe15841a889b508a218740e8916b17e61e6447286450d0e1c94b77954f071e33b40a0468786a226d4228847f0ac21914472916b23525b5c367861d0b9604ac9438687060e411a343d04308a245ac215890d23d2093437b838f264a4112184c42b11ca45f2109c113042610ac23f856108a2187422e9261036a0c243cc860f0ede1c9451691ac861311fc2b088e506a226d40898111085611440fb861d0b9604ac6dc917d0612411a0e8c351136a4f64215847f0ac20d444da84510c3a247434383af2cee41b42ef87990e92062447293bd2d9e1c94b7788f90ca603a4aa793f7143a0c5c09184070bf60e3c311815b24c2223c03a87e9062a07449d98e651471))) (q (ReplayFast.packedGroup 6 0xe7e04c815c8663169c443415da30e067a06ac09902ba352c06a801f1b3e2a5cac88c1881ab007c19880d52b22307a06ac01f0b42565406a8c16866319140cf415d813217d4198816b078e0572198c41b003e0cc419a8417182d0cc620d801f082e2a5218ec3cb2981026623b85130d9e02646cf831d197e310c2d28c76863b1b3c2fd831d147a199a18ec6cf08ee02642fd839f06610266289831d0132106463340998a2602641d887828133565c21b83ff034e085c2fd815d11b2056c2cf9565013207b218ec513063a119c633431d8ed6310c18e8c768ed71dac3c1cc29063a31723b5cdf90fe626da367c4771a96144a04cc09912ad17be2d385ee8ccf30ec00f8c9908ee31bc4d98cb68c8b035454a45ef876e4842284ccc70b4a312a198c3311b3e142462e8c770b9b169cacf45098b5a14222a1d855110d14264b08886883310644b644679866334c4d98cae888f0d1c1db886e883330cc8948cae86630dbc9b4810f034a06844278138865f458c5c542cd84f25fc491e80f0844b030c3e5420d912e231c3db86a70e761daa0ffd1d7292105d65a6880116a5051e3cc947481ab1cec6fc946b12fd0326698889680b717bc166401f8bf60d4400f801b073e1e5200fc0d500b6106c00f81ff082e17ec197405b803e07440ba81ff2a9a2d8402d8579173d016e06481d0805f1114299401f805e0cdc017835103a205d406a841b087a007caa6852f037617ec233864500b645842cf8419087a08942a140d583a205d4064d54d0661016e6af889510761e0c1e897b2805f00bc0e881752a9a1b3c2fd805b088e188c3ce859f092a234cc048ccc80b70744aa68175005e1b3c8b2888d0fda222c8bd852f06a207440dd84251b2e080c10080d50192016c22195cb1959016e106820b00b6051c0b687dd0f4a27740cd89fc805f007c1a881d102ea55340dd88d1005e0cdc284441983a205e43f687f5106e22fcbd98995075e1062284c41b087a17ec322916108ce10f429785cd106a142441b45cd867a1e0a284c7ed0449119e19e8bc4805f07440ba954d11a205e4017857908cd08968bd820d044a0012233c46f2d863342017cc39085246d4233401f83a205d400f954d024205e430e83db014a142433387a7066e10f42fd864522c206240f8859f0c46225441d802f0b991e9e2fd86cf088e188c2cf81f103121e743ae88b322f6082c221980919611e76c048cda888f223422391810eba336c3bec19b19691b3e6128b2f1869199eaa696688a13074400f80a507b605d40bc85bb11a207c40c48509087a458419b8645a2f620d420d85430b9b3924617450983a255340ba88d1088e05e428496c308de2a0a284cd9908cf5b0c6184447911622348bd918122c2082c2218cb52342309200fc01f02ea47d40e84381987229f4b068c3086636044440432f92422e520bac1ff02ea58242fd89cb065d05d619b81ff2c1207440ba960903fe17ec0e8959f2a9a2e2a149c5c122e500be21e84290c465df486e888d00b61fb417a802f040506a605581f282530014b78401f83a2007c09488d116722202094c12903fe06a4b048a34835304a40ff892a825304a40d485ad08ce0cfc5df41a9825207fc4e583310ea904a6aca85fb2b3e0cfc5dc401f83a20e040bc801f052604a407b81a9159e5b0c55641298b4e04a21c0c293003e06a41c04293ab22007c14981a90bf625d2149c447003e07fc0e885fb16c22dac1ec8293111a3a22233d1e32b31111e71f8129003e07fc0e88175aa9a286a094c129003e07fc0ba8447035217ec297835103a206ec55a88eb157e110c551444783a217ec5308a5114ae12541ec8a5925324604a9388a082eb04a42fd801f03a20e0421583d90c46223458685fb0fda199c0629181085254dc6c3815b0d7a1b3c0ba846709de1e9a0bad491150104a6094801f03fe06a40ba432fab3e2d7a149c7ed230235148cb816f0e1a22820bac5fb052605d4aca852f06a207440dd899b157e110cbcf4293ab2a2d820d4d54d03a104a600f812902ea11340e883d9085618743ce845e82eb565461c412982ea17ec311888d2302007c09481a9052607441ec842b0bf6188c4468d6f080e17ec221958701ea11349be42938bf6188c44691812b2a524461441a9ab2a5244619417583fe0744aa69756803f074400f81a902ea111c1978da7087a0a4c53a8a63092a29b2197ca53065e1df220cc70d2895007e0d485fb02ea007c311888d0fda46041e88a750a12298a0d4cd2102eb1154451416f81a2033c5b1412983a204a41ec85cd02de234420c864514ba24c40e8812907b217340b788d1083219140ba84430bf606a2322c1d102520f6420c85fb2b3e5e7a20cc93103a217340b788d102520ebc21e86450b3e24ec5298419126e115a49dcd21126105be0b7859f0b9a074409483d9075e24c449d817903da06244c88993159e369c55649938bf656444bac9751849264620d8d72927724c40b781d102520f641d785fb127605d422181a9070124ee2cf841b2f6624de6b9883703121fb472e81ec803f188c44a883b003e2694bed416f8b9a074409483d90c3a264c49881d102520f641d785fb0c46223444a918110765ecc0b794a29263074409483d9114707fcbab45cd83a204a41ec81ff1312169c0e883d913120ebc45186450b9a5e7a451c3d92ead) (q (ReplayFast.packedGroup 6 0x88c0278ff7046207744698586809f09249848eaf009d16960798175013210bc27e83330b0f11bc5a842238446234c5c4456dab2229522add0d720b90dbe05282b7055e1a4c9218013000e01d41b74509aaf25b243c54505814a10bc32982510012001c02295f489fb029c2e384958ca6120c23dc56d0d5a12fa0bac175013211ecb048b6488f705d46a5801f3082222c8b88897182d0e0e1c18b8288db11ec6524175813205d423696092b22296a23bceaf101207d2234cacd03e910660538acd1a8d05d6b048469083205d4079809908da029c20f859f08ee35ec0f683af07ba056c5c78755068e225c118942088ef06240f18b8e88db16b40ba446982ea169c2d68749075632fa20cc1750132007c2d69609170510261998b52878f05044798142850b01c43e84175ac1203cc20c861d0f3251d404c801f078e109420481750eba08c494288b3050a45c444b8b8e8833582400f809901e617ec20c9185085e1c644b2816b12ba222c4469171103638bcaa88b6f2ac62d3220cd59f16f910265d6896517290f1e5c48b8321f22df21c1cb5316ea596c5c743818cea1caa0eecb8904622d62079c50b03ba17ec07980f522dd077669480990bf6007c5b0850b08de18945cb888d0fda347cbfa81dd0a790dbe0f981eb0b8e06121adc0a7212103ce04c80f31a5258245b0959114ad088e5ae8b81092a2e220eec0c502b6088a079d6091a5203cc04c8b6106b607742fd9165111a1fb429e815b0b4e5b0c5cd435b9a5202642fd8623111645c444b8b8a819307ec06442bd814e120cb6184b709361f22111c5c72e5d07765b0846f172d03ce07985fb03ba007c6489165111a1fb411141dd8b5a0772111c9e1018a42e20eec0f30bf6007c04c960703b903ce07982230bf60af419b8d4b0832459215ec2bd003e0cdc2d68c1c857b106c2fd843d11b2437431183af031222343f69385040103ce079809906b617ec15e916486b7007c2d68b8281e7026407980990bf60af431143559a962e620eec5fb16fe564c0ee42bd911a1fb4b958291866e2d92111c59f0132088c2fd8623111622348b887ed052254340ee4291a2e2007ca868b7e847f225c8fc8e5e8447167c2fd8623111a1fb411140f3803e03ca111c9d92f290776b958b9881e70cdc5ae404f8916156ca33804e8193183c2f884c9051d0266064874501e602646cf80ef033e24544d5409981321d1406489890c32069c99080f303ba088c28685fb0e6a1894bc8888d0fda563c1c0422381e602643a280c91312077400f823f0c32069c990873504463284234843f2a4623148b8850514fe2a641ad83550521088e04c87450192262430c81a726421cd42dd85210b2a124c10b80f52b2e10dc3c888c90f7214020eec0990e8a03244c480f303b9057e6bb88c481e703cc064844f0e8a367c48a922701ed03ce04c80c90e8a007c4c4821701e6088c2dd85210c32069c2ca807302325acc26480b7247245b2079c5bb0a4218640d3859508a203cc039811102bd088e2dd85210c32069c2ca93210d3607dc3b7925d098e196cb5941dd8c32069c99081f70b7614842ca86110ede161c34d87470ca2133405f8216834b25a453e415f8f925b0206bcfd52236159c88440c982be032406b81dd01320cd465c84951855057e23b85131282035a064c0d7019224fc28940c982be035c0ee8099066a007c9b481890192078c60f40c983c6032464d415f81ae11dc2f7851281af026419a80d7113a057c0d28c2b0642317a0d2ccc7034a32c20afc1dd01320cd444e80d7003e32e464487851855035e0ee8099066a007c2c685fb088a0e0c1b78513068e0f1c20483b70e76225c42581e3118a231c46481890fda209c3dc906d074a03d403080d71056304206bc2230842035c15e820502be215496184fc881330f42d28c70878f30d42d28c6886df4da40c481e3195206946494335842e042c08387c9034e16ec4dd41e3876e0d1c3a741a5a6d206840d2836f085e4b1c8e681e283bb026400f85cd078e077428983350e2d0f1e00f809903ba144c1e3840908da14242e6c619034e16ec2908595262a3b6cb59446d8132007c0ee83c7125210262898c63076e1cec44b88c70f6e029c24185c7097e11b4351980b18fd0f1e20483c689e7267c0434409803e02640ee85130c3a1bbc2798645089210246cf842f239a1e4c46289c52252596c5e044098f4210242e64645803e02640ee86ef0ac21d2439c8b368beb169c8f645cd8e921e844e044f3803e02640ee86ef0c3a115432644098ede183c0fb8408878f007c04c81dd0c3a0f1c27985cd1b3e10bc60891cd06662f3a2e6c76f0c1e07dc63487a1081113ce04c801f03ba15842fd84f330aa0cc2279c5fb0b99119e39c9158878f1dbc30781f70c3a11543d083c708ce102630c9597034e16ec2908595262a49741fa869b08110f1e2b0871683bb183c3a09369021e0dbc06183c70bc206940d087d303ba213c247804f28da13ca236d597042e0ffc23644679a5231a21e3c74126d2030c2ef81a503420a3a1cfcc6f0a0a31ec5718dac866b38bc46e88c481ab337c5fa87390b4e0f2c4544099873e367c06a8099078e17ec00f8335183a3a2420cc895107626dc6144099873e367c04c80d515020cdc557439f81aa0e7c2fd95911d12310c44591711bf230a21e3d5911865) (ReplayFast.packedGroup 6 0x5acc0548e930a124e221f8c21320b602642a18283066204ac217844d0b3e194c061876f2d865acc24a871d011e07e40a6814f220e409c24c89268507084c00a8830825717ec00a905b0256388cb03978c842715e42a1905b089a0cc42d3873d0db216cc39e83f10a42084c30985fb0ede167c82d828303ee18642f8850b098e1324312888d0fda601c0ad8d2d0ab2123c32d89bd0f9a06b4342869b29a90a0e2fd859d0e7a084c285958f05051676b038a3687e3067cac8977e84270dbc1f88213033e563c58045438b0e00542a1458788d6150e4a785428af30cc42d384f6866317ec311888d0fda56ac2f78331002a416cacf8ad31c4620c21c1c0e5241d0cc61c183310bf6188c44687ed230256ac90285fb0c46222c8b88a4d165256546fc873d16090cc682d861d009e13dc2fd8d5f111622348b887ed13c203146fc85870aee483c55585790661161e27b894109ee357c44591711bf2225441d9771196915e697394d68aef416c21688fd1abd0e0e1c1846b0bf6188c445888d22e21fb4ad589e1018a41bcaca89770b3a416c39e920f1bf21b6c591446b809e037e06f8749072613da1c1c46b0bf6188c445888d112a45c43f6883b2b5615dcaca89770af20e0c4db8af88af31cf46fc980f164515de52189b71481150e30e973888d7013c27b85431abe222c44691710fda37e4c07834108d5150e27b85fb0c46222c8b88df92a4a2a8a289d6c3279e5aca288c11d15bd1426357915c89ef013c00a873c88df298407d8b7a847f03e411f446b939a32b21f8c4f701be013a1c1c04f2b2a2bea1afc01f0af2307a1aac493202d0cc64e68cbc865f1c64661432987ca118a12bc46b147d08fe0818a92841b0cb419c833f176906c603481b083c7113ca20419d8caa058c6f241498db64f82071c0e50db610d48e1409981c6005427b836f0132161c2fb844b0a2225546aa40998132038e00a836f01c62b5c27b872315b5038e0ce80e3002a0dbc0a481e3033b00541b7819d165616e46cc888b22e2211a0cec0150bf6067446f8586833b00540e884f70c3a0832071c01509ee187407187992a8a08fa071d369021e07dc226801509ee18740ce8689003e038a11fd369021e11343cc868929ae038a0f1c0150bf60dbc28484f7047e095c2c3882b01ea41b40c481e31649095e2fd8576847f13dc1b78b1110e60cc2106c7a107c6253c39c96f2833b0b0c3e3415f821641b40348140829311bc2898ad081ab07bc0f9808d0f91006e8c087ed0852361c10286bd018a4f2200ad609009e006c00a954d1a12142c8e883af01e6382c2169483037618743cc832901aa2df45a58b830b5a083206ac5fb02be0d1c06a889716a62e8446288c711921cec0f184451c12130c3ed88270f7205242d383a509f6095c0ce415f971e2d345c687190b5a27e44914015809e006c6848d29002a2e7c0af8b7f08622e2c44b91e111890056027801b1a12057c6948b7f058617ec30e8015172e59a450d832e82bf34a4027801b1a12057c5cf893f1715057e694804f003634241aa804f003634a421a8421014e17ec30e86110f42488c3c386d10e1a200c68482c3002a2e5c288835117160edc0af8e47047e0f84351822f142d03ce07287b481ab54d43de9078803703543fb80d5167e1f54224804f01e617ec3c988cb10ba142c31085a700362e14193861b16950356b0480d508422cfc05385fb06be11241c18793118e209c193854307e22d3430dc3dd11ed150e22483f117210e0e224804f085a367c8e68793118e209c19383f117cd0d7e1a8804f085a0d7c2858b6f02be24fca4288971c120f745bd82b9119216b41c18b491686227c3538db286bf1bbc6cf91cd11b61d244b08bcf217a09f478140d58b4e17bc2d385610bf6035422484450a85035639c804f167e108405385fb29da231446387ed10d61edc1af81410286031407280e101b608140ad80c50ac21d242d38351009e10b4377860f03da07ac2e383af07ba03543b483830e1a0d7422782190baa1e2c1749092873f486410b40d58bf6169c720839f22660352307c7d304f5083602791d1075e08322f7c5fb131514562e3851482bf078c0af8e0886530b0c00a844d085a558ca6b954d0c222d0c35e877f000202cc4fb834f0212043418c87c92ece186a147c4932f7d0326064828e848b091419445cd84e22cb22dcc4f71015065e1e681968b4b17fc4b142138426015a2c3c4f715e915b6300957c8a13142c02b450581c22dda1abc1f706ad13f63ea8c5688df0d444da401b86a2006a1a7c157069d0dbe0dd8a2286331dbc7f442bd84e23d0a115c4311d1907760fc831882eb1dc432740f39a12144a027d609009d02662fd822a809f03cc04c804f16c636644459171112e2d7a079c0f30bf605d404c804f113a581c0ee4283ac1207762fd801f16ba29445b3842116e23a220b4d71702d103ce00f809901e607740ba404fac12013a0eec1dd044508c605385c709060af425b913d097d088e05385c704460a0c1ee84192f4d088e24185b8829703d40a541dd885e13f41ee95630a0a0dba0afc1892845013e0ba804f013210942fd846f2b22296444e819f03ba057cb6141dd912e15b2027c0f302ea007c30e804f28ea0f742e3915f02ee1e64344842f0c221134284836e809f05d404c801f0c3a029c2e385a50f32)))) (q (q (ReplayFast.packedGroup 6 0x1f1e00a8cea8f7b00545d247a7802a2e4a3d2c015170d1e7600a8b9c8f2b005452f4785802a2cc23c1c01519b91df600a8cce8ee300544ea476b802a30823b4c01519391d7600a8a9e8eab005458e474f802a328a3a5c015194d1d1600a8c948e870054655473d802a2d0239bc015164d1c8e00a8b448db3005454246cf802a30b234dc01518991a1600a8b688ccf005461b465b802a311232ac01515e1194e00a8c028c9f00545ee464d802a2f42322c0151785189600a8b568c4700545f44621802a2fc230ec015180d186e00a8bfe8bf700545fc45f9802a29ca2fbc015149517d600a8ac88be7005463945ef802a31aa2e9c0151765082e225872d118a1fe46b8820b0e6a287a2dcc0d119a116ce03b8069097116be14582891a0d16b625e85a1097116a682b86fb2081169e7bb86fb1ef516862e194148b3b3ebc0de8eca8b0f02dc09b96948af30b0c8ad91c28aef384c73c45438012001c282811e8a7b1ce428bd143116e451a284c5bd0c2a5442162c01519ba2424162801519ba185c4a8801519ba51dc6368cdb0a12170c66b860b19a21124a44450999b6145c2848b9e8a2f005466e861725b251dc4f287330be631b46688cd70892146c3c988c509861f6a162c517173d0a3e46587ff11921ee408182c5051e140a28bc50919b5143639f85a32a5a22b458a4509aa1a1424465450b8cda4dfa284c50919ae21dc3be956e8a13005466e85c3260113de3b88773010113d606780d1177913ae33995f6869b0d3478744d987ea4f1a137c01504dd125670589ef002a5a1a247c015106511b600a900d1d763e7c0f981c500ad03fe07f820a88d70054616874318910fc602e8cbe82570cdc09543b380e64e8a1cec7371caa021a1c1c60b1a7504ae1d9812b002a25a4bb48ceb070651dc1958c7e870710fc5d8805d07e104ae00a83b3087e06ec0958ca713aa32ac610873929da0db446288cb0fda1ffc2358b871a120cac27e412b876604ac1ce8b8528ee0e0a095c79b087e123c236938b1b2604aa247c41b087e53b446282f511961ffc8c087ed0e7206ec1b694c51b0e11ac35e848f2716364c64c448f97022d7448891e488d710a4303843f08d511b65c489d3191911ae565917487e3466c66343b387660054018860d09ba461c5c2839d80ba32221c1c32b18a90dbe052950086bf120c903877f0aa90cc61988b830e262e22198c7151f190b5e7639053209213d48014283850641ac69590e30eb64542141c70d110634ac89c876121c9080e08d820284af095c600871517b5095e389871917bd085600a8a912d1e297a101c6ef002a2a4455d893514bd074600a960e83232e246528bdf191a1a9c438412b993e522465241138c2e21a2071d6490ef1037e36486c7187502be057852c813300540c8404f802a4e0a00fc70d08a2085410c81110226177c2ea8d0c802b013c00f81d1002a037a027d05b009e095c2a18e071c460264095889d06bd0266027825720b6388c2fd812b013217d46544099a0b6013c12b8e23021e17ec04c812b01c60a0c2129165111a1fb44ec82028507142c3a58c1e84af013c04c812b20b6095c141960905ae2e2421484eb17060cc46be859f11a50cc635e86c907062d7216bc12b2c120a0c82d804f0bf602640718b5d084a0b5c8b2888d0fda14f4b30815b2d862e0a16bc12b0bf62e142d491ec8507013c00a812b2c122b4212bc12b0bf658242e98b7e809f0cc4027825709b217e4141812b0a2e393c312895b05ae306a198c04f04ae1364235858702561cf42bb836f06622c6a1b7c73d0b5215da16bc88d0d7a1fb48c095371a8a465c0ad80c50e1a5b8a027c12b08d6013c5508b1f2b22308c39e91ef1919013e235812b04ae013c16b9591168d0b5e2358257009e17ec095959515ee25bc60b404f84ae013c217846b0bf6416c39e82d70db6169c39c91c30c46355c06289c685af17ec095836f30122c6c44680d105ad095e23585fb0256095c4b78a9485af1fb470e82d6809f04ac1f8804f08da123cac884950e7a603c2d48b1e809f04ac236839d0bf61434312888b009e22321f8c12b07e211b4aca848f092a603c1ce449586823062247c36f06822c62236c5fb0256174c54b439d8682325a027c86122e213dc02785fb0256603c2868341144a323a141c12b20b60e743ba85f90a12125454d848f08da145c1418c1c8a130e742fc812b0c4622343f695370a1215dc027807b2b2a30742758af68a130e742fc8623111a46048cb850b0a121dd41a08aa68a130e74095891f152d0e76095839d092a2a6cac88c1d0b4e1cf224ac12b0b5e168427b873d04ae564457b448f95360d04648439d8bf604ac311888b111a45c43f6886b073a0dbc28484950e7a47bc24744958bf6188c44687ed111645c409585792b2a125460e457994f237bc54d4509994a12566ff9660891f46f4386856d190d0e761ce85fb0c46222c8b8812b04ae564457b873d1bf22c5a1cec5fb0c46222c8b8812b20b6013c27b82c31bf20fc42f7839d16fa27bc7828c8c873b222c8b884f71bf2223442c87ed0256321454a839d190d0fc62fd8623111645c427b8df90256320c1a08a94825704ac30e87991ac90cc62cf88d30ac217ec82d861d0682145c7348283a7961892109d3a3096904ae19885b30662084c04c812b20b60a0c1f886130906) (q (ReplayFast.packedGroup 6 0x185c0fb842d08ba0ebc19a84dd046a18bc70d859f07e603940a1836b011e027425785ed029a13bc20983e50e9a5e5c38685348a830c9c5774535889230fcaa0832713d1140e8a684798df644b21f9c1f7089e10b4c1b8ddb0216117426e82351c3654c430b862f2cba15cc08384cd06d61eb444891ad07ca079c46780d9071d0dae0a1808f095e46b467788ce866b5974a3b86ef1bb6041c07a983703a6182c3158335014e023c02b81ab0e9211e4493832717ed0cd6b2e862b0c16176c227842d08ba15cc6ed810b306e51dc0fb81430f5a0384448815303560684209959b07ca02e416f97eb2931074e2b9853528ee0dac6ed80f51072074c19a805707e6316c4d4949087e752dc0178c6e83a7140c1f981d3066a51dc0b28b088a070fcca4a883887e7182ca3b83f3046a31da0e9c839066a51dc0e99491116645c444b8b0883a720e421485ff13ca167c1b58ddb01ea60dc0c494910e2622cc45c88bd10c21fa443687bb0ada15042a282050ba213fc2818873078223a40e98059266121cea3b850918bd20e61b5939d1bb603d4a3b83f318fe318c017850918e90fce29a836b07e660da29ad4770a6a111462e4535a8ee0dac9ce8c7b1bb603d43c98533118a31bc8c089e52342361c60786bd01ca13bc257814286d70cd4a3b836b0a6a15cc5878c67265631da2b9c6170e6514d61b594770a6a4e446334535866a0dac29a947727222c3a29ad47724364e4462e436b866a0dac29a85731072142402b4839942a0daa2b9d477066a2854588453586d62854a3b86ef0a36158419a805713ca5bf4439859f118e180490a890f12910fce0c4839f8e7255bca35878c86d70cd4a3b8b0b18b20dac4848c6886db0f0443e43358c2e26e41b69477073e31c46cf833518c90e7ea3b8c5b0a6a37e4462918109ba1834a488c7486db14d4a3b85fd06da141c261839f18be146c1f98a29139d0fce62f9837273a06245628c62873f367c10b8a2901ea526a1b6c44507e60db41cf43f38986111429a85fd2dfa14cc46280f52302085c41c857328ee0fcc63f439f888a14d4a3b88bb073e31a245dc4c30bfa15ca29ad4770c2e26e439984dd0b9231bc62e860d0c6a11143cd836da432376a19ad4772dfa23143f6833518ea1834a3b86170e661374637966300ad0cd6b7e88cd107651dc30b833518e21ccc1b68c6e866b51dc62d8fb700ae16fc19a853518de568462948a58d3600c436c487d8e761114389890528de440c45248078c1221f23b6d117116e446a06fc0df188d07367868f25039a3cba329d2070bc21cca313c63f2d5907263138f6d1f7e072475a46278c4e3e240de8eea8c4f070c0df8ea68c3739c475481c91ec917ae2f588bb039e073474e45eb9d5a3eec0e58f66887707949a54391a492189a13fd0bf16c61b245d34161a7f236fc42a86cb0db1039e07a81f700021af412480e702c25ffc13f93f91b7e45e43ca427faffe000435e93a681cf039c124839103f207ec01197e300021af420683fb05de47441548806849309240fc81f704fd039e12481f903ee039c13fd07b021a238c0018043109e015cb4282479ad633c40de8d8e81cf0fec226845d00021af4124840d03f20fec226843b1f3a5ffc17780e7120e5c047358d4f00e209fc123929f100d09febff80e700021af420683fb05de07e42f5974d2e2205f413f84730c3625e4572461b80021bdc6c0443b83f607dc08b81f703f20924b4280010d7a01c403397e319e210ec6df816100021af49d393f8887710ec13e8da4887707dc32a86251a72188a13fccf304fe001c7354279800639ac20683fb00021af41778dd484930fec226845d03f207ec47683af07b20f74124907b021a000c73580c50086011c13c8cf320964cfa13cc1f903f623b40fb843b04f2566c28a85c90c36193c31184470ca510ee2ee82352b4e193c3b68ff90c3509261ee83d900021af40fc81fb11da10341fd80f50722008c038807304fe092417792f902c2377c531424987ba0f641d781f903f623b41fd81f7089a09245188f9d0b82172421d846111fa245213fccf32e8e230c682827f19ed1ddea328776925317dc44587210eb9249e2d58db0892b404476181c91ef910ee21d80312ee510ee3ca826f0876125446c443b8f2a09bc3d2889d08424fbc2e991bd0e1a1e9c222873b08761e3224ad1bd0db610b41619703092a1e52491c7a5020613f2388c9210e220ef4137888a9243026442e47a380621e8a48fc621066e1912094c8c5119645d43f691810ffe5244094491197aa387c37d914891ff174ca6287bc91fb193ca7b862291bf1b1c2f9419383be064a43cc0870ea641823f0c2a10c0514e629c87e08fcb1f9443c85b491bb410c2b3902e802b0054a1c476d802a1db23fec0150ff900c600a803080af005402b48d9802a41c2469c01521d122fe00a93fe915b00547ca48a9802a4832388c0150e21228e00a95fe91430054b0d489d802a2b7244ac0151605223600a88fe911700545544887802a2a42441c015182521de00a8b7890e30054589486f802a3202434c01519c5217600a8ab290ab005455d45b5802a16d2423c01518c120ce00a8c8a9057005465d480b802a32ca401c0151991200600a8ac08fef00545d547f3802a2cf23eec01519811f5600a8cd48fa3005467447cb802a31223e4c01519b1) (ReplayFast.packedGroup 6 0x55342e287050bae15642ab85e317ae19ec381872b082647ac22d92c92759026e111939102721134a3b81b301360064005939929e603c41fb814308ba02a41f2409ba72251dc0d9822300ae04e4226955f0bb24f64361895b20f6026c23946c3a8ee06cc02b86e30152125473883cd1ed517662ec8143027e042404745d9a72251dc0d9822300ae113409c97f12d4604dc239c5c303ad088e9c89477044655340d993990449088e239844d2abe088a239c225272251dc0d9835d02721134aaf81f929e61494205865324724d7423986291a4504e6226955f02b604e49c887490ca61af404384d50e721fea2a9c73911dd13b60e9905c827311342768553021a597c09c455389da1134aaf86090bb204fc3619391028624743a4803d20f605cc0a885c307ca25642a984b1050525662aa973309691b0e27686cc8bb305c40bb907b28da5a8a276c44d00865fc4078801902125a8c9ec975102f90d76480844d08c20fdca3b8959065253c44b0835d0c164794a9585d90bbe06cc2768159109d0d764b0844d065209c44ac846107f21b0c23194d72abe51dc17c812100ae02a44d886350282050c0d985c30212247437380f10972009402282a30dc6018c4748f6b2616257404287c1232237c48018f7106ba3f924b0c44d08c20ca4a78895907ee535ca3b80a9136205040a181b30212011c01180f102b2177c8f2495d9f4206f47ba48b99172480465c495b86220a840a049598c6a113436185c30301255632192c485970c44165831492a717243da80a7083310640a043cb92a60f341e5865492a7193c1ea875492a319cc9a74949924232a24a0c16302ca329231dc60d006118e631d82730c7124d60fd824915d5248622582fc91b754eca8647e58ba64fbc44e45818b023ce23e7c7cf30422fea3e7c6c90d8e2ef23e3c0490ba51b561eb838682eb1e1c9118175144d136e2db86eb2d4a53521ddc3bb078a20ca235c1650e9d0eb629b87e483c71b544a9410f924201260248031021e24d209dc43105e24074176410f82760eb408781e3067a5e9c32241e38276114408781e303ee38c468482c323d247ac4b890f10d3211aa1e1c75507861952235c2c30c0e11ac39b8dbd2dfa20cc46290a9294111ae21f846b018a0394503805688d72a3c178413b875a0124228810f03c6199c161880b112e23148c094c50efa03948c6813b2d450eb619b81e3234222cc8b8804907e5078e02480310f06136c01880490f06388c3e381e31a120cdc34d41e380621e0c9958722809300c41d68803088a113c23c8743112e231c41380490f3251d439d8723212e1c840c481e30f8d012601883ad1006111422784790e860d1c2108897118a1f3c15c861d23521bbc43788db00910eb64a0810f075a46844599171112e5e9c1998622875b113c01884791282381c71193690d9e1f2c3b5818908d60d1c21494ad075a0ae4129897092831dd43cc965d0dde25044418e2f118a46046c386f9225d25068d088b322e238bc44b884681fb554c98d917901fa231249fd0cd21ce1bd4870493b9f723b9c0e290c689e31ad427849378bde21bc43b8847083a3be249ac6ef1dad24c68238ec5038a3eaa495cfab208e071c80949279a36053c9cc97ba923f15649d4894a8baf175c9e9490f87a62a72481c5650ace3f72474cfa911d23b0a47ec54b2fd523a60de8f7c91c73eac0de8f7e91871d2445dc659010d22e6900818d1745226e1f3838690fb073c7d241d783ae21f40de81cb1f4921f675f81c11d5121ce25180772b3511c63638471298920fe8aa914f0dea44ba41cc6210656193240fc95725a11036206881e8bb3176483e47e98bb24c7a3a8cb9718ca333416d8cac8e172994ab545d18c165bfca88436d8b620db20b4cd8302d115f621f91d28adb10a4303871501c5151630a85bf0c61150648f833d0666199a29ac78309b70cac43744798f321b0a233c46711060cac333446786420cdc2f743f3912e202a1cfc327064219121b2c63525ea18ba19ad1dd2341068619a80a928ee1bbc0d0844f066a45ac9ce83650e9215cc373839f0ea211e21cfc6fb22550d960d086a31bb6041c41f85bd1a02050a0e9c6f92259068619a8ddb020e042cc1b81a1035620fc0e987ad0af9074e0d08d9f089e0cd48b585731bb6074c07a939d306e0d942c289e5073d0d96043873b06422be46148c17185e0f3447441a18e9251dc37781d3089e0cd48b58ddb020e042c9ce983703ee15cc05481a102861b9c47281b50e16054c1b2842d2a6211fc82843658e92185c078860b06ca3a148a68423098e11fa1b2c7390a810ca63618328866b0d9419a85731bb603d49ce81d3046a182c1cfc4490a6638bc4629181064230eca488c4086cb0cd4a3b86ef1bb603d40e9836527161d24233853486cb0fcc0d083350ae6376c07a98370312074c26d8545089214cc1cf836517e9151607a8535889214cc1908c3c89b7376c083844f306e239444d810b036a51dc37781d30c2e182c0a98749089e136c29a805b08463a142a0c32112d514d6215845b145625647c544db8e92113c26d91ad00b610ac22d8a2b0e7243b226dc7490e723a121f9cddb02160684a3b8267066a074c3a486ef0a821ce485e832109b506866ed8107021660dc0d087d312061724acd836b808e050a19acddb020e042cc1b844f03a6))) (q (ReplayFast.packedGroup 6 0xb0c0a094430616104c21682eb0f3e20fa12ac01f01d65e6a129c053040649acb694053840601d40ef82a12156507402982a50bc6179430a86192c823844920923f254a0f941f38031003218fc150844d085653642099453060a5e5cbc7848315d5014e0ef807502aa06bc10185210542507431f90ab05ee49ac6e192a5035a1f840618490806b014c37d8f971eb23bec01a908680a7444c7f58f8f1ea63bcc3308035806a50ac029421582823a5c00f4203a45a49ac25e81df054224f485581b32e0e0806a3b804883fb09bc00f418b836e465402b41298fca1e9201ec03d005d033621689e6818f10640a1403d80621e6401e406191be21ba027c0db0f5a054c28a403d807a007c21680312906118c1ec804f00ab13f4423971710dd013e23183d900620154027880280ab10b4230843708c60f64a41965d006251d402a87432cb6187202ad4750c0e1ceca7588970c9e248c46388c904aa209c40a83030881013ebb28832807b0484b2e8054805f015400f826f005e20cc04c803d0e6e0f349f7816310061dbc03083ef21fa1f7430880c7118a218c066804f0f1903360fb86190a4217c428784c10f1a13ec39a8354818f09bc41984210fda206c4e681fd06c620ac067870d237a1b3a030c26f1066026401e873727de200c0b183cd0842123c2878793118a1fb440d89cd2e5638b40fe882b0fba173c06785131b1a1b3c1a28357108d00be00f809900aa007c063803d04de00bc3aa403d9b3e123a017c44f11b2123c01783ed03a21b9422281f704de186444b88c50fda598469b874f0ed24974b6184832d660cfc26084c9098e193c4f18e9301ea00f44de402f83a21b941e0826f0ee21cec22281f7233a1d2c30c850f112e231446388c90fda209c3dc83a5074e01840c4818b2cfa03d401789e30a021da426084c525864974426874f0f52033441240c780aa123c1db89f1068e108439d84451b3e031c02b87f30f22231440d8512818f007c0b183b7068e108439d8445112e143c46288c711921fb441387b91c5a07f41d283a70b9e0334063818b1b1a13ec19f868280ab123c02a87a7003e09bc3d289f10fee0edc1a3842123b61fac40c89cd0a261ef202ac11d003f223400f8795111608541a880550c0e10a446988970f8a04a202ac215056a0154129801f0bea220440087951116110c46987c50f2217dc46288c711961fb43db87ff2de2080421286d90f1255341014201831217dc1ec86010402056c3b382930bf1085602a801f0eba10843ae888b0f2a234c12c8214856b007c0cf87952c5a222a129c7a11116007c3ca82530eca17d421788d30f8a58b41938e2f22ea17dc0cf85f9118a231c98d83dd0fda209c15a875d11a2200430082c9084a20f436c42c98c02062471788c50fda0c9c2fc83dd0402056c14942b5888610841a383b706025212129c01f0f2a221c22687c52c7217dcaa6875c803f007c02ac85d08361c44164401f9116113c39d84450f22231446388c9103646043db889f003e067c6cf85f70782094c2fc8055100205942d882b52a2e39d437787190eba0f5c86c90ed1f161614b7d817f26e659f202acd9f0bee015438689bf232e1d7439285f4856b0f042d893d92a2e1c643ae4055888a5acc42a80550a65094e1e0873b162a1a9ca6085b10e1a2004b598855298a141c2fa86fd085e1844a94401f888a1cec3c888c70f6e209c22785610e920fdc44382532cca1a243ae83af07ba111c1a387b10bf220040c4831d0b8e007a129c561088a1cec2fb892907820d84af88939032a10ac17e8227068a094c38685f90d460f5c15a8fc119da0e2a1fbc561088a1cec3c888c70f6e209c22781f705f20c9c2fc83f70bee24a41e083611272065421583d721da385c1a2870d1f82104c71493bd0d6d0fde19385f913de0c8436c40fd8c0e229c07e43718e4a5e5a1adc5bf03d90d3e30384708623107421386668613108420d874485932174469857c8183030420942a79e6a26fa124c4550255064e38985a32a85055e2de81b2820312cc48840f3889a557c21682c323a203cc08082ed054e0a6ca8085790625040604691d101e60f749ec8181058610b41ae844d2abe03940809279032619b405484bf097216f448e895a8203474407983dd01ca015c070808d27b20604161842d06ba51dc22682ef119e0a9c14d831306222ae4124810d20f6104c92081570201064e02b94770d7a1b740008773131e1ac49558fb1026e0d3c080c70f03ad03ce8e882c3089a557c3c080f307ca04047c387731a82233a079c44d05861e04216808d2a9a17243da80a701e603840a0963f20f6093c14284b72bb60bbc473831282031134161878123a20234aaf83e529b214147c3817f20f603946a7937d2d56015c9bf82472151023604682c3089a04048e785c50f024e4404d80a72fa63d046878e0e820302348e882c3085a1134aaf86090b861ccc2eb85e30bca104c080855706e22682080c48909162214080855881372474184408d8b86026c164808d0282050c08693912b36122c24180f0811b4e44a3b808d089a026c1fc845d059202a40c942239f461bec7d3419383660f949cc808e811b4e44226809b07f2117416484070c1217142eb8223011a064a111c2c90282050c086835b12cd04e61ee92c8813704e4304835d089a557c11189350136) (q (ReplayFast.packedGroup 6 0x5d43d6817f047a04f20bac0310c2a18ec3b781dd029e1944163840b2ba9055e02784b7016702cc0a041098d3e40fa059c031213617240ba818b006203cc100804f029202cc1f1815703d502ce0c5810d0212008c0ba80b3001a00c421a80f30586080402781490c761dbc8be919306160c3c17181dd099a06cc2f8852b06f60f9c44d831907150dee23f93228633015c11d837b08810b8e0c5820302120b0c100804f029200c421a86410c921b444a582ef0d760e1411d81b30d5a0f3a0bac0b30406062c086800d02120b0c100804f029200c431d84350ede05d40c085432326008c00797d70be21334358894b070a0bba0bac5c9006102ce101818b021a0034018843501e60b0c100863b0bbe185431492230f0e050c3d682e902ea02cc18582e302b217244e182af1126230a171c5c9036505d621a83ff069205d2101c5c30061062e01885c3009e0524018863b086a1dbc0c5801304060c64230878b0f0e1af43688629000213340a185f105c602cc38482350a591186027818b04060c6408f80730062557c25c85bd24aa021c4cf83a186561c5a18cc0db0285080e0c580310742114a009c0190026047a0c5c04f029200c431d84350ede07dc9ce8617020e042c0a186330f5a062c10183ff042211843c582e9063205441c781eb0b920f8a0f5c1eb00ae253c73844618c7610d43b7877f05de19f41c285f10e020544397823b06f607ac02b8441860239c21c2c5e7099a05641c2940e840707dc01880b302a634fa0c5c401210646b2027c04f0406152c220404f809e111c0c5814088b711fc15b444780621e5c231418b831611060a1863b086a03948ea418b809e1104b7787250da2062c7148d33069611fa0c5c441009e111c47c8143031623cc180846c888300c402784470c764b6421a84412e2210540a180e500ae4e440db91a70f5611b220ac0e108291106018804f088e18ec96c84350882038411e444788d2050a220c0310c764b6402784350286036c07280570c5e06dc2f28d1b02fa1e2c009814f05d20b8c08f80b306160aba027c04f028508f611e8415a4b20662095c33d065614cc5e6404f8c76013c8de843523aa03841018031082205042eb891f025641ec0b8817307c504ae0278435040646f4070863b0062175c48f878b046a0b8c8ea92d90d7a000420886ef082a05e40958749133e1d44283912c882b221422980b2840718ec21a878b0d7a00043c391bd006218a40a180db23aa151c18c404f8c7610d4027854b2a0247540a1404f806218ec21a814301b6039407091d51a361c9438e8419088255ac09581ed0c6a0504101860f0efe56ec1f08749133e013c82e8415061e074a220c3e3083326740184415881612f4159807705be39ac059440b886a0aa423f86d12bdd0dc67c78f69038a3a8a0bdc17b06e10fde37d90cc837f06fc0e381c31d490fbe37d903a87db40e437d904e87a31be481b43cf8b0612e21e6cef3038e3ac21e2c03103f90f0e31d860d03f90e9619c833f0c8900be090802e86c3058c0b28c1c86af1ce40cf4355ab6a0f9a18ec201005d04ce793813321a10c0e73b82f086030c041ea83d1077e2c82180c90f2f390bf65d78be0827704ec1e1878485ef1cdc1d8875485d702fc48d4259888a0962164c71301c50ad606890da854300c4017426f8a424d7a07fc43d01fe3a0212cc3c10e765502129c44b22f645c4b7887912a26062439a8359131108565998de6835b075c02b41ab831e06345f3413b82760f3c1e48744827718841e2864e81db03b43aa816b0fe503b60b1846a80a73ef437d8fb8806b01d4935820300a600d40d180ed0286050405b8d01004503b610180350346014c93580750276008c076826f003d04ee029813b003e5e6c05b8214827700d410180ed8c2a175c15283dd06c900d6029820324d601d41299243267e0a6c25f803508161dbc1fe84f70cee1214244848d0cf6233c09d8a21247e06bc954838f01da048c692807b15022a1c53c871b1b1504ee029926b097e094c01a84f7091a080c03a92431442014c93584bf04a600d427b8485091a19dc03a81af0032233cbd140358356080c9358053097a163c01a8075027606bc00c931d04b212fc1299243046a54440a193910282496c078830b060a42a407983e2806b01d409d81af247e4c740d5820324d6014c25e858f097e094c99f829b255208d4a8893910c1a496cbf58e5905e2048c01a83d702c201ec9598f9a806b094c029926b097a080c09d8075035e4aa40d5858f2a2208d472c8123097e4c7431b865d267e0a6c9c897eb00ae48fc9208271075e0f8c1a8838f006a10548e38254827749ac101825300ea490c09d8d01144104ee101805324d612fc25e858f0b1209640d581ad00ea094c921933f05360a84a3b84bf046a28849c8860d00965e6c371813b00f6169a150d26b035601d41299243116a510c48842938df6452a12ac5b1155d06b6243860b09ce348c9bc81ac835749ac02984bd04b2080c2c4858f097e01d4129924304aa121c2738293035606b43e68b72852701d499f81af0d9a4aa4091801e84b307dc98e8dd884ab014c03a825905264c740d7801904a90a4e00f805324d6080c129807524862884137cd012f3509660298143040649ac02984bd0b1e094c03a92431a021d04018926b00ea49040d7801901e2) (ReplayFast.packedGroup 6 0x2d64a81973516a6110407b416983220fdc06880a703d226740b4811d14e905a6b8b897302d106461fb80d1014e0f640ef983703221a9c5a5811d14cd064605380d107b2077c1fb81e9067607ac30083ad032218d43a48f230f2e142420c80b30e8e19448f586dd1221064619d80a701a20f640ef83f703d20ebcc1b863507761e5c48a86e70322168c3899136875b60dc1d784ab0c6a175c3cb89d101ee1b9c0c885a30e261ddc37c91188677029c1fb81df03d20794220874906760eb40f884b127ad0eb648a8634867712949eb41eb97b60cfc54d40d1814e02841fb81df0876185428480d10432044c21b840f25a203d409540d188760fdc0f481df03ca07ac1d680a70a1210641d781bb01a20314223843f0676261c52c433b86764e545a8444794ae081e19f8b4e81a315842848207088e295c0688b96888f10fc20d8457106a45c419e91a28877029c3d743ad87ee077c0f480a70956175c4e889892c4e0b82103cf091e2a3c5c1d68f1083d7029c0f5811d1312081c4c4962d1545081e1d78cfa83d70fdc0f483af087614241038447067e07aa223c61509ae20d42eb8d9a8877029c1d7843b22ee29aa21dc0a707ee142419e8aad24a210ec1bf44418c12569c20cc615094a106221dc60d2ad510662eb8594882b2a2454694951525103e2078a6b064e2a2a207c33f065a2f2a205c40b0e89103646e8fa68133026400f440b8e7215f21fbc02f014e007a171c03d23721daa064c5bb019107c617181f082af168c0ab43ef87ee43821e7c4152dcd0b262ff82c8879b053449343c3881e10321ddc5bf0e15058635e8160873b16e41bf439b8c2a136a122c42b0da909061208244872b04dc1cd438b8d2613aa1c2c3c310190dfe1628ab483430684024429f853e00c21bdc3c32fb90016214800481c3038487f4371817e280a185c5c30bae5b0211fc23f08dd0bde1dd82f682ff0664009817e860b24dc43840c7818e24ea16cc2d9176d0b9e48a89892ac203da064c5211aa621440d180c885c7240c7ec856f22710b861ce8a0e853744448868fcb0b3215a44c4841101ed0946161842d089a104a0f8cfc7221615a4887418b8d7217c207dc0f901f62d220abc8c10b4a1c4c2ff83eb10da538203cd32d07c5003e00782e3094a01e40a0801e801f0e54915830d001e244203cc67f009a01e434f9231029f18dc11a400f8d3e4d9c007941509ca487c915830506160b8c0f3804d1bb2128414d867f0d3e12940a781570bbe062c0f8825105ce37720f8c34906fe55920abc4e509be01340f385f119fe149c83d86d303c636bc1bf815703e2293452083351475053e2c4858f1a45003e17181e7009a3764252837106f615240a78385001d053e1bd854906e2079c0268dd909060b8c250921f053619fc252839507160c34185830506fe09440c58171029e015a0c5cdd900f2008c83d80bf003e0c642f8414f829e0b8449f818b018d0e2e03c81e7009a37641b8837b0a920b8c25084a5070a046408f92d900910e1605b80bf0be20c640a1801e86f7487c14d84a50942120c0df43718906128490f829b094a15440df42e3894a5e6c090804d1bb21a7c03c867f03ce0b8c05b802306e24d8c1bd84e724ea48c21bdc5290a560ecc2a7437182424b5a18cc69f00f2185491842e3894a3a5a11ec12d1d29084e1e991aa84073fac1448ee683d72fb45058b4e837f07d40db805682af055c0df861a829307b40d641318dde267c8a0404f91c63b12006c00d014e00c4006804f03d6084c0a482c316860f9c098877f0406268425888988407080c0274131809e04c401841498062013c2e180310dde084c0f5804f2722052402b800d0c76175c0ee84b115fa343c2ab89a10876506439291a71fce230a115c6ef03b907ae018804f0f2e04c62e18634809f003431d8031086a013c9ce8797082228bc223955f2a5611942ef83ff08020bb40d9809101521eb40988158809f00c431d81eb0c5e185402782130c76077457e86ad0d1e021c461833d133d084e054800c809f00340548031001a05248f4906703d618ec31786152766013cb7d8212809f00c40a480570c764b643178615009d07ae018800d0b7a02a425981dd116e021c1f381eb0602403a0f5c6fb0d2d07761f79050839f1eb48124149801a00c471c84af0291071e05f813e81673d1cac4404f806218ec31a85d70f2e155c0278077067a2ff49578b52809f01dc5f78cd3009e2e6203bc5b10a75013e1ea8920801b00c431d804f0166003403b93d482af17ac46a81c1038a3a8203bc04f016618ec25f8afd08f601dc006840b0e3a3eca03bc04f016601dc0f98157001a18ec25f8afd086a071c0e786510c923394acd80e12835073e25f81cf1cfe15520e7c52308fd071e31d96ef0e4a08ec71486d10aaa1c2422d418b8df23f7c0e3913a82eb1be487340c7879a073c7ab40778166055c03b81db018d055e0069391006101de018863b01664b6402792f100ee12da006c04f016612fc0ab800d227a050209ecdf306e207040e58eb0801b02cc31d804f097e2bf401881570d22106435692d9029210d43b786152ad6126c3168175001a077432886d10816252c115940e801b00343d681af027a08f483d908f08a646cc2f44175816600c431d86150c5a013c25f8afd02ae1a4424d956b0d5a4b640a484350302))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c00e8468826b04d41808eba840f04b40d38a01120e3cea0fec4512d5608720e8c23d1d6106a61618f050db64f8a0d3c09f021e0cfc1a0811d169d04be1a080f9040d03267918282813f027c064810f024202ac08d8e968193027c017801d0192021c0fe8545034e04bc0bb96dd035104be0178545021e04841ec80d10dce074409741fd805e03241c98324834f0dbc01740c9813e00bc00e87491e46584c2a280c9244a069c44c83d908b2074483441a7841a10b40878121239611740e880d1025f046c74140c9a7221d2204fc02f003a11348e5955f025e11741fc83fb07fa027c30481a70612185429085f101923c8cb0992f71131032629086150dd603242cb921f06e25aaa0d3c09f005e04bc00e81a70c1206a4043956b0e9106a68df90150eb641220d3c09f005e04bc8e8844d2abe472c00e812117ae48e49aa80870ca602ac077834d0eb6085a0bbc0870eae1d6c3ac904282e3460cbe487be813f04bc00e817122be11348e591d1021e04841608177013e069a0bbc01d089a472c0c2814d035105c6017844d2abe472c373812f08ba0fe48e8801d024211dc18481d1202a3fcc143817105823c7428484f482e3405423b8ff3050e07bc0fa96ab072a3e0416c8f1c825f00bc226955f23960be400e83dd01a204bc21682c3019a0c2430a8e2502e21b9c0bb81ed054a399412b82d71f0105de21682c3089a38941ee81db2ea6165cb5194451a26039c1284171805e11340b8412f805e11340978171a72200bcaaf8308825f05c41ee80d1005e1134aaf91cb0dce07f400e810f02423b1c741812f2b764b4c78e417187ba0344017844d2abe472c09083f702e21b9c7638e83025e5b8478e417183b60f74068802f089a557c8e5801d02e205dc184861506b23c8c68992f71b8e0bac74143f7805e1134aaf81fd06df4e44184c121142507f61ee802f2abe472c0e8c33f04ad00762e481210b8207444c481fd06121c4420585c90b8e04842e081d113120d0400e87d483a317042e385c9007a04840e889150672196c0fe801d0ed50d8e39c8914864b048448a80f708c61d24aaf83dd010e113419241a7adce048a088c5bf2415043e088810f02420d8c2bd83a5034e0dbc4c442179d7e04bc78a41a78c2e07dc2df9597034e085cb5090f307ea100420283f707b60bac0c281ed13324ada175c6090a42535417585f087ef069c2df81a886df0d8c2b0836e874b04841a0840e86c7044408781211b3e59949ce80f706c60cb419c8c15181615b46044363822204849ce8d9f01ee599408789ef065a0cfc5e38bd30ada2f22088c10f022200f41a0832d0bdd0446087832d0672220a087c11106720d04087803d1b3e59941d283630ed60f74ab1842f0d361b3c1a3873f0e2a0edcb8297552a850446228959707ee04444f7836e87ef1144acb8749010e1ce41b143ad867e0ce41a08bba82231144acb836f08a2472c089800b116a044430b9597024217244dc88ed075a0ec6077979a875b0b0c21680cd01361e0425c8d192c7d0dbe09087ae86c704844c4891528ea27b21afc0ab01a1046608d811900de60da191c35f06c620ac1b78431077a10e420e8457106e478468585f304760c8c2fd436f8872466c3b4436386be1154434800d01310d7ea97841b3072309a129c25310690cee8098ec503863eaa0ffc1ff29d90c7e0c4983685ff3cdc17f8fb48537106c4af42919d7640340e28f9e83d3374c9cd88171041077e14d8b6503d22e6414881df17590a463fb8b8f0382296c2c68f2d05210a6e0e08a5b063e07a45cc87f716ea113414d955f17590a465d085091751077e0e08a5b0fee1e5ca6b832d16e907060ef8b65081207ac5c18b8f068e111414881df16ca07a45cc841f066253341db873b103a209c3db83a706c6545c0e0815b0b3e04e456c429183be2d940f48b99053e0c845ba41df8fee00340ef8b9901e62dd45d6860703d62e0ca758b8e83d707ac1488bad06762e649ec8b8f16ea593c462918106422d9430389328677077c148c1eb0fee0a440f48b9885231e5c4d341eb96a60a445cc81eb175a0a7c1938b7483d707ac5b2829b866a2e3a148c29103d71fdc00681eb16ea03cc0ef8b9883d70c9c5a941e98522077c006834114b5077e5d6843f066e2d941958b7505860d0419e8a5b16a6077c5d086c70aea2e3cac183af076203143838b8283bf03948d98b831b460dbc56c419180621f1a0b4cd2f04d248bc25c40d3803e18540cf87390c2e295c22594ed118e48540698aaf0322146c2d1857103be180496a40d3803e170c00f8615033e1ce406985e10baa177c0b4851706be1e6a0b4c01f0c2e295c2258615033e53b4462918101a617842ea85df0b56290c0b4837f06be18d20efc6150ed9034e00f8aad0986185c52b844b0c2a067c39c86050a0e53b406988c511922abc3ed87b909f6158c2e1876c83232abc00f81910b92290a0c8c01f0c2a067c39c861714ae063c4cb91a482d3007c2ef919723721c3454b81790f7d03461fb80d102d21a9c19d8191014e0f640ef81e903d61d2435398370c6a1e5c48a86e7075a0cfc1ab91511fc64514255856705350eb619887190e2a242a0f5c3f701a2025405083d903be07a434e85d70776274479184ab049e4a520b4c191014e077c1fb80d1306e07a40f283af02d22d341a38445133a) (q (ReplayFast.packedGroup 6 0xb1402e880282670124160813305aa1ef2160c29105825312148c04906450a3e76982731dc5094e020836a809300bc024801e84835bf41f94157832a063c5ca8157171d086603e8291038621f20ffc0bf016e20820f1c67720cd05ee29489d082e307ec0fc8022820b0eb41dc81a481331e8c04c40f9a56603e419840e383c60dea065c005019310a473388b310c245c430284c32a1a141c1a7878d122e38bca00882d09f6032c2b5805f020a1f5c24b40058192296407188f102e22af43038aa5112e231446587ed23021ffca4887c52c7a0014b784171954a038c54c81ff155a007c3cb8881156e032452c873b1ae2231c46592150ffe59b40cf85452502015a071c0e3155a05c43f78ab682e3007c0648a5901c605c455640e381922964071805713462a92071c0c914b2038c0cf8d891549038e00f8545157a5c5c55240c9954a038c54c80c900ae0ed41a381ff155a058c00f939d2e0a2af2071c1ff155a007c552842b0192015c9ce8abd0c0e10a46ed983700de06241b68ab702f618242b080e3036a1c3429281731e0e15642d0855c8193007c0ff8aad273a2af430384291b3e2a940cf821915320f6406482c901c62adc38685c51cb5086600f8aa503fe2ab42228d9f033e4e74b9a8abc83ff106c20b8aa4834b044c53e841b082e29ea0b8c2532ee1044e089819f034a2a1c0b8842f2aba007a0d2c1a51502525453d41a5803e044c0bdd391033d05c600f86150806101421b844d089e29dc5288a7b0e7605c43cb8791150e23148c09491150218242db85210be213041474171889a29dc00f861528e62a040b8859f0c6254445438a7f08525cf20b8c44f14a2113453b9553118a46040b89491150d05c62278a51089a29dcaa988c70f6e29ec00f84110a8a1c344828a3a8227044c53e81711502146c2d181a502f629ec226844f14ee2944b369215118e593a0d2c01f0f2e2a1c0ff83eb08962b9c18f8a5082f70d3453c955b14f627cc51d4171822629f41a68a7902f62944a8988c5119646043ff81711bd228ea0b8c01f07b217140bc81ef03ea26740348a87232e1c340b8417b8ae6007a089c113150e14fc53d411394f6069453c84330ede007c21c83bd0e7e274c52881f70c2e54944638827242a0d6499584511476044c10c8189074e55bc1a28a810826358c2e2824102f50d6622a857a834b06941a6c34d08420d64543860701c629ea1acc01f273a29ec6c48a50869b007c386871508222a1a104c4430411040e0818a88864b29a4533971714e90b563be82d510550c8e225843f0f39062e0b086e320b90326215801f031603242e1832306920f341c343238b9210ac95f8387071a0ffc1a5867b08be1e5c39440c983160c8c1928d1b0096124433880c8864b0e3472b81be8647007c9c8815c8317505400f93910316474400f85a1282a1bbc1918287232a12c43a483570a050c8e495918b00ad062e00f85a1282a374c9ec91f50dde015c0c582871255062e00f939128290306060818a863b10ac1eb916b04765f644c292e286370cf4207430980560a24042430380564a6c33242fd87b6092217bc44b044d0bae2e4913d096d0b6eaba90de85b33f247ed85651fc10a9630a921f054a2742060c0c10be10b5e7f596bb00723bc2168c749010e3adc32c42a1a77a2394078403180621e0ca6288b310c2347212cc031003d04be17b812f0f0907ae2d88258831b01240c687a700620a840dd88bf112e23143f6953702b6012401881bb025259cc0f584452d8623fc160d1d70f2506360248031054206ec45f818d0582056c0b287dd24a25b0c41542c1831a012401882a105824fbc41942c189aa1b2436786bd0d8e20ac07295370fd645ec9f1927f108d0a862e9818d100503b615086e701da06044568f80857706047cc42958c0e1c541db887f29f5083e39b8295112a0b0439184270e7a0b243f9820f10e20aec16d831b113a1954227916b10961d52107c7370e7a37e446587ff118e209c02b831d113a06cc8cc820f0eaa03e49cc8225003d0b0614a889500620ce400f42958e7a015c14a8723078a184c36d875524f623142108737088a0d1c1db8d42852b1cf414a873700ae10a40728775085a37e446291811b0e1af417984d9057252b423c8754852b007c3ba88d8852706840d9428783664ef422781a10c2e4a4211ec5672069087637c8292841b1134161842d25ca383cb7a80e72dce470c17682d1235d081e02b8789040e535c14a820d0a222932106c41d238e0d0417e420782362ba47a441fd87ea4d320d3c4f91e9d04ce191877c825f0bdc40583b50e8904b60aa9640818f0c0c277401d805e069c090801d018e04b4b218132825b069c1f3812c81af035c34385690aca3f12096c01d00ce04840638989034e0c0409640c78c2a16f400e81a702420eb41d282c3018e04bc05696432d96370c1768e5127660fd4189412f875a0e94161806703fa04bc10340c78586487c24d84992c865b2c17682f107ea49248fb401d834e08342de821d07ce3a5c00e80c7036e23ccbcd421d834e0872106c1a707ce083210ec33f0fe1083600e81211312069c180820c840f069c1f38301040e3d32096c7490e723d4409690d0841b1d2439c90d08267069c18083e7024226243a487390265081e0d3830107ce081c00e4135a71e1a7200ed799026a) (ReplayFast.packedGroup 6 0x1bac00a4371912200521b7d38b00290db645a801486d760dc00a4359882200521a7d55f00290d366ed8014868f55ac00a43459b7e005219ad30100290cae968801486474e4400a431f8c6e005210dc21b00290c4696c8014860b1ccc00a42fb9042005217ac61500290b96314801485c716dc00a42dd8b8a005216dc5c300290b562df801485a716f400a42c98c120052162c5c900290ae630b8014856f1e5c00a42ad8c6a005214ac63300290a46317801484d318b400a425b8c56005212cc60d0029092e3058014848326040068e2a845f12a410ec3b30281083e10e90332249082600a86990c1643c42788080840b4d9c9168314832337d44208308831b00540a18141097a544425f80730c2a13a49d1891082d70054305868d12864574376414d9a2a0c520a3c0150c161a341c8413b802a050c25984b10ba104e600a80570c1608d441841319a220052094c7490261029600a8043029a58749c892868137032c53a409387ae1e6a030c357031500be017898880bb40347cf85672011015603693a280931bec06b402f805e1d240d987391f820d048e2402f8e7246c47e0401f941a005602e802f003e005412c9772803f00bc12c911e802b005402480610d090056017801f00aa0052030c049005e09642e983350f4d01560c6931a807b48b425c4015809200bc12c803d0e46227400a80550eaa35d48dc4015809200f444e802f04b21c8c00a801f0f0a22843d1843d05ca11f202ac055005e096423c4055807a113443883270caa0f5c148403d805e096402e981500920174017801f007a096402a844d00c21a6c342924b0d9e1dac21482e30e2a110c1a383b7116653ec414950322f6208c0ad82b90cb646643e585bb0272024c0c495732d55018602e805500c2026c199864e813700bc00f803d002a02941ee9563056e0fe46d7844d002a00bc00f88f7013612e2030c42500ba00bc00f825900c2200c30391a1066622f431187bb0252081406286cc825300bc00f815b02d604e42e387dc80c35c5c02e8129002a00bc00f825906661874030957682530174017803d002a0964094861d04962024732412980ba00f46d7822f009200bc12c85d308860edc00f8015014a0f7409487d10276276c00a802f04b222a437190de827700540178259003e1bdc4ed85c70dc60b6c0f984bb093e4172094c3b7068e109438c8ff905a61f6202ac05d005e09640a3802f04b2015401e839e802b017400a812905460a42094c02f04b21e6400a8693025204ec1c59265275606441f2842b290609a20c8c25b079643ac37c90d2827704a4017801f0322082409d87a3203108260c880150d261ab416e854083231ff40c880150d260e2c9d58e530a81064609483e882971d6c82e4129860a00bc00f805d002a3944a3a9357028102663469006802b005402e842d060a520caf24015802a026415682c881db10ac1c7409984820c1416a40318d660c4a00ac01503220b241628031007a0124017801f00c210a430380990c4a195431180ed116622f48bd87bb0412052c6a240ed805e007c3bd8e670d7a0bd204cc01503220b241628031007a0f5c07682a900c201240178259013204a468593ef0ff220cc4918208813300f4107873700ae0a543aa4061805e096404c40318062018204cc61d009200bc12c85d307ae0c8a018c031073e0c841eb83dd0ed64fbc44a4061805e096432683d700a900c60178259114a0c844374015858a119c162802f04b214d416482c5075e064402480310d7a361c4599171002a17bcaa9879c802b012400a847c80630264017801f0062608c1548838806300c482f832b00c100c6024802f003e17bc3ce80310ef90b1616482fb063e0aa41628e4b085a0172162c02f003e096418888a5068a0cdc1624345809200bc12c83110ba60c7c16493d906470f743a1880313461c8a188c31f05920c8c18283af06222254a3a805c8623012434283112a8a1dac4d186ce8623012434283110de6199a191c2fb0d920c1482f431f80920644312802f04b2187417d950d118a46046c3802f04b2187400f86c705eb0bd409985fa860b00bc12c879885f719b4017825905f64aec36f86b32ad2017217dc02f04b25dcc02e42f5805e096430e801f0d8e1b242fd98230c890b5682f86f920810b2602e8291805e0964aab4061805e09640304241805e0964b57419b9c564eaa0c8c02f04b21e6417d4133828603949b5412f9d9e09f483940ff9a920aca049c02f1376007a02ec05d02661074024802f003e09643cf809308ce1bbc3fe832b10ee181c4f586bd0dee237cc11953304760aa445190ee812704cc19b833d032200bc097805d0092007c07f86250d0a024cb8b87a481ff04cc19b829100ba1074a8688c511960bd43ff802f01fd0646017805d026604bc1488049003e1e9ca86833d066e188c36780931d3220ca099c05d009200bc00f880b0f3a04cc3e4819b066a032446d81910efa03d4072813e826701743038429101604bc44b9717118a1d148c094930ef21f5438685bb0a4205e49ae8132825f04bc3c280490f3a1f14405412f80ba0124017825906560cdc1828241118a232c46687ff10760b248f084d7086204ba164c049112a1a1494086ce85830c3c09f419180921a14367962d0f950176017825900ba007a099c02f04b2007c099805d8322))) (q (ReplayFast.packedGroup 6 0xb0cb7a868d0d5613dc12892a923a247acb8540bd885a02f4079920f05865b9c1768f871bc622c470740bd885a046c00989c91e96050c00880bf017a073c17982ab066e0d1612086ac866f12c41c14309837606cc8d883571fc10bde6fa921304710a5617a82d304d101c60388116841f059456141ed85720a5206ec2c505b60b4c06e816d015212cc0f6834507d20ea442d41ed8dce07b437b86f9224107b609c825703da0c240d0833107921a9c38c871505ee339a0f6c257027207b4107430984ae0cf455341ed8d4e0f543cd81a10662252417b897a82db037437c816d01ba40ec9d986f7206d05b606e816d0df23af20b6c2c50272037416d81ed030205b415486f90cad05b60f68141061205b425c430985a60ecc48841ed84e2050406e82d302421be47f5903b00560ecc02c902a805700ac3328805061105b61e595011b5d020e09084a7010503760f681c901ba0cdc3cd905e81bb05b416982c50342037219bc1c903da0d1416282db001a06747be41ed858a0b6c0c041c9858a04e20cec19d066e0d820b6c4b307d903760d988e8810740c40ad816d099e020c06e81c903da0edc09c41ed858a07b20e4d03102da03740ad81330552072420b813881bb056c06e83bf092a0aa409943bf826604e415482c503e9037604187c1252e4644267815b076e092c0a18141083a037409c82c503ea0c44935827b0e920be482e9343215e3b346f843b78f8648841db84ad204237d47f7408380b200a40ad8085079e020a0b6d03100b200a40ad816d00ae0efc04283cf91d2125413e926b1ffd0efe02b83b7095a0b4c0ad87c30f82495c8c881430282408447484951b8249ac7ff905904fa37c455c82f904c20ae4108842304b60a84167965d1226251c1f1823b1fdd0ede0ad826282db40c402c802902b606ec16287b5087607b404184b7028201bc3e18671008e008c3ef849113f61f4c0a2852f0e924d6c0b6905d011a0d44124899e830f09640c3439985b60ab20f0c1e10be215fc0aa961c838f138c0e3957e839f0f3c0e74397a086159481741ad937606b2132d1952f1d087e17a83b88207076c17a82d5014e0e941db8d9f06be02ac08d86ef01361a9c8708f5d077e040c52a41358156076c17a82d5076e0e941af8095014e4744371809f02c2026c353813521be44d43ad818a826b04d4791945304c9076e055821f09260b5417a840103b509d673e8424843f02ac050c0a10d46038406888f505aa087c3b19034843f0b5407087630dea4112050c4450142407c16a840105ea087c25589510b25087e25582d505ea0a4412c8401088a0c8c06885930b2a4304842938f26ca076485190f5071a09d412b40a185aa0bd42228401014212ac0edd6130b2502860ed82d5096a028417a829104b217742ed80e1055a0c8c068821f03de16441cb82830cfa4fa439894532312467a1cbc6ef1221087e16a81db2832034444c41db81c20b5425a82f5052209641fd841908020c8c06880a7054a087c2c881db223a432472690a71f9e0e5c5f186c717d5076e22381da843f0b5420082a501c2115c17a829101a215840dd8a6503b2114c1cc8f7b0a6e087a1ccd0d5210e42b489c913504ea0e64745421f806e1204422884910f61ecc2da90d5210e42b413a821e88af19ac331908888a743248898e4d214e448c7c883990a6e2f92223c4d1209d11161918445094a0344804444589621294817876305ea0b5425284b122160e9472b875f2219110637d86f9226910f607480ef017610621ddc2f5189d0ad616a8442825f04bc14482731db909be338814e83cb0ad442b885f22f61fd42bb41e38a0e076e287800481d70bd407541119e8e5b4a075c2c904dd03860f181db05aa0ab41a3825904960794223832303c6110425b866d08f60364371850b05ea07cc07080eb23a20d92075c14305aa12dc0f981a302220fec915811b1daa4fec49240e183460b5447980e10086507c17480eb2c6a5f64ad2922a83cb0d1c19181e308820b5415684bf03ca07641dd933905aa22620f1c3470496096421e844703c60b541568323087a0d7c99c817683c710f41af82d503de0d1c125832303c6096422384450969111e71580ab275511162c88282887b10f41a382d5049609643718677064649e4a0a8443085a37f2221c2f506c910f616a81f5068e092c12c84bf1c5610f20edc34706460b541af81db07763584220843d097d1106025925a887b4eac1ee83b488771ed405b81408873003421996b883ff31fc0648c70802b07fc00a417b82f60052152c2a500290d6e1ad801485d70bac00a442992020052213d829002907a60f48014884b274400a4421a73e0052143c2870029046608c80148223044400a441f925e005218cc31900290c2e1858014883b142400a4419a7360052079c0f300290e6e1cd8014811b023400a441792a600521aec35d0029104e9ce801487770eec00a44118a8a0052205c81f002910262e88014829f053c00a440393620052200c5d700290fee3f4801487f3201c00a43f78ae600521b2c36500290fcea65801487d734fc00a43cd8e0a0052105c20b00290f2e2d68014878b279400a4383870600521deca2f00290ee64dc8014876f18c400a43b5921200521d6c72d00290e9e4a58014874b544400a4235846a00521cfc4dd00290e464d08014870f) (q (ReplayFast.packedGroup 6 0x14e4898401b800e029c162809501560d7c00d821f1312011c02e817709560b8202ed233116e25549a7840d0ec6411a023c05d2019006e00380a7058a02ac02380610136006c00e81fe813702ac162835f03de2264a0c8177012a49144574061895610047d1842501aa2622023c0a703c5006e05382b907720ae40ea80ab000e0cac07a8a290256103a003c2c5000d004602397330cde05e439440078022001c053809f02b9004600d80610022001c04d90052e220b4204dc007002248b425e401b87b2006a030c011097d013619f8356809719447eb40478c865b6a008c01101360ab41ee800704790046030809b055a0adc00380bf017a4a7c68780e12396004400f847b2e22011c3da84e9039d011e8e5929f055a0adc05f80070171004605e806101360ab415b8007033600441648cf908f6094c023804d05e2012a008c06101360ab405e80e12396343c14882b908f65c4400880d70f6a026412980f081af001c0f18d35117500460038011003210ec0dc891503c6035a070c00708b208f205ec061269102e604f80bc8137001c3a440618d22001c030822903e50186003887309460f7407380bf07220fec34893ab08320f6400381492ea648c2025c3b100c1001e191810303b6107420882d51b3e001c20b87b5028203841ec83dd1e420a149d996131c7602640258d7f1d9a1d4c276404b84ae1f3c8a940078206076c02583d907ba001c20e80a51c7610446cf80f904ae026c08892d70f9e02e207cc10303b6012c1ec83dd01f2001cba38e3b082235fc04f92b281f31a4c935933f2ea60d6a003c10300960f741ec8e3b03b6107420882d51b3e001c07d8eab2dce026c07c926b0d3903e671d80f881f7001c004810300960f741ec8e3b03b6107420882d51b3e03349b881152766026c04f92b3217609f4780409b84ae3a0c04d40f9856203e46bf40b983323cca025c41d05aa040c0ed81f503c607cc0d1841101c2012c2c880b901f6061408990cb02964452089d79b02c103ee18e941f279102e616a810303b607cc20e81f503c6100402586910226164407084111b3e4ecc05f809b0ab61f3c8e880b901f63d52089c2710d5a0a94339828c8207044c04f81350205044e04f811307b20f740c5971108220b5417a83cd08021b9c1528277256608fa13bc2d5097a062c20e8d9f08761ed40a08253093603c4079811e847f09dc192418b85aa12fa089c2d5097e107416a81f51a36226200dd6d7058e027c1ec841705660f6420b91cb086e0ffcb32811b08c60adc377842b02f2062cb4f977b02b6006c7a78f5f0ec23d6a00dc463056e08fc3c788c5082a181c190801b0225062e8e583ff07b2105c23182b70dde10ac0bc914121da1d8c3b0914d22ae5f04bc7841d0206282492186ad0686062a163c3d9082e599408d84630dde05e448a8749013e0d5c8a08f610b462b1c0ef42b387b2118c1b183d90dde0d1c12581e3219a1d6c88b417982f20f6416e82c9068e0ab43a4823c82f30b740bc830b02920b2415982c7073e1ed419a800d05990b1e15987ae829305241af81ee85670b241f988d10f3501767cf805d0ad212ac25284d3010d018615b8060847b105c11e40bd86ae02f2157c4b30749055616282d302aa090e16d927882ab06cc02381f70572050405b806f11e6255c8c9824302aa139c07888fd2931090e1fe8242855706ec0d9407585a6037403a804709220c7c270928703660ae41bb81410422108c1fe81e7048737dc1c740758c7e090c159807503660804921426f86d2060211cc66b279a08e2132c3f119a508f61c9891483ff1f8c527419989ea340a025c4bd096e012c137418581de010c21d80f082fb096411a40e7856e0ab206ac23d2055034622781b2817f5ccc93283d904c902f69599156814b4eac715959d06b10266009842d028204fc01d80e501b602a404c81e70ce65d2416f80a509660ab2052c4ab269e4ecc35680a7096602449a38057080204c48be81b308b224aa04cc013028204fc07280a90962036c079800d085a026405f80d100ae02f42598091011e0bbc69e840701aa056c05280e72e660e440c040e7828212ac2008425096204849cc961301ce05f417f81fe82fb210c45c40e782ae0b6206ac4b3080212c421080d52dba03b206ac0d107c902fe216845d1ab602f63368344802702f405b80bf02360664009827b1b22039409b80b901ce044415782e9055606140be82dd01a90aae06e81ac822302fc08d80bd016e364409b80b901ce039413d8013033210b415483dd013205f4027805681cf0f5ca8440b981724eac05c80bf023602f405b827b026e047c03980e50026233c9d986ad0222190c3208671099a0aac25b40b9817e046c05e8199016e09ec6c88137023e01cc05c80e50026192c31f86490d1a133407388cf02220aac0a4847b092205e4498813885570b6c172825b03920b4c16296fb048e58c2088c2ad073210a40e496fb009d039e072824081730394216974701ce02e41208e6c8173039c347863f0c9610b404c800d01721cac06e8111039f073c27686590df234d20e7d05d0cb23b343a98d7e81cf039407380b90d5a03749a440e781ce00342168f131cd9039e21682c7275639b205fc0bd085a03cc22680e705865bd405f81cf275e5d320e7c2c3089a5b5c9d790a8817f039c079844d017a) (ReplayFast.packedGroup 6 0x26240ca850c807f09c41f7803f05020e2c101403f82ea069c36d90ef26ae00be8c491f68007092c0288271005e00fcb83800326ea08d4b0e832a807f00bc001827100a2003c125831105a6027425984af007e48bc024815300a60f9c9c6834d089e1d2437789070d4213bc17d86d300b5014e138824b06220b4c04e803f02a633b425784b3115e014c48380e504365b7c2e6405383ee04fc27782110e990126138836f06d60cac3cd83e7120e003492688ae807f5874205402f800608ac25884b3081209c4007805100061074258816b09660ab41258291005e4d3c01f80e51e8a4eac313877f10f2411a01fd707122a06c4170402f896612c401f400380a209c405381dd000600bc061808f04e20144048826d014e4a546e9804901ca0b02024c1e72e2253646e9402f805e000c0208271001e01440538603015a59fc2578069083a0c544c49377009207c2017c003008209c40078051014e11340178603015a59fc257848511f601a412682cb0b323ce414581f113da067a017c44d000609c402880a7053e03cc6e9848501220054488826d2529005697586df0c4e502a001c271001e014405384b505a6000c0178053002a5b3c1b54053805e000c13880510142113416192e5085a597cb218e6e805f000c007827100a2029c25a82d3005e13bc483964306da16cc1f38301131200744be8052805f000c1388051014e01ac01780672d960f9c457402f80a209c41f3806b062a07f4001800f04e2014405384b505a622bcbd688172d9606a473785b306021d243cd8451005e081a035c27100a2000c05580bf04e20144053800300d60fa4b658580817f01ac2af96cb07ce0e3473d8675062e2bcc09340ab84e20144053880f07ce0c041f74003801e09c402880a7096a0b4c10081b30122000c061808f013a0b6c26780bf089a031c1f28351232603446db84ef0832056448385ed06f209bc79c80ab060e2442068c00f04e2014405384b5018e0f941a880f3053e0274267954f0c4e585492493a10156422a063c0f3053e09c4b6b80dd0b9a189cb0a40bf801e09c402880a7096a0b4c4d7827100a2003c05384b50602080416982db083607241d181c10fce0992055c28b04e60ccc17b90a4814f12c40a380a71ca20c52053c90705f617841574051858a0044003824b04e2007419e80d30521005600a917e801f014400780a709520e9418c9294814f003c05382d3245a3ada053c051001e0e9418c8eb681430cfc19981a480a31a4413886ad094e128c01fc66d1e8a0e92007c271007e02ac252800f1cc900fe13880ab0142029c31f8499093a345c028881705f6179c26480bf097e0d7c01f80ad011e5d141e283490366056205fc69f09523992028cd17049613bc7a284191b6e011414880510992093c12682c500460d9c4c68159017303441f340a784e2029c05580a10496020433c8f4505220b1425482d324624d9c05c922d017e23ec1f340bf8cf213bc0a097e2817309c405580a7010209c433c80a70dda2442053c24b014d02ae1258691094619cc04080a7898e457440b82fa814309c405c80a10156039405382bd094a1022055c3fb03d1029e0508011017209c407280c70da61a7c14c83fb014d028605c80ab0926092c13880bf00da1294b6580a1062248b402a809f062a005408b40bf817212fc0078298817b1ce477740ab815602e625482d3245a0a62052c0a509dd02ae0038271074a0fec18c8299014f07a403684a507065b2a052c0450879027e138831a800707e4001884f04f1026e2d78cf5052e11d204ac095064632a42c68c8c812b001c58f818112821b9c7c08007163e025495981a106621f146464095800e2c7c0c089410a1e3dda031c715000e060438c816300c6330c0ef81f706d606846b692b306720cb46238c7b0e760944b52808680c7268c197406186b235fc030833f256501860038271030234d4732805d02da1be4131405d814a4eaca808626808f011c003805700fe2fec9f78bd8808f0174003812100c20ae40238eca80c3001c02b833f17f62f645a886072ebe112c99b8bf504162fda02ec05d067e2f6202ec2b7000e015c19f93ef17f5011e02b970707f25c7c8f88f8480873eb4090804307ae06ec02e8c9f197a1c843e2873b13e203dc5d3808719be0b8c290836b1e460b24023405d83764fbcb398c8519321f1439d858d05922e0404380f706d63c8c2c58585008f4bdc795404397f64fbcb398bd917ea0b2416d8be30f8a1cec2c68b51010e03dc15c836b089e162c07583c32151006e0ec801a80230b140038335058a029c3da80111a0210ec006818d01e1004616280a7087610040a087b5000e00441648231066a00344b34011858a029c21d8141082e1ed400380111376010c02386f113ae0dd403984b719f249e412e8334808f1ed402380a70282025416280111376029c0238249082e500c0038141024206ec89e83e10e92267c13882a320ba018c37c8feb06063bda023c0070769004600382b5058a0ab420b83af008e0174008877f26a24d4c8bb8007133e13b202ec0a702821ed402e806106f6025693c82ea80c30b14003833480bb011c20b800707c1011e162841705521aac1ed8271014e050403787b511e6001c1b2874905720bac0dc82fd24f205144cf905d09da47ac39786f9058a06ec7f58f932236)))) (q (q (ReplayFast.packedGroup 6 0x71c26686b512210116054804500160d241fb82b903ee00441f5836b07ea10141f385f12fae14ac21c9458808b0c4411a80a9040248bc25982b903ee07840f38048807708d402881ed0f3608d4028804500b20c44008805704020fdc00686ef0076041c4ab8ab1011e19240a1936711ca472401286f911d1016611a805103da0fdc15c81f70f361dbc1bd85f10e3e14b2022c1ed008a00343cd405180220dac0af81b4808b071c11a83f7057207dc013c6e30ede02bc2f84025804a009c9458025004e370c25a8f23029e1d22014c01107cd009e014803f013a02a40138feb0ce60934006879b03420262013c0290152584c0138029015200941398401276604c432c912c804f3fec7288028804b009475e8027007e02a4028804505ca072416d82d30022402c7d183e703560dac1de81df16aa2d6432c8192808b0114028c1c901520b4c3a4808707aa1962022d00b0966172c81b8ec91fd64dec23292a0804f009c8058011004e011416980a905260c02022c1c9078e26b2013c0252056009c02284b327663bd2022c4b302860aa413884b324d63b640088139096612b416b8feb1de205044798ea3005620446f882f90dde3bd2015c66b2442495c0458480804f0b6c008802705a6004405c8029007e06cc17281a106a900a60128ebc804f02a425c8143048601d2012d02b002201f4013805b0056014416d81410286009402284b90052090c0fb821102da01d40aa898d1ba5011603e814100de050c169801124d60164154804527b65d24735898d08b20f9a02cc07d028605047fd822100de031407a805900220484b5d8d35010a1f0c3e09191036a37c40a287a9098a0afc05a886709fd00960128fa280a300947d1807d00ba0144164824b1d0e050a028c01100a1017603e8f41207501461888235036500ae1568027004a40ac02c807d002204841698051095a01741b7814300c209c41548feb2d7600ac04287c324ae0a84167965d24a608ca030c07d02823e8c108801106520f9a02ec051004e0094815801100ba0f9c25682d300b2004413882a91fd65aec0d9802b824202143e192571f8600ac0c889131fa2133c16780891fa50176169807d1f4605041ae801104c101461698027004a01f400884b90dae0b6c008820106de05040a182530922042c083863f01e2490cb2e807880530b4c1554027802204e40128fa300fa05040a188f30cad0096012805b0386402a012c02705b600941448feb039206f402e4027804a0a247f58271031201f400884bd280604f40998056804b062403e801100a20094b5d80270052018425e82a928064f6c785813d01ca015a030c2db00bb0044a1e8f7680a3014402dc011027101460e280512069014e94b91910d16097a028c1bd20563ddc16d8059024202143e19257002206041a8837d06f23fac47082370cd619a489084ad21f5013612184bc807704fc0a0803f09660b9401d80db009a0ef43718910809b0b6c0a0803b003204fc06d80bb03f600fc172825b009a17c429686430c96194437080dd070a1e6a026c141125a00fa01dc13f028200ec078800d015201447158817009a03cc1358141096602a4024405182020502026c00d02821e6c01f40498e924a5445d403f855a12cc2d4401f800e20c200ec0cb1555005637b83d0801f0c346c84003802a092c1888051083a000c00a800f106209c47a081b312610056001800f003a12e4001801d0136014401f801f090a09c416d8049009a014c95f96fb255209b4133844d25ca0d3c00a891080a7000c00e8053007e016c15b890c80b7000c169801f00a200fc418874904e20b6c00e804901360134029930f07ca121412580f70e52016ca68979700ba0834a4096f5002a4de4038405da1e2082413691672fc5014e01f8051000609c400e82d3003e012404d804d036620c46e99711083e03dc3a4805306ce016c2268247233d016e08d86ef1d2e0c22029c2d30e92107c07b80511062000c02996d700fe1bbc184404d85b607dc15c836b069a4ae44078d2312210126001801d1cc9007e00e8271000654040a08dd3028613a41388eb7101e244200ec27100a2007413882d3095a012416d800300a2092c418805b0e924ecc00f804d021205a493393572756499407183730b360d3417380ed02b6055c276835700fe0742026c04d00b9007e1388049000654040a09357003e5abc15b863880bb2464147401f8006007c69a405b84e20b6c0018e3b06b2016c02e80dc80b7028413880cd05b638ec02882d310620124351859f0006060403098051d2e01ecc0e405381ee0f5405e404980a6012413886730d5a1a3c94f838b095a000c40b805b0db6050c17d84c905a6000c028803f01ee20c47078119069a048c184405b84e2205c05080030285014e35e867304e212b4356929f09de0b4c347936b03a6092c27780e50e720b9a024c67304e20b4c25684ef269e4dac82e80e5009900fe1388051003b0f9c00e401f8df204ba00ec27100a20c04001801d007e000c007801f00a209c47a08049275e4a7c06e866f0ce64bbcbec96d1284a224cb7d830d2d450126001800f04e212e49878299090a374c0728208807f3bb414b828904fa4384840838b213d007613880510602000c007809f020a007419e8aa3009200fc86240498006003c00f8aaf00a2290c1388f4105a6) (q (ReplayFast.packedGroup 6 0xc00b82b7005e001c02b801d078240340008003005e3c8c00b82b7000e015c01d845901264d3c53a86a7064e398c7308f9715260284161826e802f0ab4002c2d30055000e000802f000a18140078001005e001401c804911921ee4a00800300be124c46387b7104e2314435803700ae011401f8989007a0dfc109876f04b22a5c47580170d961b143608a7d086a00cc557852107360e1c010873507c606246d480c1086e425c551403382ce065c28e92170d4a18f200bc001005e001401c804911921ee4a00800300be227c4628859007e130c0f188eb1bc2005c37e80330162197c90b884d24421ea428f84808093000401c8897154501160008039005e001402280c906fd01160008039008a1cec5514045801e000412c803f13120b4c1348039005e00dc02b804504aa10cc0028aaf0bfa130c3c688c5118e232442c87db0f6e1ee428c80030926164c02483a70e1a24145514049800200bc00285fd0d7a0364af68de10a6244fa022c001007e0c8c4c4403f800200bc01b8057007200142b087390b561814261878d007e231446580f50fb61ffc28d8de9155e295c16d836d025100fe000802f10ca001201ec001005e032a01bc00f006d00ee000820e807300bc01c805707a645da01cc00f08aa00de16283648063003c1d2402f800210740ae402d801e0c12015c00102b900a601c8238804f0b4c059401b80365a2a012c2db0c3d008e12c854c80430b8c2134015802a0d449f789410dce001c0c08020802b4fbc66f8605002a0a9c661401586a2018a007c00105ea175401182e70d7a067c07b80150572235c47781e5001e0ce420f896a80470bd48c3401580020bd43d74013856e2202008c42b15fd003e39c894c801b000416485211d35002e05180970045000e2618874800300040ee800b0006000400980150cda053409b813b0689002e000802c8007000400680a91d89000600780150052000405488b1005d00060088139001e00a4012802700260be400680150d7a000400588b123d247ac9248ec1205e43c434086950482000c04e8ffd010e08946f8806509f220444098f3f10a60c3c444849704460e5c6f68153095e3dec3a6901f006e00ac7f6402f8286013425c4027804e1bec0124027801e003401486fb1d7a1294013402980aa0872013c013001e48b418a8205002a12a409b84090481004e008800f001606cc008802f045604e405484b30dde24ac00a86bd000200a40138459005e02740098003275609ac94a97ad06a65392009c6ef0022003c41883af001640ec0098b551692112437d8226802700a40098011001e20c4090931b031e2f3c602898301f900be377802d801a3b12013c00d007e3b2a009c00f056e00fc461800d002a002c0a08143016e205c6c8964d1d71000e32580030481003e1698323083a00540058011001e004c0a0802d02fe06b2009c015083a090400792fb05a6100405481dd05a619b4255934f0261003e1698015046a096420e86e301e6110a006c0150016004403e8141028600ec007803d0cda0034169841d046a100c19181ad04b247240bf937f005d003601e807d02820054006810d1286004c16d8011027200ec005817f009d004e0088139002a00f403e8141001a04344a1803b1261003600a807d028600ec02281c90486004c00a807d00760034357833a801b00f403e80150cda00ec0a184e3004e003437081470675009e36e83830dbd004e00a803d00fa0504007800b028602dc08f80130e92009a009c66d00160a7c009844d240600c47474027875e021c00a803b007a01140e4807d0282002c0a180b7023e003c27180c500220f8c1f382a9004e267c21f859d0535009e33686a909ee0b6c35e800105ca096c2f88049109e1eb401340498d5219b40a8852b08fe08b445586af29a20c4a022c07d0282002c0a180b7023e0044acd92790272023441783e3043100f6007803b00fa050c0a080b7002a002c008803d097a12fc03984e924f2047c02b808d105e086407f83de807b01f40a1801504860b4c25c822f03b9003e03e8143002a003c02282d3048600f2022c143097a12fc680922d0cee053a007c01102720054336807d0286050405b800b001e00ecb00833a807701f400a800b002200b416981b2805b05040a180b7001609ec47982ad005a107411a8323037e096493c8035097e142c01786e2805b002c00881b2802b0054016803b0df2411200ac04900b600540e2803b0df23ea200ac015008a00ea024c01500b600b40a1814111e6098c37c803b802a050c0a0802d206a3af402d81c503963e8c4798f76802b005405484ab004a4ecc01d402d805a005600a83ec805b129c012803b0966129c012802d008b1be4761402d896605040a180b70016003c25380250df212cc0a18141095a129c0e4812120423ffc8188083005a09f40328f7d010a23cc3e080531f5100ee37c90588017002c20e82010742002c20e8749034213ca005c1a10076002c12d82012bc900ee15c83648017002c00883f7030207b402b803b001a0adc1f1894f033a3dca01dc1a10f35002e0f682b903ee00ec00c800b069201140a180f1001a10c4024879b089e45a41b891ad2a6226349ac9521119d012601d800b003201140a180f1086200341a481ed057207dc2f385ed0182113c3cd40458076006418884b3008a) (ReplayFast.packedGroup 5 0x77c2d881bb00b201cc036800905a609d4823400b837600cc169800b001a008a005c075002a00cc16980170dfe000c02381bb07ae004c0118727001600640b98349004a013c01786e30075002e29082c9012e028c0b8800b0042020427b800e804312640d78020804701d400b8013244a000c01986412f1e1ba40ef85b105a6411a009c075008e0054215803305a6005c0018013056e008c0ef85b1228500560198017008e00541648295056e005c5eb86ff0c8e012c3748381122100ee038827f039900ce3a48016802b567400a401780060024016817d05a61b9c00b802994ca08d200bc075008e10ac00181df0b620b4c0dd931d2c8201a40969241247e019c00c813107ae00bc04280330956516403289df08810056373940f085e0adc0c3400991ae01d42a940038006011c227804906d6104c0fb81bb002a00b420e81b502a6002400b8251050d005e1a886e7008e018c6e44009801200560238003082600b400a4003808e0dac00181bb083a58740a993bd069a07dc03d800904a2005c6da4009808e104c01884af09660d341ca84ef0c4e49240ee4003805a000c023844f22d6000c1388047069a161c2278413012a0024216845d009a010a004c04708261b8c7b580791e31000e023834d0b0e06ec1b5805900de113c02480510082000c47282d30012011c20980770056037a004c04708261b8c82290211fde3c642d8803b0051000e0048047069a000c7c3807a8007011c2098095009a000a02fc73900bd011e023918700bd011e0be801d0f36011c1cc808919ae0e7441287eb22e2225c65a4089ace601340238ccb05b61e6c04483ad118a225c656408980be16ac29e4047883a017c3cd87391aa100be11d8244801f132c017400d801e0032001c0470005000600080a48087010c0014085800245fa041c00103c501fe10b800280fb043c001407b8002046203cc001042901d608e800280e700042af407182de000a037c0012cfd01ae000818280cf0004b194065824a000a030c0011cb1017e000898880bb000407b405b8002251202cc0010d7d0156bcd800280a70004b83405180025b2a027c0012d29013679680028093003cb2540458002003ca2d403f801e165a01ec001015900ee0678002807300040774033800203a2017c00f0be100ae19c8002803b0d0400140178a1e000a002c32d0007000401780cb000200bc001800700ae00142d88017056e00b45614005801e0c14000802f019600040018017056e2b0c017800700ae0014015870d03d60072015c0010006005c15b802f000e015c01d803300560eac00e40338002000c00b82b7000e4acc15d402b8002))) (q (q (ReplayFast.packedGroup 3 0xf5c2158003002a0b4c01680a300160d640dd801b250e5f5c1a4817b007e38a41c48499094a12ac86780830e8e277c000400380ea00541698003005a0034023800b002600441eb838d1fea0ffc1a5823b1b760a74141802b000a477c1898b5a801b000c0dd800f05b60034004400f8376014c001800f001259041698028801f003c00ac0030011004e03a80470006077c2d8800b06b20052007c075008e003c00181df0b62002c1ac82d30026005619881651f31004e0dd80530006011c00596410856004c020888f0696009c3a34013800606ec029964105a600f403683bb0d2a01d400181df0b62411a007c0750006) (ReplayFast.packedGroup 2 0x11c001874908260e4c02e400380020b4c0044001800606ec002800103ae00c40308054800b00c4023844f069a039c000800303ae06dc02a8035007201148fb929300d5000e03a8003000206ec00282d3083a0c8c0ef805b0b6201fa002c0090007011c1b8805500030004001802d03760602000c047001a)) (q (ReplayFast.packedGroup 1 0x1f400240018006000402b400380620b4c3a4808700060ed402f4005800201d4001801d006e2b52001c001003e0b4c00080070062015a000c00105a6) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39461 : (runProg 6 (evenMask 217) (s39461,get4 s39461 0) p39461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h39 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R (R Z7419 u16 16) u55 55) u80 80),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4534,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),Z5401,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6444,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z162,Z3737,(R Z7518 u55 55),Z162⟩,⟨Z997,Z4806,Z997,Z997⟩,⟨(R Z1736 u36 36),Z5579,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2575,(R Z6690 u55 55),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z316 39),Z4030,(R (R Z7765 u55 55) u64 64),(R u39 Z316 39)⟩,⟨Z1160,Z4960,Z1160,Z1160⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),(R Z6000 u104 104),(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u113 Z2927 113),(R Z6878 u55 55),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4288,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,Z5238,Z1351,Z1351⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨Z3198,(R (R Z7199 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R (R Z7448 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5438,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6540 u104 104),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u100 Z182 100),Z3830,Z7586,(R u100 Z182 100)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨(R u100 Z1846 100),Z5632,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2626,Z6753,Z2626,Z2626⟩⟩,⟨⟨Z353,Z4078,(R Z7805 u104 104),Z353⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4991 u91 91),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2110 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z539,Z4334,Z539,Z539⟩,⟨Z1380,Z5278,Z1380,Z1380⟩,⟨Z2243,(R (R Z6294 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7298 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z65 65)⟩,⟨Z923,(R Z4739 u91 91),Z923,Z923⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7688,(R u65 Z239 65)⟩,⟨(R u29 Z1057 29),Z4884,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R Z5688 u91 91),Z1871,Z1871⟩,⟨(R u56 Z2737 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4195,(R Z7828 u55 55),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5042,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2159,(R Z6086 u55 55),Z2159,Z2159⟩,⟨(R u63 Z3012 63),(R (R Z7077 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z569,Z4401,Z569,Z569⟩,⟨(R u60 Z1423 60),Z5321,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u100 Z2277 100),(R (R Z6332 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,(R (R (R Z7483 u16 16) u55 55) u80 80),(R u1 Z102 1)⟩,⟨Z968,Z4782,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5527 u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6630,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z3994,(R Z7719 u55 55),Z285⟩,⟨Z1128,Z4937,Z1128,Z1128⟩,⟨Z1957,Z5802,Z1957,Z1957⟩,⟨(R Z2783 u120 120),Z6815,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4235,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1329,Z5211,Z1329,Z1329⟩,⟨Z2189,(R Z6154 u55 55),Z2189,Z2189⟩,⟨(R u60 Z3068 60),(R Z7168 u55 55),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z600,(R Z4471 u91 91),Z600,Z600⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5352 u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R Z7393 u55 55),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7435 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4547,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),Z5418,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z6504 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z166 u36 36),Z3756,Z7552,(R Z166 u36 36)⟩,⟨(R u24 Z1001 24),(R Z4814 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1752 100),(R Z5592 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2590 49),Z6704,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z4043,(R Z7774 u104 104),Z329⟩,⟨Z1190,(R Z4967 u91 91),Z1190,Z1190⟩,⟨(R u39 Z2034 39),Z6012,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2939 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z512,Z4295,Z512,Z512⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2230,(R Z6220 u55 55),Z2230,Z2230⟩,⟨Z3208,Z7243,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5447 u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2467,Z6550,Z2467,Z2467⟩⟩,⟨⟨(R u100 Z186 100),Z3860,(R (R Z7608 u55 55) u104 104),(R u100 Z186 100)⟩,⟨Z1030,(R Z4844 u91 91),Z1030,Z1030⟩,⟨(R u100 Z1853 100),Z5641,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2664 100),(R (R Z6764 u16 16) u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u24 Z359 24),Z4094,(R (R Z7811 u64 64) u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),(R Z5000 u91 91),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R Z7009 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z547,Z4350,Z547,Z547⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨Z2249,(R (R Z6306 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3319,(R (R Z7302 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R Z7471 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z930,Z4745,Z930,Z930⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5494,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6604 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3884,(R Z7706 u104 104),(R u14 Z255 14)⟩,⟨(R u93 Z1082 93),Z4896,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z5700 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4203,(R Z7833 u55 55),(R u1 Z421 1)⟩,⟨(R u93 Z1286 93),Z5194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6096,Z2171,Z2171⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4414,Z579,Z579⟩,⟨Z1427,(R Z5328 u91 91),Z1427,Z1427⟩,⟨(R u100 Z2286 100),(R (R Z6340 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3357,(R Z7366 u55 55),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R Z984 u91 91),(R Z4787 u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4003 u91 91),Z7724,(R Z294 u78 78)⟩,⟨Z1140,Z4941,Z1140,Z1140⟩,⟨Z1969,Z5845,Z1969,Z1969⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6832,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4248,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1336,Z5217,Z1336,Z1336⟩,⟨Z2199,Z6172,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7180 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,(R Z4491 u91 91),Z611,Z611⟩,⟨(R Z1465 u124 124),(R Z5358 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2323 109),Z6408,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R Z7402 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7439 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z767,Z4599,Z767,Z767⟩,⟨(R u93 Z1498 93),Z5425,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R Z6518 u55 55),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3762,(R Z7556 u64 64),(R u100 Z174 100)⟩,⟨Z1005,Z4821,Z1005,Z1005⟩,⟨Z1763,Z5601,Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4058,Z7794,Z340⟩,⟨(R Z1195 u88 88),Z4973,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2044 56),Z6020,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2950 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z520,Z4313,Z520,Z520⟩,⟨Z1359,(R Z5252 u91 91),Z1359,Z1359⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7266 u104 104),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7456 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z894,Z4702,Z894,Z894⟩,⟨(R u93 Z1531 93),Z5455,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6560,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7614 u55 55),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z4853,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1860 100),(R Z5657 u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),(R Z6771 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z4103,(R Z7815 u104 104),Z366⟩,⟨(R u24 Z1213 24),Z5007,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨Z2997,(R Z7021 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z560,Z4370,Z560,Z560⟩,⟨Z1414,Z5301,Z1414,Z1414⟩,⟨(R u60 Z2258 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,Z7318,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R (R (R Z7475 u16 16) u55 55) u80 80),Z88⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5510,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R Z6612 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3974,(R Z7710 u104 104),(R u14 Z262 14)⟩,⟨(R u24 Z1096 24),Z4924,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1936,Z5723,Z1936,Z1936⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),Z4211,Z7840,(R u65 Z441 65)⟩,⟨Z1307,Z5199,Z1307,Z1307⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R u60 Z3054 60),Z7126,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4436,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),Z5335,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z6358,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R Z7372 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7495,(R u65 Z126 65)⟩,⟨Z989,Z4793,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5553,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4013,Z7730,(R Z298 u78 78)⟩,⟨(R Z1144 u88 88),Z4947,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z5970 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6840 u104 104),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z489,Z4262,Z489,Z489⟩,⟨Z1343,Z5224,Z1343,Z1343⟩,⟨(R Z2210 u47 47),Z6182,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7189 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z615,(R Z4506 u91 91),Z615,Z615⟩,⟨(R u29 Z1477 29),Z5368,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z6418 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (R (R Z7407 u16 16) u55 55) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z6532 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z178,Z3773,(R Z7580 u104 104),Z178⟩,⟨Z1009,Z4829,Z1009,Z1009⟩,⟨(R u100 Z1799 100),Z5618,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),Z6734,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4066,(R Z7800 u104 104),(R Z349 u103 103)⟩,⟨(R Z1199 u88 88),Z4980,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u60 Z2962 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z529,(R Z4322 u91 91),Z529,Z529⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨Z2239,(R Z6262 u104 104),Z2239,Z2239⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7275,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z908,Z4735,Z908,Z908⟩,⟨(R u29 Z1554 29),Z5462,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6578,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7621,(R u65 Z226 65)⟩,⟨Z1042,Z4870,Z1042,Z1042⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5674 u91 91),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2726 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4190,Z7821,(R (R Z400 u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5027,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7068 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z564 u91 91),Z4379,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1418,(R Z5315 u91 91),Z1418,Z1418⟩,⟨(R u100 Z2270 100),(R (R Z6324 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3335,(R Z7345 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R (R Z7479 u16 16) u55 55) u80 80),(R u1 Z92 1)⟩,⟨Z953,Z4775,Z953,Z953⟩,⟨Z1639,(R Z5521 u91 91),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R Z6620 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3986,(R Z7714 u55 55),Z270⟩,⟨(R u24 Z1107 24),Z4930,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1945,Z5738,Z1945,Z1945⟩,⟨Z2779,(R Z6810 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z455,Z4227,(R (R Z7851 u55 55) u64 64),Z455⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨Z2185,Z6134,Z2185,Z2185⟩,⟨(R u60 Z3061 60),Z7152,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z593,Z4452,Z593,Z593⟩,⟨Z1451,Z5343,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6374,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3408,Z7377,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z7499,(R u65 Z130 65)⟩,⟨Z993,Z4800,Z993,Z993⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z6674 u55 55),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4023,(R (R Z7744 u55 55) u104 104),(R u39 Z309 39)⟩,⟨Z1148,(R Z4954 u91 91),Z1148,Z1148⟩,⟨(R u39 Z1984 39),Z5980,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6862 u64 64) u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z501,Z4277,Z501,Z501⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R Z2215 u47 47),Z6198,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7195 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5385,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z6434 u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3462,(R (R Z7412 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R (R Z7420 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4535,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),Z5403,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z163 u36 36),Z3738,Z7520,(R Z163 u36 36)⟩,⟨Z998,Z4807,Z998,Z998⟩,⟨(R u100 Z1749 100),(R Z5587 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2578 49),(R Z6692 u55 55),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4031,(R Z7768 u64 64),(R u39 Z320 39)⟩,⟨(R Z1174 u55 55),Z4961,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6002,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u113 Z2928 113),(R Z6879 u55 55),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,Z4289,Z509,Z509⟩,⟨Z1352,Z5240,Z1352,Z1352⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨Z3201,(R (R Z7200 u16 16) u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R (R Z7449 u16 16) u55 55) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4655,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6544,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u100 Z183 100),Z3854,Z7588,(R u100 Z183 100)⟩,⟨Z1024,(R Z4838 u91 91),Z1024,Z1024⟩,⟨(R u100 Z1847 100),Z5633,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,(R Z6756 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z354,Z4079,(R Z7806 u104 104),Z354⟩,⟨(R u24 Z1206 24),(R Z4993 u91 91),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2115 109),Z6046,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6956,Z2990,Z2990⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨Z1381,Z5279,Z1381,Z1381⟩,⟨(R u60 Z2245 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R Z7468 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z924,Z4740,Z924,Z924⟩,⟨(R u29 Z1565 29),Z5488,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3881,(R Z7693 u55 55),Z244⟩,⟨(R u93 Z1070 93),Z4887,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5691 u91 91),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2743,(R (R Z6788 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4196,(R (R Z7829 u55 55) u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1222 24),Z5045,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2161,(R Z6088 u55 55),Z2161,Z2161⟩,⟨(R u63 Z3018 63),(R (R (R Z7078 u16 16) u55 55) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z573,Z4402,Z573,Z573⟩,⟨Z1424,Z5322,Z1424,Z1424⟩,⟨(R u100 Z2279 100),(R (R (R Z6334 u16 16) u55 55) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3352,(R Z7354 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R (R (R Z7484 u16 16) u55 55) u80 80),(R u1 Z103 1)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5530 u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6632,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3996,Z7720,Z286⟩,⟨Z1131,Z4938,Z1131,Z1131⟩,⟨Z1960,Z5809,Z1960,Z1960⟩,⟨(R Z2784 u120 120),Z6816,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z471 14),Z4236,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨Z2191,(R Z6156 u55 55),Z2191,Z2191⟩,⟨(R u60 Z3072 60),(R Z7172 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z601,(R Z4478 u91 91),Z601,Z601⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5354 u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2320 109),(R Z6386 u55 55),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z7395,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4594,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1495 93),(R Z5419 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6508,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z167 u36 36),Z3758,(R Z7553 u55 55),(R Z167 u36 36)⟩,⟨(R u24 Z1002 24),Z4815,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1753 100),(R Z5593 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z4044,Z7776,Z331⟩,⟨Z1191,Z4968,Z1191,Z1191⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6014 u55 55),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2942,(R Z6909 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z515,Z4296,Z515,Z515⟩,⟨Z1356,(R Z5247 u91 91),Z1356,Z1356⟩,⟨Z2231,Z6224,Z2231,Z2231⟩,⟨Z3209,(R Z7244 u55 55),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5448 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6552,Z2473,Z2473⟩⟩,⟨⟨(R u100 Z187 100),Z3861,(R (R Z7611 u64 64) u104 104),(R u100 Z187 100)⟩,⟨Z1031,(R Z4847 u91 91),Z1031,Z1031⟩,⟨(R u100 Z1854 100),Z5645,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2670 100),Z6766,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z360,Z4095,(R (R Z7812 u55 55) u104 104),Z360⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5003,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2128 109),Z6058,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2994 u124 124),(R (R Z7012 u55 55) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z551,Z4351,Z551,Z551⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨(R u60 Z2252 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,(R (R (R Z7303 u16 16) u55 55) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R (R Z7472 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z931,Z4746,Z931,Z931⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5497,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6606 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3885,(R Z7707 u104 104),(R u14 Z256 14)⟩,⟨(R u93 Z1083 93),Z4921,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5718,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4206 u91 91),(R Z7836 u64 64),(R Z429 u13 13)⟩,⟨(R u93 Z1287 93),Z5195,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z6102,Z2176,Z2176⟩,⟨(R (R Z3049 u91 91) u124 124),Z7082,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z580,Z4415,Z580,Z580⟩,⟨(R u60 Z1428 60),Z5329,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2291 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3359,Z7367,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z985,Z4788,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4005,(R Z7726 u64 64),(R Z295 u78 78)⟩,⟨Z1141,Z4943,Z1141,Z1141⟩,⟨(R Z1971 u104 104),Z5855,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6834,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z4254,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1337,Z5220,Z1337,Z1337⟩,⟨Z2203,(R (R Z6174 u16 16) u80 80),Z2203,Z2203⟩,⟨(R (R u60 Z3077 60) u64 64),Z7181,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4492 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5361 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R (R Z7440 u16 16) u55 55) u80 80),(R u65 Z25 65)⟩,⟨Z768,Z4600,Z768,Z768⟩,⟨(R u93 Z1499 93),Z5426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R Z6520 u55 55),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z175,Z3763,(R Z7562 u55 55),Z175⟩,⟨(R u24 Z1006 24),Z4824,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1765,Z5602,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6729,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z4060,(R Z7797 u104 104),Z343⟩,⟨(R Z1196 u88 88),Z4974,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,Z6024,Z2045,Z2045⟩,⟨(R u60 Z2958 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z521,Z4314,Z521,Z521⟩,⟨Z1362,(R Z5253 u91 91),Z1362,Z1362⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7270 u104 104),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7459 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z904,Z4703,Z904,Z904⟩,⟨(R u93 Z1533 93),Z5457,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6564,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,Z7618,(R u1 Z201 1)⟩,⟨(R Z1038 u88 88),Z4854,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1864 100),(R Z5658 u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2714 113),Z6772,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4104,(R (R Z7816 u64 64) u104 104),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5010,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R Z2998 u124 124),Z7028,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4374 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1415,Z5305,Z1415,Z1415⟩,⟨(R u60 Z2261 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R (R Z7476 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨(R (R Z1604 u91 91) u127 127),Z5512,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2516 113),(R (R Z6614 u55 55) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3975,(R (R Z7711 u64 64) u104 104),Z263⟩,⟨(R u24 Z1098 24),(R Z4925 u91 91),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨Z2770,Z6804,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4218,(R Z7843 u55 55),(R u65 Z446 65)⟩,⟨Z1311,Z5201,Z1311,Z1311⟩,⟨Z2182,Z6118,Z2182,Z2182⟩,⟨(R u60 Z3055 60),(R Z7145 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z589,Z4442,Z589,Z589⟩,⟨(R u60 Z1432 60),Z5338,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6362,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3373,(R (R Z7373 u55 55) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7496,(R u65 Z127 65)⟩,⟨(R u24 Z990 24),Z4794,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6666,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4014,(R Z7732 u64 64),(R Z299 u78 78)⟩,⟨(R Z1145 u88 88),Z4950,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6856 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R Z4265 u91 91),Z495,Z495⟩,⟨Z1344,Z5226,Z1344,Z1344⟩,⟨(R Z2211 u47 47),Z6190,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4507 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5371,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3456,(R (R Z7408 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4614,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5434,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6534,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z179,Z3823,Z7582,Z179⟩,⟨Z1017,Z4831,Z1017,Z1017⟩,⟨(R u100 Z1800 100),Z5619,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),Z6735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4070,(R Z7801 u104 104),(R Z350 u103 103)⟩,⟨(R u24 Z1202 24),Z4982,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,(R (R (R Z6942 u16 16) u55 55) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z531,Z4325,Z531,Z531⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨Z2240,Z6270,Z2240,Z2240⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7284,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R (R (R Z7464 u16 16) u55 55) u80 80) u104 104),(R u65 Z62 65)⟩,⟨Z920,Z4736,Z920,Z920⟩,⟨(R u29 Z1555 29),Z5474,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6580,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7627 u55 55),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4871,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1868 100),(R Z5675 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,(R (R Z6782 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4191,(R Z7823 u55 55),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1218 24),Z5036,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7071 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,Z4386,Z565,Z565⟩,⟨Z1419,Z5316,Z1419,Z1419⟩,⟨Z2272,(R (R Z6326 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3337,Z7346,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7480 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z954,Z4777,Z954,Z954⟩,⟨Z1645,(R Z5523 u91 91),Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z6622 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3987,Z7715,Z276⟩,⟨(R u24 Z1108 24),Z4931,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1946,Z5741,Z1946,Z1946⟩,⟨Z2780,Z6811,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4230,(R Z7852 u64 64),Z459⟩,⟨Z1323,Z5208,Z1323,Z1323⟩,⟨Z2186,(R Z6138 u104 104),Z2186,Z2186⟩,⟨(R u60 Z3062 60),(R Z7154 u55 55),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z594,Z4462,Z594,Z594⟩,⟨Z1453,Z5345,Z1453,Z1453⟩,⟨(R u109 Z2316 109),Z6378,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3410,(R Z7379 u55 55),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z139,Z3729,(R Z7500 u64 64),Z139⟩,⟨(R u24 Z994 24),(R Z4801 u91 91),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨(R u113 Z2556 113),(R Z6676 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4024,(R Z7745 u104 104),(R u39 Z310 39)⟩,⟨(R u24 Z1149 24),Z4955,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),Z5986,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6863,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z505,Z4278,Z505,Z505⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨Z2219,(R Z6202 u104 104),Z2219,Z2219⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7196 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5388,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6436 u55 55),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3463,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7421 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4536,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1492 93),Z5406,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6498,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z164 u36 36),Z3739,Z7522,(R Z164 u36 36)⟩,⟨Z999,Z4808,Z999,Z999⟩,⟨(R u100 Z1750 100),(R Z5589 u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2579 49),(R Z6696 u55 55),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z321,Z4032,(R Z7769 u104 104),Z321⟩,⟨Z1186,Z4964,Z1186,Z1186⟩,⟨(R u39 Z2032 39),Z6006,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),(R Z6883 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4292,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨Z2225,Z6216,Z2225,Z2225⟩,⟨Z3206,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R (R Z7450 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5443 u91 91),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6546,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z184,Z3858,Z7591,Z184⟩,⟨Z1025,(R Z4840 u91 91),Z1025,Z1025⟩,⟨(R u100 Z1848 100),Z5636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6757,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4087,(R (R Z7807 u64 64) u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1207 24),(R Z4996 u91 91),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2116 109),Z6048,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩,⟨⟨Z543,Z4342,Z543,Z543⟩,⟨Z1382,Z5280,Z1382,Z1382⟩,⟨Z2246,(R (R Z6298 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3317,(R (R Z7300 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7469 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z926,Z4742,Z926,Z926⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5489,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3882,(R Z7701 u55 55),Z247⟩,⟨(R u93 Z1076 93),Z4889,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5693 u91 91),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2746 56),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z406,Z4198,Z7830,Z406⟩,⟨Z1254,Z5049,Z1254,Z1254⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7079 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4403,Z574,Z574⟩,⟨Z1425,Z5325,Z1425,Z1425⟩,⟨Z2281,(R (R (R Z6336 u16 16) u55 55) u80 80),Z2281,Z2281⟩,⟨Z3353,(R Z7362 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z972,Z4785,Z972,Z972⟩,⟨(R (R Z1658 u80 80) u88 88),Z5533,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6636,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3998,Z7721,Z289⟩,⟨Z1138,Z4939,Z1138,Z1138⟩,⟨Z1967,Z5838,Z1967,Z1967⟩,⟨Z2785,(R Z6817 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z472 14),Z4246,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1333,Z5215,Z1333,Z1333⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z605,(R Z4486 u91 91),Z605,Z605⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5356 u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2321 109),Z6394,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R (R Z7398 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7437 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4595,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6512,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z172,Z3759,Z7554,Z172⟩,⟨Z1003,Z4819,Z1003,Z1003⟩,⟨(R u100 Z1754 100),(R Z5596 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2602 113),(R Z6710 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z4054,Z7779,Z332⟩,⟨Z1193,Z4970,Z1193,Z1193⟩,⟨(R u39 Z2039 39),(R Z6016 u55 55),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2946,Z6912,Z2946,Z2946⟩⟩,⟨⟨Z518,Z4306,Z518,Z518⟩,⟨Z1357,(R Z5249 u91 91),Z1357,Z1357⟩,⟨Z2232,Z6228,Z2232,Z2232⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7245,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7454 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5449 u91 91),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R Z6554 u55 55),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z188,Z3863,Z7612,Z188⟩,⟨Z1035,Z4850,Z1035,Z1035⟩,⟨(R u100 Z1858 100),(R Z5654 u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6768,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4096,(R (R Z7813 u55 55) u104 104),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5005,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2133,Z6060,Z2133,Z2133⟩,⟨(R Z2995 u124 124),(R (R Z7015 u64 64) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z556,Z4352,Z556,Z556⟩,⟨Z1386,Z5296,Z1386,Z1386⟩,⟨(R u60 Z2254 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3323,(R (R Z7305 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z932,Z4749,Z932,Z932⟩,⟨(R u93 Z1581 93),Z5501,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6608 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3886,(R (R Z7708 u55 55) u104 104),(R u14 Z258 14)⟩,⟨Z1091,Z4922,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5719,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z6799,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4207 u91 91),(R Z7838 u55 55),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),(R Z5196 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6106,Z2177,Z2177⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7120 u104 104),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z581,(R Z4422 u91 91),Z581,Z581⟩,⟨(R u60 Z1429 60),Z5331,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3366,(R Z7370 u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7490,(R u65 Z118 65)⟩,⟨(R Z986 u91 91),Z4790,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5540,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6658 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z4006,(R Z7728 u55 55),Z296⟩,⟨(R Z1142 u88 88),Z4945,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z5954,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6835 u55 55),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z483,Z4256,Z483,Z483⟩,⟨Z1341,Z5222,Z1341,Z1341⟩,⟨Z2204,(R (R Z6176 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),Z7183,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4495 u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),Z5364,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R Z7405 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R (R Z7441 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4602,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3764,(R Z7565 u64 64),(R u100 Z176 100)⟩,⟨(R u24 Z1007 24),(R Z4826 u91 91),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u39 Z1783 39),Z5603,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2612 113),Z6732,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z4062,(R Z7798 u104 104),Z347⟩,⟨(R Z1197 u88 88),Z4977,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2046 56),(R Z6026 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2959 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨Z1365,(R Z5256 u91 91),Z1365,Z1365⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R (R Z7271 u64 64) u104 104),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z906,Z4704,Z906,Z906⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z218 u13 13),Z3874,(R Z7619 u55 55),(R Z218 u13 13)⟩,⟨(R Z1040 u88 88),Z4857,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5661 u91 91),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2719 113),Z6774,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4114,Z7818,(R u24 Z372 24)⟩,⟨(R u24 Z1215 24),Z5023,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2150,(R Z6070 u104 104),Z2150,Z2150⟩,⟨Z2999,(R Z7036 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z562 u91 91),(R Z4375 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1416,Z5313,Z1416,Z1416⟩,⟨(R Z2264 u36 36),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3331,(R Z7328 u55 55),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R (R Z7477 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z941,(R Z4772 u91 91),Z941,Z941⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z6616 u55 55) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3982,Z7712,(R u14 Z264 14)⟩,⟨(R u24 Z1099 24),Z4926,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1940,Z5733,Z1940,Z1940⟩,⟨Z2777,(R Z6805 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z4219,(R (R Z7845 u55 55) u64 64),(R u65 Z447 65)⟩,⟨Z1317,Z5202,Z1317,Z1317⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨(R u60 Z3056 60),(R (R Z7148 u55 55) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4449,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1433 60),(R Z5340 u91 91),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7375 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7497 u55 55),(R u65 Z128 65)⟩,⟨Z991,Z4797,Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5557,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z4016,Z7738,Z300⟩,⟨Z1146,Z4952,Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z5976,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2852 56),(R (R Z6859 u55 55) u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z499,(R Z4266 u91 91),Z499,Z499⟩,⟨Z1345,Z5228,Z1345,Z1345⟩,⟨(R Z2212 u47 47),Z6194,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3158,(R (R Z7193 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u80 80),Z4518,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1484 93),Z5383,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R (R Z7409 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R (R Z7446 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z776,Z4615,Z776,Z776⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩⟩,⟨⟨(R u100 Z180 100),Z3827,Z7583,(R u100 Z180 100)⟩,⟨Z1018,Z4832,Z1018,Z1018⟩,⟨(R u100 Z1801 100),Z5620,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2616 113),Z6748,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4074 u91 91),(R Z7803 u104 104),(R Z351 u103 103)⟩,⟨(R u24 Z1203 24),Z4986,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2089 45),Z6036,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2978,(R (R Z6943 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z534,Z4326,Z534,Z534⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7291 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z63 65)⟩,⟨Z921,Z4737,Z921,Z921⟩,⟨(R u29 Z1556 29),Z5475,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z6586 u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7628 u55 55),(R u65 Z232 65)⟩,⟨(R u29 Z1050 29),Z4874,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5678 u91 91),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2734,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4192,Z7824,(R (R Z402 u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5037,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2157,Z6082,Z2157,Z2157⟩,⟨(R u60 Z3007 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z567,Z4394,Z567,Z567⟩,⟨(R u60 Z1420 60),Z5318,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u100 Z2273 100),(R (R Z6328 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R (R Z7481 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z959,Z4778,Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5525 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,(R Z6624 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z277,Z3988,Z7716,Z277⟩,⟨(R u24 Z1111 24),Z4932,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z5745,Z1948,Z1948⟩,⟨(R Z2781 u120 120),Z6813,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z460 14),Z4231,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨Z2187,Z6142,Z2187,Z2187⟩,⟨(R u60 Z3066 60),(R Z7159 u55 55),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z595,(R Z4469 u91 91),Z595,Z595⟩,⟨Z1456,Z5347,Z1456,Z1456⟩,⟨(R u109 Z2317 109),Z6380,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7516,Z141⟩,⟨(R u24 Z995 24),Z4802,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1734 u36 36),Z5572,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2557 113),Z6680,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4027,(R (R Z7747 u64 64) u104 104),Z314⟩,⟨(R u24 Z1151 24),Z4957,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5990,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z6871,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4280,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,(R Z5235 u91 91),Z1349,Z1349⟩,⟨Z2221,(R Z6204 u104 104),Z2221,Z2221⟩,⟨(R Z3183 u61 61),(R (R Z7197 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4529,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1488 93),Z5397,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,(R (R Z7417 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z724,Z4546,Z724,Z724⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6502 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z165 u36 36),Z3741,Z7546,(R Z165 u36 36)⟩,⟨(R u24 Z1000 24),Z4811,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1751 100),(R Z5591 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2589 49),(R (R Z6698 u55 55) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z4042,(R (R Z7772 u55 55) u104 104),Z328⟩,⟨Z1187,Z4966,Z1187,Z1187⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6008,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2934 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4294,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨Z2229,(R Z6218 u55 55),Z2229,Z2229⟩,⟨Z3207,Z7241,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R (R Z7451 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5445 u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6548,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u100 Z185 100),Z3859,(R Z7606 u104 104),(R u100 Z185 100)⟩,⟨Z1029,(R Z4843 u91 91),Z1029,Z1029⟩,⟨(R u100 Z1852 100),Z5638,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6759,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z357,Z4088,(R (R Z7808 u55 55) u104 104),Z357⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4997 u91 91),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2121 109),Z6050,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6990,Z2992,Z2992⟩⟩,⟨⟨Z545,Z4349,Z545,Z545⟩,⟨Z1383,Z5283,Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,(R (R Z7301 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R (R Z7470 u16 16) u55 55) u80 80),(R u65 Z68 65)⟩,⟨Z927,Z4744,Z927,Z927⟩,⟨(R u29 Z1567 29),Z5492,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z6602 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3883,(R Z7705 u104 104),(R u14 Z249 14)⟩,⟨(R u93 Z1077 93),Z4892,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z5696 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4202,(R Z7832 u64 64),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z5193,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7080 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4404,Z575,Z575⟩,⟨(R u60 Z1426 60),Z5327,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u100 Z2283 100),(R (R Z6338 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3355,Z7364,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R (R Z7486 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z983 u91 91),Z4786,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z6638 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,(R Z4002 u91 91),(R Z7723 u55 55),Z292⟩,⟨Z1139,(R Z4940 u91 91),Z1139,Z1139⟩,⟨Z1968,Z5841,Z1968,Z1968⟩,⟨(R Z2786 u120 120),(R Z6831 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z475,Z4247,Z475,Z475⟩,⟨Z1335,Z5216,Z1335,Z1335⟩,⟨Z2198,Z6162,Z2198,Z2198⟩,⟨(R (R u60 Z3074 60) u64 64),Z7177,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z607,(R Z4490 u91 91),Z607,Z607⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5357 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2322 109),Z6406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R (R Z7400 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z7438 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z4596,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1497 93),Z5424,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6516,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z173,Z3760,Z7555,Z173⟩,⟨Z1004,Z4820,Z1004,Z1004⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R Z6712 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,Z4055,Z7785,Z334⟩,⟨Z1194,Z4972,Z1194,Z1194⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6018,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u60 Z2947 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z519,Z4308,Z519,Z519⟩,⟨Z1358,(R Z5251 u91 91),Z1358,Z1358⟩,⟨Z2233,(R (R Z6234 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7265 u104 104),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R Z7455 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z883,Z4687,Z883,Z883⟩,⟨(R u93 Z1530 93),(R Z5452 u91 91),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6558,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3866,Z7613,Z194⟩,⟨(R Z1036 u88 88),Z4852,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1859 100),(R Z5656 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2708 113),Z6770,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4099,(R (R (R Z7814 u55 55) u64 64) u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),Z5006,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z7017,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4362,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨Z2255,(R (R Z6314 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3325,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R (R Z7474 u16 16) u80 80),Z87⟩,⟨Z933,Z4768,Z933,Z933⟩,⟨(R u93 Z1582 93),(R Z5509 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6610 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3938,(R Z7709 u104 104),(R u14 Z261 14)⟩,⟨Z1095,Z4923,Z1095,Z1095⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R (R Z7839 u55 55) u64 64),(R u65 Z440 65)⟩,⟨(R Z1304 u91 91),Z5197,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2178,(R (R Z6110 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z7124 u55 55),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z585,Z4426,Z585,Z585⟩,⟨Z1430,Z5334,Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z6350,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3370,(R Z7371 u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,Z7494,(R u65 Z125 65)⟩,⟨(R Z988 u91 91),Z4792,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6660 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4007,(R (R Z7729 u55 55) u64 64),(R Z297 u78 78)⟩,⟨(R Z1143 u88 88),Z4946,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),Z5962,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6837,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨Z1342,(R Z5223 u91 91),Z1342,Z1342⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7188 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4496 u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),Z5366,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R (R Z7406 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R (R Z7442 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4603,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5431 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3765,(R Z7566 u64 64),(R u100 Z177 100)⟩,⟨(R u24 Z1008 24),Z4827,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1789 u36 36),Z5606,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4063,(R (R Z7799 u55 55) u104 104),(R Z348 u103 103)⟩,⟨(R Z1198 u88 88),(R Z4979 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2050 56),(R Z6028 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z2961 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z524,Z4318,Z524,Z524⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨Z2238,Z6258,Z2238,Z2238⟩,⟨Z3306,Z7272,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z907,Z4734,Z907,Z907⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7620,(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),Z4869,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5673 u91 91),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z4115,Z7820,Z380⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5024,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7064 u55 55),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z563 u91 91),Z4378,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u60 Z1417 60),Z5314,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2269,(R (R Z6322 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3333,Z7330,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z945,Z4773,Z945,Z945⟩,⟨(R (R Z1629 u16 16) u64 64),Z5516,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6618 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3983,Z7713,(R u14 Z267 14)⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨Z2778,Z6809,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z452 65),Z4226,(R Z7849 u55 55),(R u65 Z452 65)⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨(R u60 Z3060 60),(R (R Z7151 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4451,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1450,Z5341,Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R (R Z7376 u64 64) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7498,(R u65 Z129 65)⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5566,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6672 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z4022,(R Z7740 u64 64),Z308⟩,⟨(R Z1147 u88 88),Z4953,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1978 39),Z5978,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6861 u104 104),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z500,Z4270,Z500,Z500⟩,⟨Z1346,Z5229,Z1346,Z1346⟩,⟨(R Z2214 u47 47),Z6196,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6428,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R (R Z7447 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,(R Z6538 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z181,Z3829,(R Z7584 u55 55),Z181⟩,⟨Z1019,Z4833,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5623,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4075 u91 91),(R (R Z7804 u55 55) u104 104),(R Z352 u103 103)⟩,⟨(R u24 Z1204 24),Z4989,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2090 45),Z6038,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2979,(R (R Z6944 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z536,Z4327,Z536,Z536⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2242,(R Z6278 u55 55),Z2242,Z2242⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7296 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z64 65)⟩,⟨Z922,Z4738,Z922,Z922⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5476,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6588 u55 55),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7631 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1056 29),Z4883,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5687 u91 91),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u56 Z2736 56),(R (R Z6786 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4194,(R Z7827 u55 55),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5040,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2158,Z6084,Z2158,Z2158⟩,⟨(R u60 Z3009 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,Z4395,Z568,Z568⟩,⟨(R u60 Z1422 60),Z5320,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2275,(R (R Z6330 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z960,Z4779,Z960,Z960⟩,⟨(R Z1655 u80 80),(R Z5526 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3990,Z7718,Z283⟩,⟨Z1127,Z4935,Z1127,Z1127⟩,⟨Z1956,Z5800,Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z6814 u55 55),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4234,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1328,(R Z5210 u91 91),Z1328,Z1328⟩,⟨Z2188,Z6146,Z2188,Z2188⟩,⟨(R u60 Z3067 60),(R Z7167 u55 55),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,(R Z4470 u91 91),Z599,Z599⟩,⟨(R Z1460 u91 91),Z5350,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R Z7388 u55 55),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z158,Z3735,Z7517,Z158⟩,⟨(R u24 Z996 24),Z4804,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1735 u36 36),Z5575,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2558 113),(R Z6688 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4029,(R Z7758 u64 64),(R u39 Z315 39)⟩,⟨(R u24 Z1154 24),Z4959,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R Z5998 u104 104),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4286,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z5236,Z1350,Z1350⟩,⟨Z2222,Z6208,Z2222,Z2222⟩,⟨Z3195,(R (R (R Z7198 u16 16) u55 55) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4531,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),Z5398,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,(R (R Z7418 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39461 ok39461)
