import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28255 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087801408) (lf 155653) (lf 155653)) (node (lf 846773498378748044) (lf 8265006136212335362102) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344237589254090412032012) (lf 1044916484389896200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449747505) (lf 6789194543922755797030) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155211) (lf 1008918477656555596) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759956) (lf 738675560435449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 936857579513495560) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 9076734934150581715000) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 918817895189413912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056381) (lf 1130511269615927332) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 891795194289324054) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 140749837393976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 936856480001851424) (lf 15906676933) (lf 15906676933)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1597564) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 8265096213702441074752) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 108856349032456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 8560226090190170095654) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 1144030866671910996) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 1062934733740933134) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 140753863868424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9408965512754617893054) (lf 1153049061109858372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7896026202252887867526) (lf 139648446742556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 891803996086911014) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9076590800270807924758) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 3691372583) (lf 13691224140) (lf 3691372583) (lf 3691372583)) (node (lf 127008023060679) (lf 1062958374113345606) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1071984262045827104) (lf 6912794663) (lf 6912794663)) (lf 734172511369134104))) (node (node (node (lf 13221798021) (lf 1008913530995081268) (lf 13221798021) (lf 13221798021)) (node (lf 12953460911) (lf 85222083428360) (lf 12953460911) (lf 12953460911)) (node (lf 663625) (lf 792724797103849480) (lf 663625) (lf 663625)) (node (lf 13798732086116386390102) (lf 9076626843361478115376) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 8264843990133075312664) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 882790749182656534) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549285556453179416) (lf 1153022669206519822) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3383707) (lf 9076861048134287851600) (lf 3383707) (lf 3383707))) (node (node (lf 2214797333) (lf 7896161312436369653788) (lf 2214797333) (lf 2214797333)) (node (lf 12953575599) (lf 1130511270421233712) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 1071946878649925664) (lf 942187) (lf 942187)) (lf 3359067)) (node (node (lf 7046897703) (lf 8264961095818015064110) (lf 7046897703) (lf 7046897703)) (node (lf 4899528713) (lf 1071984265065775208) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 8707610890496253411364) (lf 1925227) (lf 1925227)) (lf 878300893853155356))) (node (node (node (lf 891803995751956615) (lf 1008911880586788928) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93091568025196665124454420) (lf 108862053597192) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1098975073886666760) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 9076861030542101807152) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283283) (lf 7527055291976643887128) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 107762541953056) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 6493992585651732906004) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 1269907) (lf 100067638165556) (lf 1269907) (lf 1269907)) (node (lf 9445602264933595545776) (lf 140754334122032) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990819) (lf 1044931877552914464) (lf 1990819) (lf 1990819)) (lf 3375473)) (node (node (lf 1925291) (lf 9371954891426951331886) (lf 1925291) (lf 1925291)) (node (lf 114362699792580) (lf 1130538762373087342) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523735087) (lf 7674728330355460833316) (lf 8523735087) (lf 8523735087)) (lf 107212853706780)))) (node (node (node (node (lf 1106053) (lf 13691805772) (lf 1106053) (lf 1106053)) (node (lf 1062952877562298508) (lf 8265042165009354391606) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724082829) (lf 82465519747080) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 8707655927592038826022) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537246853) (lf 1144026463994478659) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 1044920335097200652) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1098987168514752520) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852565098911132447113276) (lf 1153051259327840312) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84023517546404981246148614) (lf 1008889887736987672) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 1130517866685792292) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1107967979624333334) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 1130517868833275972) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1107993268392067104) (lf 15369543845) (lf 15369543845)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 819750800632234030) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 9371954901322555981888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6376005703) (lf 130849265942536) (lf 6376005703) (lf 6376005703)) (node (lf 13724936101522781667380) (lf 1153049059096592422) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14026924173) (lf 1144031966183538774) (lf 14026924173) (lf 14026924173)) (node (lf 135801968320663) (lf 738675560972320788) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1062926485121400844) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248821441) (lf 8560226107782356140102) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 810733703155580956) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 1130531060959739942) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 8560117995003019984918) (lf 141302345490641) (lf 141302345490641)) (lf 3457357)) (node (node (lf 1035927981531652258) (lf 14228095060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 1098987171132375110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 1108015258624950304) (lf 15638257831) (lf 15638257831)) (lf 810737553325326360))) (node (node (node (lf 1543577607) (lf 963877534855512118) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 10402136072) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 936839987327189000) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 8781532981377116962864) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 1062934734277804054) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 1153003977911222292) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 9076861061328427384936) (lf 3326217) (lf 3326217))) (node (node (lf 31338296188937) (lf 963856090486456348) (lf 31338296188937) (lf 31338296188937)) (node (lf 17114325167) (lf 1130517867491098672) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 792724797103849504) (lf 1925349) (lf 1925349)) (lf 3539291)) (node (node (lf 7046832165) (lf 8265006131814288850990) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 1108013062084804712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 7231916400593078714404) (lf 15906726059) (lf 15906726059)) (lf 900805692213452828))) (node (node (node (lf 1006739467) (lf 1144019866924638272) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 127553751547912) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433491) (lf 936849882931986440) (lf 7852433491) (lf 7852433491)) (node (lf 17248985273) (lf 1153055656837546032) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 138004279394336) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 6789194534027151147028) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 85837127663781805736280084) (lf 116560312827956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620096901296) (lf 936849887965347896) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258181) (lf 1107982273275625504) (lf 7047258181) (lf 7047258181)) (lf 3539313)) (node (node (lf 11879669901) (lf 8265006135112823734324) (lf 11879669901) (lf 11879669901)) (node (lf 127557309112516) (lf 140754334679156) (lf 127557309112516) (lf 127557309112516)) (node (lf 140203773452463) (lf 9076689887159191650340) (lf 140203773452463) (lf 140203773452463)) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 7527172407557188288576) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 1044917583901540360) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385142991847472) (lf 7305739406784581795878) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 13758603405) (lf 963886881576763476) (lf 13758603405) (lf 13758603405)) (node (lf 93694038668630720082395158) (lf 137998239006734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 1071971067906097160) (lf 7986667591) (lf 7986667591)) (node (lf 14093884496544365527102) (lf 8560181070686570725444) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615582834823) (lf 100066027552796) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 1071946881670430756) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 7674584207470803320854) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 1466531) (lf 116561655005256) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1130533261996294212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 140750776483872) (lf 7986815079) (lf 7986815079)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1144021519413788718) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 9371900862525073948744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449665551) (lf 792723697592205320) (lf 7449665551) (lf 7449665551)) (node (lf 16443662517) (lf 9076870032243798425638) (lf 16443662517) (lf 16443662517))) (node (node (lf 13959807116) (lf 139648916504700) (lf 13959807116) (lf 13959807116)) (node (lf 9076626847213796245654) (lf 1044920335634071572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167513) (lf 6789194529629104635916) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 8781695123058330501190) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 8265006121918684200988) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 1130534359494672422) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8781695096670051434518) (lf 140752589668572) (lf 140752589668572)) (lf 3457359)) (node (node (lf 3288653861) (lf 139652339056726) (lf 3288653861) (lf 3288653861)) (node (lf 44535120453701) (lf 1130531063778312272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 140753461166112) (lf 16577781959) (lf 16577781959)) (lf 918823944382414872))) (node (node (node (lf 4764917767) (lf 900825489529700416) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 91269867290632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1098969576328445960) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 1153030368069730352) (lf 17114783959) (lf 17114783959))) (node (node (lf 46731190542357) (lf 112160387203096) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 140754333909014) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 828743699054985236) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 1153052362329145452) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 105564793733166) (lf 101715094462613) (lf 101715094462613)) (node (lf 96716463925156082222497824) (lf 1130533260654116912) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925351) (lf 1044926379994693664) (lf 1925351) (lf 1925351)) (lf 3490145)) (node (node (lf 3825606665) (lf 9371846805035894243374) (lf 3825606665) (lf 3825606665)) (node (lf 7047094345) (lf 1130534364192292972) (lf 7047094345) (lf 7047094345)) (node (lf 8389501035) (lf 9002803831672416895012) (lf 8389501035) (lf 8389501035)) (lf 954852741669879836))) (node (node (node (lf 11476787339) (lf 963880284506996808) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 130852286480392) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 1107986671322202120) (lf 5704818709) (lf 5704818709)) (node (lf 140753999134904) (lf 1153029269094957112) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108525670533) (lf 8264961083723387158552) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 134150821412896) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 8781478922788425629716) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 121506572181645) (lf 139650057355316) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1062950677531951160) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 936849882931986464) (lf 7852564549) (lf 7852564549)) (lf 3277173)) (node (node (lf 11879620749) (lf 900818889842688052) (lf 11879620749) (lf 11879620749)) (node (lf 15772246155) (lf 140746883694600) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663150) (lf 9002947946860493013028) (lf 139654017663150) (lf 139654017663150)) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 15033172035) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 8265060184905422045248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 91262015504392) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 8781478932684030279718) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758603405) (lf 116556554731587) (lf 13758603405) (lf 13758603405)) (node (lf 105015777091751) (lf 828747553117241358) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1099008059235991560) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106334) (lf 8560226106682844512324) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145159) (lf 116558702215196) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 1130500274633703462) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 8781397859094644441110) (lf 1040479) (lf 1040479)) (lf 3342661)) (node (node (lf 12148056197) (lf 139651399532616) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 140754334285892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 1098992666072973344) (lf 7449927751) (lf 7449927751)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 918841538447507508) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 1144037459111149664) (lf 4362477615) (lf 4362477615)) (node (lf 12322920488879407022094) (lf 1062939679260966920) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1103514964915290292) (lf 7305739412282139934768) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 6641530511643681980440) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1130534358286712852) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256201) (lf 1107963581577822222) (lf 6510256201) (lf 6510256201)) (node (lf 3350935) (lf 1153052359779008582) (lf 3350935) (lf 3350935))) (node (node (lf 1677910025) (lf 900805695703154716) (lf 1677910025) (lf 1677910025)) (node (lf 4228309039) (lf 140754334040102) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 792723697592205344) (lf 942181) (lf 942181)) (lf 3227993)) (node (node (lf 3825606695) (lf 7084360467899201519662) (lf 3825606695) (lf 3825606695)) (node (lf 5436416071) (lf 1130537660848177232) (lf 5436416071) (lf 5436416071)) (node (lf 860233) (lf 6494001601647080685604) (lf 860233) (lf 860233)) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 954868679756505152) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 101165472088072) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 891809487940616200) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 8707908134668730171440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190675) (lf 10201563160) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 96767425511456) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 1071938082556870676) (lf 1827027) (lf 1827027)) (lf 3375389)) (node (node (lf 12349284502) (lf 117659421818926) (lf 12349284502) (lf 12349284502)) (node (lf 11806208975238511067168) (lf 1130537658700693552) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990891) (lf 140748628738080) (lf 1990891) (lf 1990891)) (lf 3195235)) (node (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1130538762238869612) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676941) (lf 8560118002699601379364) (lf 15906676941) (lf 15906676941)) (lf 1008895937198424092))) (node (node (node (lf 9887797112474035109892) (lf 954875276826345507) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 135250333057032) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1044942872669356040) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 9076689898154307928120) (lf 1024123) (lf 1024123))) (node (node (lf 7822122132367603810436) (lf 8265006119719660945432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 792723704772952100) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9076861015148939018260) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 990895282651873420) (lf 116560447045686) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 1130537659237564472) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1098979471933243424) (lf 16443580645) (lf 16443580645)) (lf 3277175)) (node (node (lf 15906250893) (lf 8265096207105371308084) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 738671705165299720) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 1153049058962374692) (lf 7449976913) (lf 7449976913)) (lf 13087719478))))) (node (node (node (node (node (lf 155659) (lf 13422362691) (lf 155659) (lf 155659)) (node (lf 1062952877965000868) (lf 7527172402059630149686) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947084) (lf 1071938082556772360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726417) (lf 7231916401692590342182) (lf 7315726417) (lf 7315726417))) (node (node (lf 13758472331) (lf 1008918479804039244) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 792718755963994124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 1044943972181000200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 1153035866164822072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 8265096191712208519192) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 891802896575283236) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 936831191234117654) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 53330676293657) (lf 112163071557696) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115941660810297348) (lf 140754334187576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1044942872669356064) (lf 15906676901) (lf 15906676901)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 17046986878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 9371900858127027437632) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 114354578259976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 8781587019075087368230) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222791) (lf 1008923977362178134) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1071941932995690510) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 882782497342226444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067233) (lf 9076861041537218084932) (lf 17249067233) (lf 17249067233))) (node (node (lf 963870386017198214) (lf 7084333436405832597532) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107741) (lf 1130512369261789222) (lf 8389107741) (lf 8389107741)) (node (lf 6510338081) (lf 1153018271696814102) (lf 6510338081) (lf 6510338081)) (lf 3342663)) (node (node (lf 100617059360903) (lf 139651667968076) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 1130533262130511942) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1108013059601661984) (lf 16040927463) (lf 16040927463)) (lf 10939990040))) (node (node (node (lf 882795696851353733) (lf 98966986260532) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1581233) (lf 137998641561608) (lf 1581233) (lf 1581233)) (node (lf 794705) (lf 828753594659684360) (lf 794705) (lf 794705)) (node (lf 13798732086116386258998) (lf 1153022671488221232) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12013723795) (lf 702645113075236888) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 891797948437413910) (lf 3825655833) (lf 3825655833)) (node (lf 1549291054145536024) (lf 9076861011850404134926) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3178761) (lf 1153052360450097232) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 8265096193911231774748) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 891809493645049904) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1098968476816801824) (lf 942147) (lf 942147)) (lf 3391835)) (node (node (lf 7046750217) (lf 9371765740242601426990) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 9002758795676143108132) (lf 7449976939) (lf 7449976939)) (lf 878301993364799516))) (node (node (node (lf 4899151881) (lf 1008913531800387648) (lf 4899151881) (lf 4899151881)) (node (lf 93091568025198314593222676) (lf 138001997414408) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 140749299908616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 1153051258790969392) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657349) (lf 7895990173451506008088) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 138001863180320) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 7674584206371291693076) (lf 2056403) (lf 2056403)) (lf 3522845)) (node (node (lf 1269899) (lf 105565196386356) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 1130511270958104632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1062946276330831904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408241)) (node (node (lf 11745452171) (lf 7379517383576880857140) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 140754334629998) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909359) (lf 1153029267752779812) (lf 909359) (lf 909359)) (lf 1144000075715338268)))) (node (node (node (node (lf 1138821) (lf 14228414548) (lf 1138821) (lf 1138821)) (node (lf 1062952877964951692) (lf 900819989354315830) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 130305886871749) (lf 828744798566531080) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385143260479568) (lf 9002803832771928522790) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1155205) (lf 1144026468625399884) (lf 1155205) (lf 1155205)) (node (lf 65424767508519) (lf 1130531059214909452) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 140750776483848) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 1153052358839484472) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044238889312262) (lf 9371954879332323426328) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1466539) (lf 1044925283906158628) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 140747554947094) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 1351843) (lf 12885917760) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1044942876092203076) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 140750642249760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 864786796906020910) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 7822338331533634011208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747527) (lf 135247849324552) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 9003074048749571244070) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14027202703) (lf 123156242071648) (lf 14027202703) (lf 14027202703)) (node (lf 7010591510958326464662) (lf 792718756500865044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1071933684510359564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291655872) (lf 8707800060372300988486) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548469) (lf 1062940781927301158) (lf 1548469) (lf 1548469)) (node (lf 141302345474257) (lf 8781478923887937257494) (lf 141302345474257) (lf 141302345474257)) (lf 3490125)) (node (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 140750777180230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 140753326932000) (lf 16577847527) (lf 16577847527)) (lf 819744752580083736))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 16844587016) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 1044926379994693640) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880279) (lf 1153029268558086192) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 1130533258909286422) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 738671705165398036) (lf 778315) (lf 778315)) (node (lf 3178765) (lf 1153051262549065832) (lf 3178765) (lf 3178765))) (node (node (lf 2214797321) (lf 1008892086760243228) (lf 2214797321) (lf 2214797321)) (node (lf 1144019871287656622) (lf 1044931880975925296) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990885) (lf 828753594659684384) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 3825508361) (lf 9371810776238875213870) (lf 3825508361) (lf 3825508361)) (node (lf 7047028805) (lf 1130538761970434152) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 7305703376888051138596) (lf 16040943819) (lf 16040943819)) (lf 900827138327379996))) (node (node (node (lf 9597722763) (lf 918844288233209928) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 138004279394312) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 1044936275599491080) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443580601) (lf 7305793459875714990136) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108257235077) (lf 8264952076524132401176) (lf 117108257235077) (lf 117108257235077)) (node (lf 499739) (lf 129752774836256) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 7305703368091958116372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 117659824472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 1130517868027969592) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 140749299908640) (lf 7047258149) (lf 7047258149)) (lf 3178869)) (node (node (lf 15906250923) (lf 9371810779537410097204) (lf 15906250923) (lf 15906250923)) (node (lf 630859) (lf 140753998405750) (lf 630859) (lf 630859)) (node (lf 139654017663206) (lf 8560226089090658467876) (lf 139654017663206) (lf 139654017663206)) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 7822320312737077985344) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1071939182068416520) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657384043480219696) (lf 7674674288259443916838) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1679501) (lf 1008922875703066708) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 738675560569667598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 1062977062656868360) (lf 5839052823) (lf 5839052823)) (node (lf 141304358953199) (lf 8707755023276515573828) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118207768879239) (lf 105563585773596) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 140748495478820) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 9076536757075279380502) (lf 8523620447) (lf 8523620447)) (lf 3227973)) (node (node (lf 1351717) (lf 117661166649416) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1071964473856475204) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1044949469739221024) (lf 7047274567) (lf 7047274567)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1008916276016054344) (lf 1450033) (lf 1450033)) (node (lf 12322920488879407054918) (lf 828752495148040200) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443547861) (lf 1153052357631524902) (lf 16443547861) (lf 16443547861))) (node (node (lf 114361021612172) (lf 139646433460291) (lf 114361021612172) (lf 114361021612172)) (node (lf 9076653869361651826838) (lf 1130531059751780372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272585) (lf 7305703363693911605260) (lf 6510272585) (lf 6510272585)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847))) (node (node (lf 31338296188951) (lf 864776898684125212) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362592311) (lf 1130537658029604902) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 9076861016248450646038) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424597)) (node (node (lf 3825524773) (lf 15033401440) (lf 3825524773) (lf 3825524773)) (node (lf 4899528773) (lf 1062963871671484496) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1108019656671526944) (lf 16577781927) (lf 16577781927)) (lf 954852741401444376))) (node (node (node (lf 4765048839) (lf 900827140743299136) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 137999849668616) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 140748628738056) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783927) (lf 8560226095687728234544) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 90170355646496) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 936830091722489876) (lf 1810635) (lf 1810635)) (node (lf 3162391) (lf 9076897092324469669996) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640532) (lf 109962840309806) (lf 101165338640532) (lf 101165338640532)) (node (lf 11806208975238779568176) (lf 1071953478740197424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1071947978161569824) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 7046897713) (lf 8265060175009817395246) (lf 7046897713) (lf 7046897713)) (node (lf 5436416009) (lf 1099008061853302892) (lf 5436416009) (lf 5436416009)) (node (lf 8389501005) (lf 9076590807967389319204) (lf 8389501005) (lf 8389501005)) (lf 954848888547205148))) (node (node (node (lf 13624270987) (lf 109959484866627) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 138004682096648) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 140749836845064) (lf 7852433429) (lf 7852433429)) (node (lf 135256306679992) (lf 7674737348549831868472) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136348821) (lf 7379562404179991855128) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 135250333057056) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 9002839851673342902292) (lf 8389402717) (lf 8389402717)) (lf 3424565)) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 1130533261190987832) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1044936275599491104) (lf 7852564517) (lf 7852564517)) (lf 3309941)) (node (node (lf 15906250917) (lf 7896125296833490157620) (lf 15906250917) (lf 15906250917)) (node (lf 1053954476615417994) (lf 882783596853706760) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 9076734923155465437220) (lf 139654017630382) (lf 139654017630382)) (lf 13087703092)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 918839885421969472) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 96760244731912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 1153022670817132582) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 116561319788628) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 1130511268139532302) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1108015258624950280) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 8781587035567761784900) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 819738705199775878) (lf 117658213859356) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575901) (lf 828753601303609382) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 6789194535126662774806) (lf 15101321431) (lf 15101321431)) (lf 3162439)) (node (node (lf 15369412773) (lf 116561923440716) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1130517868967493702) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1107999865461932064) (lf 7449927719) (lf 7449927719)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 954862087988478004) (lf 13221601413) (lf 13221601413)) (node (lf 532529) (lf 85221546491912) (lf 532529) (lf 532529)) (node (lf 1712209) (lf 1071946878649925640) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7674674293757002055728) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 7084252369413516525592) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 85222217744406) (lf 3825655861) (lf 3825655861)) (node (lf 6510256153) (lf 6493992582353198022670) (lf 6510256153) (lf 6510256153)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023))) (node (node (lf 3825410071) (lf 9371846795140289593372) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 828759098861748272) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 828752495148040224) (lf 827427) (lf 827427)) (lf 3277145)) (node (node (lf 3288653833) (lf 8264952088618760306734) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874311) (lf 1130538760359821392) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 6789149506826970382372) (lf 15638257865) (lf 15638257865)) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 954870336271843392) (lf 11208417415) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 138001057775624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 936845484885409800) (lf 16309199059) (lf 16309199059)) (node (lf 9372058511608756486326) (lf 8781695110963702595632) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 139648178307096) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 138000520839200) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1098959680723746836) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 12349284500) (lf 123156980039726) (lf 12349284500) (lf 12349284500)) (node (lf 11806208974138999439392) (lf 1107982275759226928) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1925315) (lf 828759092217905184) (lf 1925315) (lf 1925315)) (lf 3260771)) (node (node (lf 3154468875) (lf 963865986091106350) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 1099009161364930670) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233612) (lf 8707691955289546227748) (lf 130307833233612) (lf 130307833233612)) (lf 1008913529384468508))) (node (node (node (lf 1207006482449645572) (lf 954875276826345539) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322458773) (lf 138005219033096) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1062957271447273480) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 1153030368606601272) (lf 1040507) (lf 1040507))) (node (node (lf 7822230220957885309074) (lf 864774699660869656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 1130500274499485732) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1153055654958497812) (lf 8389369933) (lf 8389369933)) (lf 3277113)) (node (node (lf 8117414155484147122316) (lf 123157516910646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1130538758749208632) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1107986671322202144) (lf 15638241477) (lf 15638241477)) (lf 3309943)) (node (node (lf 12684927117) (lf 1008905280899776564) (lf 12684927117) (lf 12684927117)) (node (lf 59928820162573) (lf 747678904554258440) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 9003074047650059616292) (lf 7449976881) (lf 7449976881)) (lf 12885426211))))) (node (node (node (node (node (lf 548875) (lf 13423370312) (lf 548875) (lf 548875)) (node (lf 1062946280492531852) (lf 7822320307239519846454) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939107644646129676) (lf 1098959680723648520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315726385) (lf 7674638259462424887334) (lf 7315726385) (lf 7315726385))) (node (node (lf 10537246859) (lf 112158508154947) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 882790748511567884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 1062958370958917640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675216444) (lf 9076843020541638803512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47832447000599) (lf 9371900836136794882072) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 1130512369127571492) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1062931982679539734) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 1297089473536073752) (lf 116561118134336) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 117111747322053) (lf 891820488761327684) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1062957271447273504) (lf 16443547845) (lf 16443547845)) (lf 3375485))) (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 8265105220901695832128) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 127550328406024) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 1153035864956862502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 117660831416406) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642742935) (lf 1130534357884059662) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 936825693675978764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067201) (lf 1153051260133146692) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870385950048390) (lf 8264925057125391384604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 1130517866820010022) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 7305739397988488773654) (lf 6510223393) (lf 6510223393)) (lf 3375437)) (node (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 1071965573368102982) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 140753058463776) (lf 16577798375) (lf 16577798375)) (lf 10201096216))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 85222217662472) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 882796790993436680) (lf 5436448841) (lf 5436448841)) (node (lf 13798700558169410289718) (lf 7305793455477668479024) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161207443) (lf 9371648634557661675544) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1044920335768289302) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054011318296) (lf 675621310113693716) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3211529) (lf 1153055658985029712) (lf 3211529) (lf 3211529))) (node (node (lf 1677893641) (lf 954848891231698972) (lf 1677893641) (lf 1677893641)) (node (lf 12819292335) (lf 1130512369932877872) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1107975676205760544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473755)) (node (node (lf 3825606693) (lf 7527136368864564609070) (lf 3825606693) (lf 3825606693)) (node (lf 5436416069) (lf 1099005862830047336) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235)) (lf 864780749122306076))) (node (node (node (lf 9740205143286557491204) (lf 105564056027200) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973740197) (lf 114359611817992) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 882806686598234120) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 9076870037741356564528) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339658901) (lf 8264925054926368129048) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 108862053597216) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 9002749779680795328532) (lf 1728667) (lf 1728667)) (lf 3244321)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 891813891691561016) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 1071953475719790624) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 15772016811) (lf 8264961099116549947444) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325892) (lf 1108019659154571380) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735087) (lf 7674737337554715590692) (lf 8523735087) (lf 8523735087)) (lf 1144021518205829148)))) (node (node (node (node (lf 1204357) (lf 14227767363) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 9371846809433940754486) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 891795194289242120) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479536) (lf 1153018272770555942) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758472325) (lf 963886874261880867) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508503) (lf 1062934733606715404) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151175) (lf 1044949469739221000) (lf 5839151175) (lf 5839151175)) (node (lf 14093884496544902529118) (lf 1153055657374416952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615582834835) (lf 95667980976156) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 1130531060825522212) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 6493992586751244533782) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 1368227) (lf 139650862661696) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1130531062973005892) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1044943972181000224) (lf 1892455) (lf 1892455)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 1008901984982138926) (lf 4630585349) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 7896161336625625464904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436399631) (lf 17180131336) (lf 5436399631) (lf 5436399631)) (node (lf 13724936101521842143284) (lf 9076861025044543668262) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14027202701) (lf 123158389555296) (lf 14027202701) (lf 14027202701)) (node (lf 9076653869361651925158) (lf 1130500273425743892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 1107962482066194444) (lf 6510272597) (lf 6510272597)) (node (lf 3162371) (lf 8781587036667273412678) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 7379562406379015110684) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 1130533259983028262) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 9076626829067826954262) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 123159664394326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 140754334302278) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1099009158747635744) (lf 16040911047) (lf 16040911047)) (lf 864780748853870616))) (node (node (node (lf 4764803079) (lf 1144014371850010678) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 90170355646472) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 1062940778772611080) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 8560181059691454447664) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 105563317338136) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710617616408) (lf 1071941933532561430) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 104576584825608356753915930) (lf 747678904554356756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 1153052362060709992) (lf 3195149) (lf 3195149))) (node (node (lf 3825475609) (lf 98967723868206) (lf 3825475609) (lf 3825475609)) (node (lf 1581121) (lf 1130531061630828592) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 882796790993436704) (lf 1876163) (lf 1876163)) (lf 3375457)) (node (node (lf 7046897701) (lf 7896107279136445759534) (lf 7046897701) (lf 7046897701)) (node (lf 4899512329) (lf 140754334580840) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 7674638258362913259556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918820090991370268))) (node (node (node (lf 11476770955) (lf 954873077803057187) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 129752774836232) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852499029) (lf 1062950674377408520) (lf 7852499029) (lf 7852499029)) (node (lf 17248886969) (lf 7674728341350577111096) (lf 17248886969) (lf 17248886969))) (node (node (lf 117110136316053) (lf 7379517368183718068248) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007677) (lf 130852286480416) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 1153018271562596372) (lf 1810525) (lf 1810525)) (lf 3408175)) (node (node (lf 85837127663780156267462668) (lf 123157382692916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 1044936279022436408) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 882806686598234144) (lf 7852630117) (lf 7852630117)) (lf 3195253)) (node (node (lf 15906201765) (lf 7527172400960118521908) (lf 15906201765) (lf 15906201765)) (node (lf 15772262603) (lf 140754334695542) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 8707800041680603316260) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 900825486912454720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 140747554865160) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990771) (lf 8560118003799113007142) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 1008922877850550356) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 747682759824424974) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986667543) (lf 1071984262045827080) (lf 7986667543) (lf 7986667543)) (node (lf 141304358887615) (lf 8781541999571487998020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118209782161559) (lf 109961632350236) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 140754334023716) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 6789149499130388987926) (lf 778327) (lf 778327)) (lf 3260741)) (node (node (lf 3557072901) (lf 123158724870216) (lf 3557072901) (lf 3557072901)) (node (lf 8412634141899923931268) (lf 1130534361507938372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1062963868517138464) (lf 7047274535) (lf 7047274535)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 8265096220299510841420) (lf 4362477615) (lf 4362477615)) (node (lf 12322848423588385046542) (lf 936838887815544840) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443547829) (lf 1153055656166457382) (lf 16443547829) (lf 16443547829))) (node (node (lf 13960085646) (lf 139651063988348) (lf 13960085646) (lf 13960085646)) (node (lf 9076653868811560468630) (lf 1062934734143586324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 1153022669072302092) (lf 6510272537) (lf 6510272537)) (node (lf 3285391) (lf 8781713137456840015942) (lf 3285391) (lf 3285391))) (node (node (lf 2214797335) (lf 9371810766343270563868) (lf 2214797335) (lf 2214797335)) (node (lf 4362592303) (lf 1130538757541249062) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 1153052356557783062) (lf 140752589668560) (lf 140752589668560)) (lf 3178841)) (node (node (lf 2617548809) (lf 139653010145376) (lf 2617548809) (lf 2617548809)) (node (lf 57729259987013) (lf 1130533262801600592) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 140753863868448) (lf 15503777959) (lf 15503777959)) (lf 963859940656201752))) (node (node (node (lf 10134610055) (lf 918839888039215168) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 96767425511432) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 828759092217905160) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8707800048277673082928) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719513) (lf 137999715434528) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1044916484389994516) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 1153055660864077932) (lf 3277079) (lf 3277079))) (node (node (lf 10268885140) (lf 112161863598126) (lf 10268885140) (lf 10268885140)) (node (lf 11806208975238779568160) (lf 1130534360165761072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 1098969576328445984) (lf 1892547) (lf 1892547)) (lf 3539297)) (node (node (lf 7046832137) (lf 9371864819434403758126) (lf 7046832137) (lf 7046832137)) (node (lf 7047028745) (lf 1130537662727225452) (lf 7047028745) (lf 7047028745)) (node (lf 13429788191944845590604) (lf 1153018272636338212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 954870333855924252))) (node (node (node (lf 7453250302387237781643) (lf 1144024264971190339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 134150821412872) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 891820483057057800) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 8560181064089500958776) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117110136283269) (lf 7822284261949826400280) (lf 117110136283269) (lf 117110136283269)) (node (lf 417819) (lf 138005219033120) (lf 417819) (lf 417819)) (node (lf 6510321693) (lf 1153022669609173012) (lf 6510321693) (lf 6510321693)) (lf 3506485)) (node (node (lf 990878240020267148) (lf 109963377180726) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 1071957876786708536) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1062950674377408544) (lf 6778560549) (lf 6778560549)) (lf 3342709)) (node (node (lf 12685025421) (lf 8265060178308352278580) (lf 12685025421) (lf 12685025421)) (node (lf 1679437) (lf 675621309442588680) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1153035864822644772) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 12215148598)))) (node (node (node (node (lf 1597579) (lf 1335420) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 9371864829330008408128) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 101158828113928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 1153029267886997542) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 1144030864524427348) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 1044920335231418382) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 140753326931976) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 8707908145663846449220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963853893275631750) (lf 123155772080156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 1130504672680280102) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 7305703369191469744150) (lf 17114603743) (lf 17114603743)) (lf 3211591)) (node (node (lf 1026919682161262724) (lf 117661435084876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839069255) (lf 1044943975603830854) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 140751447654432) (lf 7986798663) (lf 7986798663)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 963877534721294388) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 137998104625160) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 1098968476816801800) (lf 6510223437) (lf 6510223437)) (node (lf 69826975260727) (lf 8560118009296671146032) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10134659219) (lf 7379400274593406222360) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 738675561106538518) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510157849) (lf 7674584203072756809742) (lf 6510157849) (lf 6510157849)) (node (lf 3514795) (lf 8781695128555888640080) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 8265060165114212745244) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341871) (lf 1130504673351368752) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 882795691481792544) (lf 942183) (lf 942183)) (lf 3293529)) (node (node (lf 7046832167) (lf 7084369475098456277038) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453641) (lf 1062977065811017832) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 7674593222366639472676) (lf 15638241481) (lf 15638241481)) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 963875879145463872) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 107762541953032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1044931877552914440) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 1153049059767681072) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626131) (lf 7084333434206809341976) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 101165472088096) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1107966880112705556) (lf 2056415) (lf 2056415)) (lf 3440925)) (node (node (lf 237595) (lf 11677958190) (lf 237595) (lf 237595)) (node (lf 141300197695665) (lf 1130538758212337712) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 891809487940616224) (lf 1925283) (lf 1925283)) (lf 3244397)) (node (node (lf 1433771) (lf 9371909855430677545006) (lf 1433771) (lf 1433771)) (node (lf 128107132035269) (lf 1130537662861443182) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 8781478931584518651940) (lf 1957999) (lf 1957999)) (lf 89620667662364))) (node (node (node (lf 1207006483456303108) (lf 954875284275494988) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 6936804533563976614036) (lf 17181138952) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1071964470836232200) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 8560226100085774745656) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 9371810764144247308312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 828752501791981604) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 792716001010778134) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 35736342732825) (lf 12214829110) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 140749836845083) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 140749836845088) (lf 15638241445) (lf 15638241445)) (lf 3342711)) (node (node (lf 15906349221) (lf 9371954894725486215220) (lf 15906349221) (lf 15906349221)) (node (lf 59928551661581) (lf 792714901499052040) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 9076861023945032040484) (lf 7449944145) (lf 7449944145)) (lf 12886237248))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13690830915) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965000844) (lf 7896107283534492270646) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724082885) (lf 140747420631048) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315529777) (lf 8560081975002093977638) (lf 7315529777) (lf 7315529777))) (node (node (lf 112710479093899) (lf 112163273277516) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 1130517865075179532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1071965570347876360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 9076861034940148318264) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10256777027746147745798) (lf 8265105198911463276568) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564827) (lf 936838892849070116) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1071939182068498454) (lf 14832804045) (lf 14832804045)) (lf 3473729)) (node (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 1130512371275055172) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1071964470836232224) (lf 16443547813) (lf 16443547813)) (lf 3391869))) (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 1008911877969543232) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436432455) (lf 129749620097032) (lf 5436432455) (lf 5436432455)) (node (lf 13724936101522781798484) (lf 8707908129171172032550) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11879440525) (lf 1144031961552699459) (lf 11879440525) (lf 11879440525)) (node (lf 135802505322647) (lf 140747891392526) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 1044912086343483404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358772929) (lf 1153052359644790852) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 1581245) (lf 1044926383417786406) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600452128) (lf 7674674279463350894614) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391821)) (node (node (lf 819750800901554310) (lf 123159530176596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 1130534361642156102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1071986461069115424) (lf 15638257863) (lf 15638257863)) (lf 13087473688))) (node (node (node (lf 1006706695) (lf 954870335600754742) (lf 1006706695) (lf 1006706695)) (node (lf 12282405043) (lf 137998775795720) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 891803990382395400) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086115580952630) (lf 8560172052492199690288) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161436819) (lf 95667712540696) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 1130531059885998102) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 6789077440436839301140) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 8781713156148537688168) (lf 3260681) (lf 3260681))) (node (node (lf 3825410069) (lf 9371900838335818137628) (lf 3825410069) (lf 3825410069)) (node (lf 17114325175) (lf 936845489918836784) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 140748494503968) (lf 1892581) (lf 1892581)) (lf 3490139)) (node (node (lf 3288637449) (lf 7822284274044454305838) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 1130537662458789992) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 6789194542823244169252) (lf 15906726091) (lf 15906726091)) (lf 878307490923020316))) (node (node (node (lf 1138699) (lf 1144019869408149568) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 138002668584968) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933445) (lf 891813885987192840) (lf 5704933445) (lf 5704933445)) (node (lf 17248985321) (lf 1153052358302613552) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525703317) (lf 783709906368053272) (lf 117108525703317) (lf 117108525703317)) (node (lf 499763) (lf 127553751547936) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 9002758786880050085908) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 18143888187405) (lf 112162266251316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 1130512370469748792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852597349) (lf 1098975073886666784) (lf 7852597349) (lf 7852597349)) (lf 3482023)) (node (node (lf 11879669925) (lf 7527136372163099492404) (lf 11879669925) (lf 11879669925)) (node (lf 127557309112518) (lf 1130538762775740532) (lf 127557309112518) (lf 127557309112518)) (node (lf 140203773485231) (lf 8560181053094384680996) (lf 140203773485231) (lf 140203773485231)) (lf 11677319203)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (node (lf 26941189349391) (lf 1008906380411404342) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 936831191234035720) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 7231952430489609371686) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1286285) (lf 963886874261880899) (lf 1286285) (lf 1286285)) (node (lf 65424633159703) (lf 1130534357749841932) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 1062963868517138440) (lf 7986667603) (lf 7986667603)) (node (lf 14093884496544902398014) (lf 7674737355146901635140) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118207768879251) (lf 98966515908636) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 1062939682415673380) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 7305649325995941199894) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 1400995) (lf 112163608428616) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 1062957274601717828) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 1107994367903711264) (lf 7449944167) (lf 7449944167)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 95668451377198) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651726) (lf 954873080487510088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747471) (lf 747687700647411720) (lf 7449747471) (lf 7449747471)) (node (lf 16443662549) (lf 1153051258119880742) (lf 16443662549) (lf 16443662549))) (node (node (lf 11812323468) (lf 1144037463741677664) (lf 11812323468) (lf 11812323468)) (node (lf 9076653869361651925142) (lf 1130517865612050452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167561) (lf 7674584201973245181964) (lf 5839167561) (lf 5839167561)) (node (lf 3187075) (lf 8707908146763358076998) (lf 3187075) (lf 3187075))) (node (node (lf 1677910037) (lf 7822284264148849655836) (lf 1677910037) (lf 1677910037)) (node (lf 1548445) (lf 1071947981182058534) (lf 1548445) (lf 1548445)) (node (lf 123709958095056) (lf 1153022669743390742) (lf 123709958095056) (lf 123709958095056)) (lf 3408207)) (node (node (lf 8486322024707295297670) (lf 14362312790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1044949473161969744) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1108016358136594464) (lf 16040911015) (lf 16040911015)) (lf 900809545872900120))) (node (node (node (lf 4764852231) (lf 1144021519950659638) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 137999715434504) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 1071947978161569800) (lf 15101206733) (lf 15101206733)) (node (lf 17114783975) (lf 9076689893756261417008) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 109961363914776) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 1098963531296833558) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 792714901499150356) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 9076870070726705397868) (lf 3244301) (lf 3244301))) (node (node (lf 3825410057) (lf 100067235512366) (lf 3825410057) (lf 3825410057)) (node (lf 35737953509409) (lf 1062946279485440048) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 891803990382395424) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 7046733833) (lf 900815591307804718) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 1071986464089030764) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 8560081973902582349860) (lf 1941613) (lf 1941613)) (lf 918841536836894748))) (node (node (node (lf 13624254603) (lf 954873085252239432) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 138004547862536) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433477) (lf 1071957873766367240) (lf 7852433477) (lf 7852433477)) (node (lf 140753999134952) (lf 8560172056890246201400) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516339626117) (lf 7896026202248525037592) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 138004682096672) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 7674674278363839266836) (lf 6510321749) (lf 6510321749)) (lf 3457327)) (node (node (lf 103914386137229) (lf 12080611380) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 1130531062167699512) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 891813885987192864) (lf 7315693637) (lf 7315693637)) (lf 3228021)) (node (node (lf 12685025445) (lf 7896107282434980642868) (lf 12685025445) (lf 12685025445)) (node (lf 13758980235) (lf 1044912086343319560) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 8781587017975575740452) (lf 131407344877742) (lf 131407344877742)) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (node (lf 91277957880799342247591950) (lf 7822338327135587500096) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629957) (lf 90162369658888) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 8707691956389057855526) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093893) (lf 116559172304980) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957911) (lf 792718756098211854) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 140753058463752) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 1153030369411907652) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 792724804284579878) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 7305658333195195957270) (lf 8523604055) (lf 8523604055)) (lf 3293509)) (node (node (lf 10773348927598900822020) (lf 13422788680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 1107993270875504708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1071971067906097184) (lf 7986864231) (lf 7986864231)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 900827139937992756) (lf 10000375941) (lf 10000375941)) (node (lf 401455) (lf 9371954907919625748556) (lf 401455) (lf 401455)) (node (lf 12322920488879407054862) (lf 1044925280483049480) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443416757) (lf 7231952435987167510576) (lf 16443416757) (lf 16443416757))) (node (node (lf 13960085644) (lf 85772107743256) (lf 13960085644) (lf 13960085644)) (node (lf 1515577) (lf 1130533258775068692) (lf 1515577) (lf 1515577)) (node (lf 5839069209) (lf 9076861010750892507148) (lf 5839069209) (lf 5839069209)) (node (lf 3318163) (lf 9076861042636729712710) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 7822320292945868685340) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 140748629696550) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 747687700647411744) (lf 140752589652176) (lf 140752589652176)) (lf 3211609)) (node (node (lf 7046750245) (lf 17046683772) (lf 7046750245) (lf 7046750245)) (node (lf 40136939708425) (lf 1130534362313244752) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 140753998102560) (lf 1908841) (lf 1908841)) (lf 89620399226904))) (node (node (node (lf 11208351879) (lf 954868685058244672) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 138000520839176) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 882802288551657480) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 8781587024572645507120) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 137999849668640) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 1062930883167911956) (lf 1810587) (lf 1810587)) (node (lf 3326231) (lf 1153056760375722092) (lf 3326231) (lf 3326231))) (node (node (lf 101165338640532) (lf 116559910174766) (lf 101165338640532) (lf 101165338640532)) (node (lf 11806208975238779502624) (lf 1098975076504469552) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892515) (lf 1107976775717404704) (lf 1892515) (lf 1892515)) (lf 3162467)) (node (node (lf 7046897673) (lf 7896161322331974303790) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 1108015261108060268) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726093) (lf 7674674287159932289060) (lf 15906726093) (lf 15906726093)) (lf 963877533110681628))) (node (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 138005084798984) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 936856480001851400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753864818872) (lf 8781541992974418231352) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6641530511650192507012) (lf 7896071238244798824472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558540946620442) (lf 747687708499165220) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 9003056024455457079316) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 990895282651873428) (lf 112162400469046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663171) (lf 1130534360702631992) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1071957873766367264) (lf 15906709733) (lf 15906709733)) (lf 3252619)) (node (node (lf 15906349233) (lf 7896161325630509187124) (lf 15906349233) (lf 15906349233)) (node (lf 59928820162629) (lf 81366008102920) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 8707908128071660404772) (lf 7449976937) (lf 7449976937)) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 1015875) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 7896161332227578953792) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 107756703186952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 9076689888258703278118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1215997189164187654) (lf 1144030862041055299) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 1130531059349127182) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 140753461166088) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 8781695121958818873412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386017198226) (lf 10469998620) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 8781442895090918227990) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130531063107223622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1062977062656868384) (lf 7986798631) (lf 7986798631)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 1008905283517022260) (lf 13221666949) (lf 13221666949)) (node (lf 1450159) (lf 85221680726024) (lf 1450159) (lf 1450159)) (node (lf 663629) (lf 140748494503944) (lf 663629) (lf 663629)) (node (lf 69826975031351) (lf 8707691961886615994416) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 7822122132363240767512) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 792718756635082774) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054145634328) (lf 8781442890692871716878) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3547567) (lf 8781713142954398154832) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188949) (lf 918820094212669468) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953575607) (lf 882802294390292528) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1044925280483049504) (lf 843843) (lf 843843)) (lf 3342681)) (node (node (lf 3825524745) (lf 7896026214343152943150) (lf 3825524745) (lf 3825524745)) (node (lf 7047028807) (lf 1130533264412213352) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 8560036937906308562980) (lf 128108541542600) (lf 128108541542600)) (lf 878297595318222876))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 138001863180296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1062946276330831880) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 8781713125362212110384) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525670547) (lf 7379481339386699038744) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 138001057775648) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 140747420729364) (lf 1826971) (lf 1826971)) (lf 3473693)) (node (node (lf 1286299) (lf 139649654702126) (lf 1286299) (lf 1286299)) (node (lf 869299194305118384) (lf 140749300785200) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 936845484885409824) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 1400971) (lf 1008901982364893230) (lf 1400971) (lf 1400971)) (node (lf 1044949476249747652) (lf 1108016360619688046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1040495) (lf 1153022670682914852) (lf 1040495) (lf 1040495)) (lf 85770229014556))) (node (node (node (lf 10537246859) (lf 963882483530252364) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759972) (lf 17181925384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 140750642249736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 8781587028970692018232) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957683957892) (lf 7822320290746845429784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 1130504672546062372) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 828744798566613014) (lf 8389369885) (lf 8389369885)) (lf 3391803)) (node (node (lf 53328528777241) (lf 139650191573046) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 140749837656120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 891820483057057824) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 15906152589) (lf 7379562420672666271798) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939109294114947140) (lf 828743699054886920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944113) (lf 1153051257985663012) (lf 7449944113) (lf 7449944113)) (lf 12885450816))))))
set_option maxRecDepth 524288 in
private def p28255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc65e8047029e3fac6f283d90702378238bc1f71f291ade3c187590a890ea60c681ac80db01b47fa416f8d6e1c5a036cff302de37cc2d383751bda06340d681ab05120d141d68dd71eee0a54688849500da0ea21d6c5a7031a06ac0e8814f1b9a087c65e804707023d846f04381805a019436287830e2212a46fa416f8b4e0dd43328dd7037e36f40c681ad0173195c1d6406d827201245848b0706d600b403286c50d861e0c3c087110da612a41c08383021237c41fe846508e202e46578ce3006e09d401180ff00da05bc18b46438952190c0324ff39bca3fcc2d48ff59b7a06fc7d34ff39f4e3fae0df81d11b7a37340c68feb03551b56026836d09260e7c38d87210f021d7c36186d500ca00040844df59be2199c6fa4ff1853e06b27f7c5c50bdd3e9e6eb86478cda37d20f2c1e5062d0ea66f083d90751190e7d387108a7b191c29e86429fdb00b42544feb9fc2087c7f4cdef086232f27f3c5a91eed3f8e7f18df29fcb0db42ce8491073d3f8e3308df49fc308847b94fdf83ea07a418b4fdd89b6106a254c36b0ae211bc1c144a7894e1364254461980be18627edc45909493f5623883828be70dcc2f9410786da0e7c0838fd50e410ace2ce8497073d0ac6158830305653f66006800902353f5e004811c874b0dd41d24fd58ebe1b527e9c05907510a1e3288653023d0a0e14382fb05053f462808fcf8a3614ba798c05f1e613f36073850909053f2e26a84cf068e1a72091c14f028a334208fc123002a047a7bac6531ee93f267e48fcb1a7e072c6b94fcb839e075c69d4fc9984a30740e68c169f8f02f407b4fc58a0214ba7e1c47909d53f0633485349f7f233446482b911953ef605e811c9caf02f407e4e539caa395c2fb8e52835f16cc0d74fbb8d5214d27c5c3411f1514de1b985010a060e6229ac537099e14d27dcc2930f321be63bf86f89f6f0aa4339417982be05e222dc45b0c3d1db638e87830ed9099e13380f68d271a4c2f54fb5831e077c0114fb386820d7a7d8c0170ac53ebe1b68053073d1dc63af87709f5b091c18b4fab807e03e27d4c18d0b5e158a7d3c7830d893e9638d87810d853e8e0ee82289f431e2c399c77f0e653bc633c8ef08c37158c33f861b09d51b9e0c386e7032d3e7e19a83528d0713cc3414f9d86d60e027cdc7810e353e6626b84e908393e5e09e81310292331a341c6790d053e560f583169f2702f407c440187d613c42004f918a0e0e1420e473b866a1cea7c7c52706ae3e363a887530e113e2e0ee823d045d0da627d85d31de104060ae847302d103ee07d800d02010d9e1b482f906cd1ace01f83928d63001c35986b09f13172c1f94f8380ba3e0a7c3c5270d223bbc3a64f85847a3c627c1c375093e16c41d64f8186921a827bfc57b07213df62be85be9eef06347bb4f7b843e3de60c685b503553dde14e81ac9eeb0d1c34d4f73831a16a40d54f718a0e10827b7c6370ce53db61ba83db0b4e0eaa7b5c24705591cee18e83568d6b1ad439d84c08d4319f435046fb8ebe1bea7b4c18d034d3d9e1b9818b0082008a7b2c45909d53d8e23284c09ec30f647ad47738b02105c1cc46b78d6e1dca551caa5154613aa7afc58900820e527aec3db1eb7169c7ab48ff88e223fa374c0bf062d1ae635c86e880eb058c03a421b843a086c18b4f598ebe1cea1d3c375074d3d5e1ba83a89eab16b47a7c5b504553be60c68ef88c330dd47a7426b84d6161c30c86389df306b42d485b507c91cc677c87309ea717142f54f518e5a1e127a7c5b507513d362d981ac9e9706340d74f498186046a7a3c0bd0235112e225852e9e8b0cbc0bb4f4381e2037c0114f4181b603ac01141778a1205da79fc50709013cf62d88f3b86ea0eb2797cf2f0a4d3ce61ba85b507593cb60af8f2c9e6f06342da81ae9e6b140c225841c8d9f1ddc3674f2b82be3caa396c7950e591d763bb875c9e671e0c3884f318b6a06b235dc6bb0e613cbe3c3874e9e5b142c795c32902f11b9e38b874b0dcd3ca61938f129e4f1304774c7110f061cda370c50b0dc11e4e2a28ee90e1d1a6e33e869a8c1f1e4c3074f258de61dfc3c54f2383ba08aa2a9c5530ab217aa790c5470a9217aa78fc6bd0f1d3c7603b85cf1e251a362ef868d0c221e4e3c987950ec11d9635d87649e373bbc3c2468d8cf614642ef868c9e330c9c1af4f1785b63bb2173c2e705253c560c78191062d3c4e0ee82069dcf19ec2ef8ee69df719e477d4f119dfe0d52787c7050db71e2436d4f0d9dfe0d4a378c7890de13c2e1bb837909d53c26065862109053c1e1ba85ad00ba0ea2782c2471e0524e618e831b12713c0e0ee832b062d3c060ae84ff02d13bfe3c387049dfb0cb4072835a9df713fc342475781da056a2f9c585072d17c62f885510be51c2e3cf83530d7f1afc38546af8d5e1d5c2a24ef98ece1e6a77bc11102b11bbe3b386ee8dd71e543754ef5817a008a779c45909053bc630786870ec61e1e3c487869ddf1e543c946c180ee081a264c7930f361b0435d87850e621a1c26484369ddb0c941af4eeb8656080a774c7810ead3b9e19b85190d223b961ab8ee38f261e5438146e182be026419781788d7b1af43704ee188863b7e288852682ef057c073817686b7057c0bb435986b60b941ac4edd82ba13d418d818102d13b6e11c85e30c213b66160833306b1) (ReplayFast.packedGroup 6 0x37f402b9024a073326c81c8dfd036a38b40e38e61039e3b2465e8cc31d9e02b42178ec0a0770ebc2df4da9826236a281ccc9b207238b40dd81f11cc140e67678c9b17b22f5c0f88e6103aa3b24812903780be015c75b8431198540d62c3819ca067133c252503186563c4a817c093083d032608780c8a05b1364297502b9eba3b02814c4710705409e31b8484a04b16a42be9023875206ac61a819ca04304d46d4501f8b12067280ec32706be406e1828206a03304bc80bc05109261ad635a8720820f02ec034802f06da041c028501581ca401619684258a160d6a20fc41f09a610927f4c03320091d1e11387469a27124c689405180a23fa2809c617095219143a28714a0230b541af500f87ea176a806c33f06c1116e127845aa01711f41cc4d0f8aa2176a3cac7951a1d402631b847ea00f11c409784c0a00b11c41bf5003868e0c5a800cf590e4137a67f284911bd137b66f6870c9fff16b479d4ffd8cc63752146c13b051a12544774ffb81c203227fac57107053fae4c9810512e93f9e24a8dd29fab060c4ca4fd38af60e527c4c24704fd3e1e194835a9a2712446894de98e423d64261474b8e9637646dd81bd1b8d379e24084e10839373626d852e8f2b124c24a8de88be711f42f947898b5216fa3c1cb03160a13aa3c0c5770b7d1dfe2c083948ef30d1415647778b4616fc3518f208ecf3c846f0475f80fe008a3adc6a906cd1d4e35185348d131a24036475189b2120a3a5c74b1b9e06e46df474b8382074c6dc474984421d1e2d781aa8d130f441dc8de6875716d41d5410189ea0402264c67909910da633c8368882b0dcc20a42b386da0aca133c0bf04cd100621e840082d305740b441978cf21a220c3c187032d05ae0ae816a82db05740b6437f86d60dfa1cfc36d073d1a3e33d868e8d0b19e434246878cf21a1a348c67b0d211c361e58dcc8dc71c3437146ff8ea61bfa395c7530ea11c063a9872a8d931c04364473d8e961cf2394c7670e511bce3bf86f28d5b1e2435642f78f120bda393c7890e4d1d063ca87408def1e5437b47458ebe1de2372c7770dc91b363c186cc800f1e0400345458eb61512266c74909991d0e3a284cc8e831d0426646ff8e8e1332356c74309990bde37f82f6800f1ab40034f8582be3faa7c0c5ad07492c1e1e08b069eff0dd47e9445b8cfe116a7bbc3771f111ace1b986b29ebf0d047c2477386e61dca7a6c3731efd3cde02d8f769e6316a47be40c982c2032230fc67f0c3d1a6633e86988d3b19f434e469f8cfa1a7a0d5c18d035506a60c681a887e70ddc1f9417382be05ca0bac15f02e905ee0af817a833b062c0ce439386e60e4a1ccc3730731173634085cc87570dd41d5425183220942231c37908c53bee1918efa872b0dcc1ca439186e60e42085c05b0215127e2d8849e9e0b016c7f34cbd80ae32f26f9c05f1e6d37be1b98f5e882b10541ca4de586160c14156420b804615540d54205840a0bf41054dd789523ba426240b986ea02e26e6c0331fa936f62d68f569a2317142ed43ad8b020eb261ac3451e091df62d785ea8e37134425046d7852a0c5a29ec51f1f010aa62898f86821706341548f4c820f1ac438e406d80da30d40eb8dd7020e01347fa8de4820f01b461a81c31b7a06340eb8dd71ff637340838ff100be16d47988d111bd606ac1448df3044237bc24a813902161b5c38085df0efa14f20d3c71b0f021b0c032410780da30d46f281c31b7a06340eb8dd71ff637340d3806d186a37941e1859306da344409c8493073e1c6c3c086c3020e00040324ff9831a0a7c2d981a8835b06340d681ab052a086a6f5c18d1bd53f561b585691fa90d4678783509fd30db47fc4fc380be3ce223dc47b1f850e0e1b58382834f0a7402d8fe9034d06be02d818d055206ba7f4c21f04423fa27fdc06d03aa30d27f8c18d1fe13fe6249839e9feb012c7fa818d1b793fde0c6829f1e613fd602580491b7a34447f8c29d1e6137c602c8f3a9bd716cc7f846938b8a1a4a37ec5c709d501b661a8deb1be2169c03683af079a1bf27f9c0bb025e04221c0c49d0701127e1ba805d093e0eaa7f1c507090537862d185be8dfb1bf46f04df19bca01b41e08c348dfb15ec2df46d580360292323c7950dfa0bda036cdeb00da0114323805f00ba36f46888c350daa19943358df31be204e4147859f092a185c322877d0e021b5c08546d580be36f461a81bf1bad000e09a80028c8f37ac03686470da93f7e7ef80b08dab375c61a8ff31bae016c6888de5186a1b547f14ff3837e36f236ac28d0da91c461b581470e2101b60368c348e3f063479844898cae0ac2242c48509a21222388c4710066130439b873d0f061d2c388877b070614e432246d1864e080204fc657094d000e027836d09260e7c083871f00061ddc368809e872f0dcc1cb4feb8a1205d27d3c5490bdd3e5627084db094137d618582288da71e0436943ad86e600ec1d64ded8e2211c43c1873709891e4e2e1879299c702ec0844cbd843e3dca24cc5550aae008a1d6c41907290e0624c84ea80db37ac03683ad070237b21d6c56d1be219ac6eb81bf1b7a16a41d68feb1bc932be08a8158961317142f586490ac52c1e0268fe480db01b46f5475987b216fa036c06d07030e047d346d58272167436a43818aee06fc0e88dbd1b9a06342d481ab043e)) (q (ReplayFast.packedGroup 6 0x436448a90df13321bd44ca817f09ea144c46782431a6a25d419d82e11ebe254c4cb85e1064643843484d35867e404237ac99721be266486c891513020c9c27f82430d5241ec3ad905906ce0d944ba88cf056e0b741828965048a1bd44c885012092047c7f585f10bbe34d2870c7970f0e1a1c2e7907d012640723adc2e10eb5437e4c090dd86860c9c1219084a1b343644c050db8642189434250d98dc2090c86bd09d011e114c05b50d58bc20da2869c65107361282868c44f0a0614ba866c08b2199430e16290c2a19f113c2818093211943360408022a197136c21050c98b020e5a863c6ff0f1d43167868684a18708ec1a950c1848a42ba85fc6c500c942f62e990bb86a642e677f8686a16f138421050b58ba60fac859c6870e031c041ff50b187d60ffa857c62520dd42b60768482a157174c1ff50a9848a41be190906f0d09429e2d781a8a13b0cbc84e50a58a3a14ba851c1b51c0d42860d180a30451427e2ef8690a13b141477a509b811e05cc103820101c6425a84cc201212f160c0ce509586861a9419382e106c5424e19184ff2123173c3435059864e08f482c508f8c420a0221bc3eb086d42366e68420a11703b4140460f8bc2183a769c54b1da542261708366899313243485087868642163528364a10701747a3460f8c1e1a42840c33f05ae0d7a83fc915130205f4467507d8ba6263a83dc33f05ae0d8a83cc5b107491cc63988432a0ef14641f5906ca0eb064c10046f58642189406a825f0dea1bcc35e878b02da065c03b85cf040d41ce2f28690a0e3033c0b4506f9e4a097a836c6910e6210da835c28520d30c2c101506788b211fa832c3050405418e03b816ca0c30d0c3538364a0b71aa482d505f9e363bea82ec0f306b5416e16e8366a0b30d041b250578c7e1a3a82ac6a92041412628d8530a04314042984ff58b5206a2380c7010f1d3c9e3c6872908053bd604781789ddb08040f085da9daf00fc3bf4ed38ab2176a764c33f059e3bb2751c05d074d3a1e0a3847100663c9c1c14171806e03fc0af817109d5398602a8ef49c5b030401140bf817e094236ac0550daa04926fec51d0d39330e02c8dbc993709c407d4bd988ea3fd205dcbd901761d1c64d8e2c8e8f015c3a34c9b993606fc0e18e871dae3b225eccbd91c5a326c66181bf1d0d34ce01483cd20511d662bd875899873b5c6618ec899f316248244cc397b238b40e18c9a97b3326c661804717b2398482a8ec920ae3a1c8108f050cd634cc769905919f204ac0e38dfd1e620ebc03286c50d8e11cc7998f59098212a42498ea2a0b3415476490571d0e2f647308c9b1fd2071c6fe4fe9807a3fa282bcc9b17b207447304eb780120672751cea307b23ada82acc9b17b2075473050538b1201048115051807a161c13d819ca09f00ec1c9504d8b1201041cc504380de3dda5ecc0bb044216bc7d380bb044216bc0d580090352326c5ec8bd7209a3b240eb81cf1d0e37f414c82952085413664d80bb17b22f5c76b8e87039637f40ce81ef03ce091c18b83470be1412e139819ca09301041cb503f87ae105281ec57b07ba105281cc041204917ce01f85f2882b00ec20a502b8af640f2810cc9b004a00ac0148dfd19f23fa62be8f7b84e206727b6c05f1ec13b3e02e8f5a9d83169c81c4da987ba16fa65bc3ed0b9915d612382ae8437169c7bf40bb9d9e326c10d80251b523b247bd80bb196e00ec01c80371d4637f467c81b5038e072c2ba8e2d1cc23a1c65e8f05198634cc023902100ca1b147999028817736a476480250012326c8158e61037607440e38e2d1d0e37f42d48f05008200f41d48d331d4633e41448049025602ec03286c50d863ccc369810909163fa47608f6d09263ada7f4c42b1fd23ada815cda91d9200940048c9b205638b40da81bf1bfa3a1c020803d1d4633e48158e2d1936012c0a280650d8a3ccc254866b1da540e61ed8f7e9fd33d7476083f91fd140ae65e8cc3086240ac75b4da98012326c0ea8e611b523adc21584311d8202ac6614da99936073c6fe81d51cc2075c74381c31c5a2f645eb904884373b3c64d8bd917ae40e465b821b1b5237f47bd8ec90386075c0ea83c31c5a3a1c730904b1d6d3dee6d48dfd0afa3dea81bc5a905a606a27bdc3af19360f0475b85a70b7d36a664d83af039e06d47648e2d1b523adc02f8f5a9b530f0464d421b99363dec10d8ec9206e37f40da81cb1c5a3a1c7828da91a6540de64d8bd917ae15f40ce90371a66411c71681bf207e3a1a823c05b204940fe64d8271028a33e281bcc9b026e04ac743827119f1086e64d8bd917ae070c0eb81d5039e38b47438e611bfa40dc0d6c1ef035a151c0ce826503ce086c18b82991ed13dee64d802717b22f5c81f8eb71ef6330c02380650d8a1b348238ec90386075c0ea81cf1c5a3a1c7308dfd2097017c824c5b503de06b2823cc9b00d2411c6fe81b51c5a017c815c42f2055411e2d38c9b004e15f403d83f5207a3a8c1fc8ec1208b0f6c2df503d87b20e527bdcc9b1ef63b2481e8e61197a38b40df8e871daf19b476b4f7b80b2326c0e181d51c5a3dec730503f99362f645eb842b1d8210c4661903f1d92070c0eb81d5039e38b47438e611bfa015c10f8f6903560a5414c854720870674136904183ce0c5a81fd03d0156398281ecc9b17b22f5c0dd81c71c5a) (ReplayFast.packedGroup 6 0x3cc477c82d91fda056c8288af09503071c0e88afc93ef00ac0138a80859b00442b1404f8b2215ac188816105fe058c1008f67228a013c1668a891716009c0dd81d110f22c9c5b68bc90b5e1d1c1d48f37153a0a2456280470272125403286c50d863ccc36984a91fe62f148288ab092830f941a78ae690f306ec0e88b271bd62db242fc5a30bd50b362d1913905fe0c4410085830b8a21e42ed404f8ad6164489c85c505fe0c441008583228a058c0b08f670316135c2728a5d14d2168c7ae8a61059a008c2b1803d033229042408471009e294402986fb14c2057c26f84e514f2128442f404f94c2057c26f84e507521d1c3268a3f14f21284027885f89221ad44fb80cf12810b367ae8a610b46160c008885f14a20ea40ce874705a6094c51f804f059a1bee3308a7c859b29641448a6102c2137c183830d09ca29e425082af1fca0474390812704761bec166485f802229842c184df09ca06748a38a790942124411d81b910be0b7452c51478cca06e452c514582c605847b383af1b7a34cc53083b314b934ce1e683c117091646188816105fe058c2c88d33228a3d9c1005145875e36f41ea914394c20ed452e4d338b220f546994f4f86220c1c0b180a51e9e3dfa8a0c34f15a534ce53885ff0ad51a4e2d586928b2315ac0b081630b2234cc52e8f67200f07245264d3383aa15aa5adc03f1f8d16462c8856a968f01341cf459183aa164256cc16102be00f407c459183a628ec52c8031039206f45268a510b221c342548a4120a229d22c8cdeb14f2164426f84e50e1e3e6c2ff8a710b5e3cdc52284a500a23cec53045978b8a3ea22b5c597169615ac59d81d714a915ae89c8597169615ac5a38ad9069e05840b18b3f0046165c5a5818b031a2be40db8b16967f0dcc1ba83e48ad7165c5a584df09ca450458b8deb16b6450c55f84a50ad60ebc1df83ab168515ae24a8a550ad605840b181cf15f23d9c01e8b3f155634cc7749006a287058426f84e516af0a740928ff109412d1e1d783cb07a22cfc5a3858116ad45060e18a54a27b37ac89dc4a51e7515ae2b4856b167e010457c4f99833208025abc41307291c8e237887c8b2f2a0c0b181610b2e1c8c0118375168629540268373167e0ecc0188f9916ae2cec0a7806496af0dd45a18373167e137c26b84e50cd619945ab847f16b61284237849111211c8e52a818b15f206340da8b16893305840b184988b2f44e418882ff004a44f459f8a55079a165c89d85a90b4e169458b8b4316b608040258b07007a1c8c55586c9227f0514032513b94aa2cfc1e685770b7e0f6c5a1804d1f3244fc0324f99879a1b143618f331f363fb45838b570cba2d6a43cc44d0b7d165e89e8b3f14aa0f34012800f002244e42bb8a83168e3e641fc913b1a222cfc1b5857709ae0c342728b5316be199c3308b5708fe187c5ad857108de12a430b85630b2e21e438785c10d5d44ee2d3914122762d0a8a0c311060e058c2d185a90456029289fc14b15b144f618882ff0082080289dcb47085a2a5a89cc311226f0bfc10346e78dce3e7289ac34f15d544968928b0ea26715bc6995131838e2c2a897c66d162544b614e8fd899c701240958ce2a257058c0525129836a2952893d1270362071c528512795ee06ec5265125838e29b235ac4910d6a3f92829c5b500be414a891c5810afe11fa890c4f31e221a1a88fc6810b9613aa813c4f520e103d607a9026a23b144c33d815d09ea1ab288dc1e3045d4466278907ea22f0fa41f085a71e75445627084db0949444e289898ca2233a6464683b71d510ec61d883c918cd431e33c90c6a21f171c1f94f2581ca0a0a6fbcc391bee070c6e042639e4a098a886c3490463194428f869c845b08c4182822c9f0b039c7c250f7865a43da885c4570e81431e8638686a1f7196487d510981ce1202233c4670e81441e0898158a20b147435183490d3d3bf62828efc9dc73b8c34751038b6606a2873c2e121cd44063548530a1ff015c7b450fd8342085287dc115055d13262ef84c8a1f30d04120835ea1ef03940b9508f8196423a870c34121c143d627d8686a1e70b741b150f180b63da2877c6530d3943b62809048a1d71e1477790e98676427a873c32906c5438e0488f2ca1c3090478b50df8a3a1a8c29850d981ca435e16f815aa0ff0fac20150118a3a14c27eac4b113211bd686b8784869f1bd41a6834f20fe233c84e8fd4869f0d3c15b86f505b20b7c4ba896506660c6486c89950476265c84e891509fe404485d50d9869e0b7c4b282d912ea091415b86f5030224541978f451dea023c4c884ed02e6265c06590aea1af3bbc84f507d866e1a3a1a7c6f5069e26540c08915065e3d1477a808f132213b40b9899701ca0c744b290db0f221afc86b8233047e254c1628f9e869f437c4cc86f50a3a1a8c29885350a06141421d898f1272265c83e90d90f1a1d9487083690c160d3c2db8e891d1619dc2e2857f0bb543862ee85e30d3e0d244a950df8dea0cdc87090e3132a439c18d90dea1cf438c4ca90e5a13a2452871c2330dea060448a832f0dc23bd411f898f09da254c22389970bc20c7483e8ef0a1c3438448a90d78dc2435a870c6f5066e0c6c0c0899521bf427c3cb8787132e13fc8088686a1b313b4281898f132e174c343509f8a32427a808c5cf219e41f237ac981064e))) (q (q (ReplayFast.packedGroup 6 0x2b245268a5103662962550cb13036a2cda536caa114da29a2587cafd147610c454e81cf15252bf62d782211fdd2bde56281cf15792a361108a8c95d729842188a710b5e3fba56cc5b9069d2b2656481cb037e2bda564cb1b036a2bf255acb6d039e2bf2386c1d70e192a865508b27036a2c2a550c1c3039e2bda546c43114e129b652881b7149922360e681d714991c3653481cb1615041e40087bd0302206a03ec5ab0bdd00965368107171e2ea41d780250d8a3ccc3618f9b0e1a2e8444683e4804b1c345d0804d020e2e3c0128b0f006a2ea41d7807d00c922367f68b0717251c360128b8480fb052c5754025820e2e3c5d483af00fa2ecc4468009004a00e401e913914da2ad45468ba107b62ef40a2870d0e321b240e180651656011c7bc821f15412a364468a6d009a00f455a802517520ebc0a28065111a2ea41cd810707ca2e3c01e8ab508e229b40a2804d004a0ebc3628f3317b22b245e9488d951a41445d483af111a2ef403e8bb307b62e84536804d151a2ad40a28107171e11c4564c65d0d6a02ea546c07d17662ea44468bbd14da0f6c5d08107171e15f41d782ff061a2f4c7f6870f1f362c1c5eb8a8d033a19941404a8d975201f45d983db174229b41d78107171e2f4c7f6870f1f362c1c5eb87151eb211bc27284d708fe3fa456c8b71024e06fc2608b2b09262a32446c88d14d92a360858ac8911b16dc4468ba106ea0acc5a3488d820e16dc5d4839b07c9128e2c3904a820f2ea403e8bb307ba2ef45368107151a02b40ea8b4e820f01f45d98ba907ae2e84536804d07ba2ef42c983af02c2137c26b84e502c62f145878f67008216245e78ab5168e075c02b805b16e22a8456484a32096124c0838bd3090611cc4464bcf978a2c3c2c4804100fa2ecc5d48a6d07ba2ef40eb819d04e22dc25e2c07d17662ea453683dd17c92ea65e29135179e2a8402c8ba8979f44d45e28bcf159201745d44bcf94da2f6c0818bc5013601845e78b8f0ad62d1a5edd135178a017c5d4cba917412f3e89a83cd14d92f165e28bbd14da2bac1ea834e978b01f45d98f5d17422bac1a78ba9878229b25c9cbd30cba2f5a159c16102c6063402f802280fb01f45508b9314da0acc5c2cb0f036a073c0e58b2b177a2e5c5b8407d80fa2a345c282b322492e160538b4e856729b41598b2b00fa2a340f881bb169d0ace159805700be2e4c55042b380fa2a3401c818b02c2058c011837517420acc2168aa0856701f45468163007205840c5802306ea2e843a3842b179d01f603b8b8515422ea403e8bdb165501f6536804b033e2f140138b85154206fc5a38b711fd22ad403e805900aa2e84564812b00ca1b0c7cd82b30cca2f5a03ecbc51fd22ad4536802702c2058c7b38b8f07f22bac0b3813d00ca1b14366807c978b29b45878bc517cb073c5de4bdba2722bc610f8af0978b2e145508077178a2cac65e8057009d2f1658781b514d92ea61e98a6c972f3c142d484df09ca017c89e4b93885a2e825c5d04b033a09c42414b85813601dc21d80b0968f2cac0e18bbc965f00240524af182c62bb602b80a495cb13fc191868695bb2d7c0dd8b36959b2d4c0dd8b2e95872d2c1e18b428fb32b0c3e287a103061f62561c7fd158305f43d14a8580be3de253ac4df09ca290602f85b51fe244f251dcb11039e2f024dfc9bf162e075459349bf8376070c5a5449783a22c6a109c2ff0622081c4df804f13ae28fc02c805714a2015452a8311060e28ec538822b04261bec24b4a3b937e013c4eb8a3f0b8a168c05185ee8b23005c00c85a30b2126fe02789d7147e015c5288a55037a29a2255c3bf14c1125e5228a5114c2137c183830d09ca29e415a84ab092e0a3c4df49d7813602ba388c5c50b5e0c1c18685770e223ea432682ae9283194425048798b521e023accf0515991ac679986b1019a0dfa388c18d0b2315dc18684e50b8a158c33586650c3d013e02780b68ad7169c3ac404f8e2216440278a690ad6137c27281bb03a221e45938b6d0b6a3fc489d47118b22013c534856b02c2058c3888f6722611c465ce8a6917160edc4a0449983a22db2027c04f0ad644e418882ff0aee08045428a3b093241145308a710b32058c0b08f6714ba00c41888307086228fc895822b07520a2438886fb14f11c462df83af0922404c53a866b20a229643888a40893329c40b181611ece0c4418385a90b4e169424c8a51045600f41098a4114f2298452e84df09ae1394250848108e212444eb4a858ad62a140278ac30b52169c5604ac38ad62a14188804f060e08bc89c8577208a06ac560c1bb165e2c842188a9495773e347704a8585fe0c44100804f060e2a141d78f31045644aa542cec102c6058417f831104023d9c542804f0ad60c1c55d912b045616a45728ac1009a01245618f37159f07445b24ac195ba1b0c7cd8acf17262e142cc8fe500a22e5c0858ac0959f2b743618f9b0d8a3ccc7f68ba91fda3f945ed8be50b32042c0288ace95cb16a41d4816109be0c1c18684e50cd6197482882af0942056c08e4a85804e00b45424add8296019255dc16302c20bfc18882011ece013c2b58ae1178a2aec38e8f3303a22b743358fed15e12aee5768ec115ca16640b08b47091604742498aba978b3b04572804d02c605847b38ae1005a0c44183812700ca1b1479980a50456) (ReplayFast.packedGroup 6 0x108a5e2c191166d2f063c39090977b3c7c3a14bb38f0e1b6c27f87430d0e01dc2e79030975f133c8654bab863a3b9a5d4c68103c20c5a5d2c32b033618d413f4ba196ea3c025cec19b0c6a0a0a5cbc4ff0d0d2e4e0b082491e052e3e27f832302d23c7c77d4b8581ba03bc0114b759e1e0d5a5b8c385083d2db619a895a96d30cac185826904012d962a38fa696bf16bc5abc05b03552d4e0d082bf1c010bf618582fd04fd2d3e1f3841307c92d1e125861e964f16f45934b4389f613fc49e453d8ca214f259dcabd133d2cde124802296570afc42543878bb2066c2de8635070d2c9e31a8672957f141c1c28abf08fd2c863108284956303b45584b1b84562c441174b1780760fa2589c33312f52c4602b83a8961f3c3c1ac4b0b84960c5a554caa905090996195826520812c2601d8398960706847064af784ca0c5a0bdc0f302f52bc6195850b013205ec575c27104092b7618e8abc959f17a42b14acd83c232da564c3331e212b1635f835495873bec0658621090929c61968a70957f138420d4abd8ba643d255ac0ed09090e1e1c3858a95630e142424aab85960d620d2c5630caa06941564aa986160822553c2690411195632686550ac50aa633d82a884270f341094aa381563d3a550c31d22412a761e58dec95330cf48394a97868e43ea54ac43d22312a4e0bf9026951b0c7c8384a898af636a2541c0332051290619d8a408e870c8c3a14a8189ee436a53ec3cd1fd929e60198bd894eb0cbc77a4a718a1241720bbc32902ed1d662c287588757017c1d54a6d89e22996223852694b337bc1d6820094a303c40bd4a4d864613fc36d878702d2423c77d4a4589ee034419181689483145c82b4a3f8a3a0d1c34e4a3b8c6e120a4fbc0911f0926fe32982ae91ff0cb40bb488d8c6e42b23c1c32b20d209fa3a1c4ff02d5105e28581788817102c20b84ea85db0bb417587428eb300fc80547118b8a1c362d685ea8df7148435545918826176a255c0550149126604985da892f00647d842b3830222da109c14511fd069e1eb8024808b3cbc3434025882637ba001c025000600ac10989bf056607fc027805f0056084c159858303fe013c00481a7033a09c44df805700b6011424b81d515622a245628a9d005204ac0348b9d0b0610c42168bc1175e17142ed83f5082601ec69986cd217d125e0158213137e0acc0ff804f00ae160c00481a7033a09c402d804515862d0c54b8aab15062afc0348431005204ac5a980650b8a1b14366900f00f50ace1598b4b039e2be2159c1d52261084e015821314aa29a40ff9006834f069c0eb81d51675069e24c8b4a805715dc015818b03fe013c00c82b30b4a2c2401581ff0426125c0d38b5303a22dd20d3c02b03fe084c24b804f034e017c2c88057086212aa2c8cacf168512ae54c81d1152d125e33282b3856600ac0ff8213009e016c02e8055034e1644566849708622d0c0dd8b20892f2a5c0dd8a94861b0b4c16f811e85670acc01581ff042616a40d3866d15b90ace01581ff009e00242bb819d04260acc336859105a62b74188830700ae08bc0d442b38aee00ac0ff804f0012067400c821303160c44183830d09ca0abc0d38057035208bc2e285630c62187a0d3c1a7092e2c5a0d3c1bb037e2cea015c1a714aa29340e2802b14b1069e0d38af9225e2a020d3c1cb038e2cec3368b5e8173449c58b912915f1000e0128003095602e40f98a510cda2a8205cc4ab01720acc37d81a7172e2dd40e581f316211bee15980b9095618ec0f986fa834f02e41598ba510f207e42748af109ae137c2728aa3075e12ac0f989f71622069c0e581390eb22dd2159c5a90e92088400c805b0e2206a20d3c04717be069c7f240b983e616a457884ab05661994386805f01721c7a386c4e909be135c272888c856721e457884e909be135c27282b315261e0c54983db085e01b2159c4df0b5221e457884ab09ca072c386837500be1c7c1ed8f3b0566129408a912d153210bc5b4470d8956072c578870d0cda2eac2558af103961c343368431154d223638681cb15261e0e21887828e1b2a642188b648df72c445ef81cb0cca2dd2255c02b095621e45788a3f09be139437d8a4500b6042c7f08a710e1a12841ed842f14c91c3651f85a91e763f84538843114c11bee25585a915e228fc37d871f03522a3453046fb82060c1c18686fb055d12ae0f98a51005719b453e4003804a07cc3868a6d005629a40018a3b148a37ac53c849509be1394252818d02c2058c524813511aa20540aa802305b200fc77c871f22860d3a001c70d14da00ac5348af1147e28ec522805f14c212ac2c98a4900060834575402b8e1a29b451d8af7111a00ac02f8b9d00ae2c3a015c70d14da28ec57b888d161600ac09c804909be13946f58bc9094a29043618065075e0f041d58b9c94833e6c5838f39173928ee0b084df09ca016c0858b56911b073c536870d111a00243a48a3b148229d45814a41885610c403680ab1525223602481cf14da1c344468a4115520514014837307aa13a426f84d709ca0acc3c18593034e0142520c58106e60f540c684e902c2137c26b84e502c600fc15980230f06016c2c98abd0272124c02887211eb23d8c864839908260f9a446c1cf07aa29b426f84e514820f948a0470d83e622343868ab4911b29644468a6894a3)) (q (ReplayFast.packedGroup 6 0x1b028e8c74f0a4d473e2da8562a39b26bc25689a895ef106457b4e21839e06d47104aa995520e4a8e5c6870f0e0cdc38283529c770c6c7c74e0589c2134c2414c5b9c76316c0df8e04a3930c0c17c827ea38f03940ad4ca587fa3292897c18b225d4716848826d169a295c0e18b189c0f0cdc1544b3d9c0e2cf27d9c3251f6505ee196817a84931174124504b983635840e18d489c0f412c0e881d516dd312e6258e06a3870c6c0b5512f831e080a834c4f309de226a7fdc31d225d11862e780028193118406445798af215f413f4a1f8af60e5a47bc8f711ea12d450f48f7897612b447b4aa980822aa2625d069189606f40e98c42989741a462581b918d502360468022849309247fd40c98492032249fc4f309ea13c449f51c183021ee24a2c4f309ea13bc4a251bf85f21a8288cc9830302245a835c32b20d50ace15988cd02fe244a159c18305652c262c0839095ef1604584404381d2010a136c26d15ed400e33e8247200536fe0aa827102b130de61b8dd91b7e06dc0e791189bb330dc0eb81c1223136fe61981c31b7530de61b8dbf0366072c88c4dbf9c2a06d46354c379bb236fc0df8c3695530cac01d803f1551381e8df8e011c0e075c62051bfa37e31740e08c54a37f070c0df8e3ca0af015402b9056a37b13cc27889a0a37713cc2788a1a966f3c5459b8316a2570c748958da8882f024420b51b9857e253a8dbc50914e946d600a800901fd454e3179152a3670cdc4da425b82ce096a8d8c207007a425a8c4cf4102b52e5e19186db0f0e1d0c5cb8077231146be54c8f1b9e362af259dc98912da0c641ac87050f0e2cec4d951ad8222068c1585141a28225ea8d5c50902f13d2e02d8f4a9f1b3e345135141a282235a8d4c5090901025604a80e302e5301631280d518093e9e2d18fa6859b128c2c382cca34f064400f8017023a0ad28d2c15d12393d3e7a78352812f142c0718096a3471c2c52051a1863a0ae4540919f9dfe3e7a8cec6372115466e197842494a31424197809514a146660db8c8c92870c9c83d4361819e250a12fc33f06c105d618c825e812f025c0ba51978e064656777914ea3270c74343515f98ba0efc62c461b8b62186a587c2c7161e2a32780d15f1e01464610085c5231f160c2ed518d8ca23f6a8c5c6530d410a4e15e8292a313173c10251878cb23f6a8c2c2331dcd2f4e19b8bd28c67120424186330729460e2ab855d0bd5460631284f701a641ba8bfc2bd04b545b67808efb019645b24a1c0d3128545f61908abca2f7457478f8a80958b0c8c5625179858e432c5464ac58f2e1e7c12b8ac4a2ef195c33a436185ae0d828bac5df0bc627822f6c5470bd93ee60828fb8a2e709341574cb7868e32da8b8c5a70ac545be7778a98a2db1884779516b857225ea12bc32304ad3ee619d863f1f7229028b4c1a304510bc60ee8f13040600e410cc57d0339085e10c82f1042d459e32b811509122a1425351658afa081279fcf3f09c23e4212bc6db0f0e3c0412b8efaa2c718cc3178acea2c316a4588515f84b23bea8aec31f09f203540b450af89fe0354857515b8e0a456619983549e3b0c8c27f86db0f0e1d0c78e86868c9f193c2df51578082407a36ec6dd0de6096a8aac341047a0d828a9c6330ac5065e27f8323032e1d0a8a8c4db083918b61bc837308fd18a601c803704f914e631685390c51453e19b909e959f179c567514d801203e2243c50708461384243514b8bbe369a5eccbd914020b0c47c5149858633fa8a3c7851df545162168cc0a28715f42bc8282a28304144d6513d88b23cfe1c28f3e97a72f4c34841e58d02079289dc4590a0e0e1423f5139a262016c11451358a0e3bca585c67f161544c611782290b5e0ea27b2c5071ec9305e6128c19036e305a440c8811106008a079c6370a1203ca877c34721dd03ce0798ef2898f131c343512f866e0d5a896c797213d44ae77f8356a2533bfc77d51278a0e106a263c4c70d2144960e68e06832f1b8c0cb5121867a26d288ccc43185e073462550fb89c613542405007a00e30746a581c31ae5432e7878354a14713e48655091a122373c8518c5ca12342440e181cf1b7141b628c906ca1eb11bc70150db89f20c6c865c0d102d142fe8328360a15b318c70681b51ba9424661881b71881423e1cc904d00760802839c5550ab617aa838c5af0bd941a60e881d503763852622c1b9188918c61918f0088bf117c3258631168d41761da8c8097670c8c5d95057848e0aaa7f0c0771fc1065e3c88196a0972cf452d81d314d52cf652b8b3d03ae2d32822cb3d163206fc52b502983420b0c70050278616080277ccef918a5403e2d980570355402e80581cb037e34da805cc190366305a803d007038206fc61250079aa2075c60c4ff384d20c5a7f6ce1b18a6072c6e24fe18d7a1d0a7d8c2470ca60ab27c6c5d314313de602d87489ec7429c881869a9ebb11bc738417b8a1205ea7a7c7031dde2f5a79cc4fb07f61a1a797d1031be63da402d84a69df330fc0db8c96834b091c5d28c350cfe069277ac33305820d526f6c31b1dcd2c860658b2097b30b2c15f88f0941f2f645074da9863a1a1265bc6590d412f9628b8a98834b091c61a83450d0206925efc63701da0a0a5edc07704112f660d089de97af14648394bd3958a1e7a5e7c1130746129a5e4c4d109c2) (ReplayFast.packedGroup 6 0x305c0e781c31a6d109e2f082a882df05bc2b241018e0a1b6c3c381011df509661958f03175217ba053c0a704b2322a205c49d20f10a9e1d782838706159212cc3cd1d2d029e1d983c118fd01461c185a5207619843328c730cc219940538d2f027201241418cb5004e01943308665014e34bc12c8e7b092604e4153865d1d1a0e0c36186c71f363d6429c80510982386c2cc84271d160f74741874722890a0e330866504b239ec153903d1d0645143308665054e40f474182831c3632f43a38e430c023a2a141c1b51bbe06ec0f88e4284b3198433282a70cba029c697813907b2096481583f500920e0c1418e83207e3b0465a8cc1004e01a403286c50d9a01ea141c6610b4a19743328383054e029c1ec8d2f02720964815843b05060e5c5bf8b8308161034234847a88170a9c1c183d90cc2197433280a71a5e04e412c83970b4a40ac14184790a0e2dfc5c18429081611a624e83a488530e0c2d2842120f23d6c1f6864b092d0a0e697813904b20e5c2838ef307490966746803f00820a0c0ab8cf51bbe0964474442788ca11cc1cb803f19e9029e15386650cc2029c73d83d9093d029e15386650cba198474683830b6e042c70d854108ca11cc67a803f072e0f740538e83196a11b423485a1031201341b68b8116fa35f429a814b0a4a14b421586c51d1610a4216842719821d043b085d51c861834111856d0be201f432985c10d6e188c50745d5846602da2a0c6610cca01340858e1b054e150439f86c91afa052c2968cb5207a029e741842d1982029c2ea45418cc219940858e1b0cca19842a085d58376390a2a0c2a70cc219942d28a891d0610b46608d7d0296131429280ab1d0514b6013806485fb04e424984c0854f198433282a71c8639c432e8e8d18e629f438c86c9005a0bf40dd8e1b0a82012429645418a820192153c6610cca39c432e8e8d18e629f438c86c9005a0bf41538d2f0272012403242a7854e0e0c2b28f8307c115962d285be854f0e0c2d285bf0cc21994738865d1d1a31cc53e87151eb21c3c7cd82fd1eba0e0c1ed8e7b054e14e42608e1b0a8304e4296c10b1a5d0a9e639804d14fa1c6436487150ee215c45bf8b830b4a122c2498d2f0216386c0da8ddf0a8200f40ce825304ee09a40f3862b062e1854153865b06921a5c74586d50a591506639802d227e33d229cc5a11f5d14b62188cc0870705bc2bd857d0b7a19942d286610706378c1e683b31c2e30fc32b81b31fda322c02f83a8870705bc2bd82fd8cca19848f78e70832b04d460541879a76352c0da8c1c806b00d40c3416fa17e16f417e8a150cc2197433285bd0afa15ec17e816f058a3d74330865d0cca16f42be857b05fa05bc1628ddf0cc2197433285bd0afa15ec17e816f058a08ec0ca82fd0af615dc2be85650cca19743308e8d1ce23a2472183830e261c543ae87710c4e15042ea83fd07ee3b140568cb482df15944f8816f057e47d4505416f9d1a39c46ef8f5d006a14e40b7838285fb42fc2bd85770afa16f42b286650cba169433085b705fa260429689370d1a0afc4f149378a5a19842d286650b7a15f485f898104760b147218ddf13fe24dc70d49ff96221c7c8818cc11cf608842188e8a926f06d4639452d8b7a194c32b90bf130218ec4cc834f132608ec77142fd8aca14b48fa89ff05fa094c34682c311e62f7c5098dc10ba628441958093041114b612985650a5a1a3415f82cb23ea23b2373c7970f0e2b92346ce711d12377c2e980350dcd14b611d8283019647247928bdf0a5a0ccc346834f063a2e82495cedd03022dd2346c937057e3d72296c52d0d1a28148fa892a940b13cc76e818114071b6c36fc74f1dc11a368fa8a088a5b18ec36f86570ca228145068dc10ba6280c296843b0d191b7e8fb86530a3a24ac34f85dd0dbe0d3c31846df863a1b7c37187650f22184455e843b0a5a280a8fbc54b0cb647d61238ba49dc70cdc28b8ee31ff547ce2819048a3e3140c86f4f5d9eba3a328f7c3cd18e547b6280847ea3d706cc6244ed598ae0ecc62c4ea5819612126f1cde318fd385e70b8c3f036631ca70bcfed18fe0eac1d98c8a9bb71384269847e9b833a9476a4c399b8230e463681b3189937066ed81cb037e37026edcddb036a385a8f4c50708fd378e6f181cb1ce142fe2bb857d0cca198412190be9d8b01b476282551d05375e2378dd6a29b00548a650bf864e42fa7eec09304860812752c46f1d4914b62818fdd0a59479e2808ef2a3cb002c00491888dfb448c2ed86810df93ee61228fb8a117091c168908aa3c70ae41a951e18b4e0e928efc31f02d1477602b8f729d6f06a47b485471d6d3ec61698fb0a21314248844aa399862a8a5a1c4f316852f5e19e8bd695270c7c54951378622000c2e791368d630dac35850c7863a431a84dc32f21350e2602a8fbc808b13cc022424987120924011416b863605aa8edc7bd02fe1e9a804c9211c5b05fc46d40f58c6e18b407a90091c5a12124e1c337066a0ccc4e151d984fe17cc13e51d789e613d43f051d5822a027a0d7c1af0ce547068e087fc90e338dc43884ad10dd010e0cc804297bf0b7c5ef4e37896612e4448420b831a082a0b5d0cb02d5032606c80c89c1f20040c087bc988b311470781bb18c931160e88c449c07315c70181bf1c6d474e289850f13611b0652687430616)))) (q (q (q (ReplayFast.packedGroup 6 0x62c30d876f0ac62eec55785ad0c2e29e43c98bb68d8700c45cd871317620dd4340867f0316161c2b185ad126d189e0188b9b0e261d1c5d840f59e422eda018c0f50062189c3618bb0926f17dc5db46c38d0219f43618b4903e62ed42fb8bb711de2c940e18a668e8f2dac0eb8a668d870754533462781ea106c2be86150afa00c449b80f507360014340867f03162ed436185630b4a16a45dd8b250aca189c54381f1169206ec53346278ade189c3878f9b1fc91b0e01880f5176a1b0c5db8937083619f43a381f1150e0ff42ef888a8e8f00c407a8bb50d862edc2fd8b488d871a042d189e280631a0433e803110be00c407a841b09521d1c5df86c30c0e2d32361c67d0d86283a3a3c0310e8e283407a841b0952180c59681c314dd1d1e01887470d020c4c184867d0bd617c42d782288e8f1d1c5158b19146307545294a2b838606f452b4a0f885a2a7a018c42b01ea24dc20d84a917a2283c5e180310c0e2d52018c4a917a215bc00281f1151e00c431387190d9229cc0268065085a2a9465e8b31037e2ddc7f48ab9027a2bba507c42b01ea106c254860317a124de07a841b0d02283c5c6857d126e283c5c680f517121a0433e85f910be2e52507c0f5171210ac2168b9515361d1c58f81c314bd24de2ed8b9090db18145a446fba31e2ed2313c0310c4d12a6340918e842710ac5e840f581ea0e6c002867f07ca12a45c68a6b009a1bec2c3905121f62acc31c8213028a11c413981570d6a2dbc5e581bf02162ca237dc0f509522e345358005178e11bc53e870f0e2a3e6c7ac8b0705fa2f2c563810b165206fc49b8b6e895312a452f81c303aa2c7c5a08a0d03e62e542fb8b90895328ec07a867f147a12a42e8c58720a209cc87d8638895303d41cd83e5147628f4002867f09aa138c23f84a90b9e160c0f9876f0ba229dc44d846f037a21bc52985970bfe29ca2e8c67d03aa2ab4109814505c22a7437d8b608953138c26a847f01ea0e6c1f28593147628f41b680050952174453b81d516b11746367846f10da28bc2e8860514ad17462b481d514fa2d842e8870f0cc61abc30b8b5c8d9f29bc0ea8b508953138c26a847f01ea0e6c1f280050cfa12a45ea8a6f08de070c5188b2d141a177c5e844a989c6135423f80f507360f9451d8a3d0952283c3678a76941f001427384d508de28bc2e98a0f145512a650686970bee28345f18663095128f659e8a5b03e6070c3ae8b1d0bee28345bb4a3b8b2603d41cd83e5000a139c26a82b703ae07040e98b3d14be294c44d81f3147641440f890fb1486108c51e847107fa28aa51dca5f056e29dc2378a3b148e042c3394a3b8276405a50ac5b3142706fc5944a11869e2b7a507c1f108452836340867d11df0884838489b94de07cc52b476f807a3dea3aecb7303ae29ba367c1c3166503d62be86cf0eba113430a85bb031619fc340857d0ac6007424b84d50022086407a867d0bd623bc506889b0bbe1dba44dcb9517a211bc43e85d31135283650686610cba2fa2506cbe70cce2fb2477c39b09ba19f4271863b0922128425485df115112a60028b9517a22f84016856f160e1c7479984a915062f748288ab88edf19f444588b51142174c5c8847108de2adc8288bd48ed72d540dd8b308ebb0c4c3ae80ab0afa37841848f7d0b5208ac3678005069e2b6c8ee81bb15ad1d762be8de1000a0d3c577843115211b3e2be86cf0c2a07cc2268a571e62294c0dc876a8d9f29bc52f856f0d9e1d7453b8a5f0afa0e6c00286810cfe137426a84e3031618ec23f84a108de124451688910b76158a3b5ca5b0cda29fa367ca5f000a4144521866b0cba296c53d84911d0d185634085da800b18543b5852d0b4a16a48ab83af19f2001426e8309061e138c3678fe901da0ab4250876f11de0f0453d48ef8782292c52d8a530922053414588ee8edf298c59181bf16cd1dae00285f48837139c26a841d03fe106a367c4d509c628ea30ac615000a29ac1e08b9e8c2b00141ea83bf14c5009e0d38dee800b18545068713075e062c1ea8b8d0b12455c6f789ff165216640f981a7177e00142b68027178d16663898598834f139c26a81f303e21082002c3d50e2628345c6852d0b5a2f0c26e83750316135434084e7062a162430d8bcb13fe2ca42c683af19f237bc8ab81a7082a2efc54585c3004e00145e3402784e606fc5b74005804e062423283f504a6185c315876b0ede1abc367800500f518565068a5f0a5a16b453983af0e2629ac2fe8a670a5a16b453985890e2629ac1898301034e105430a8206941b0f2c38983cd14d51c4e0c5857d0e25282e2da805f14130fa47ab4a058c122d124ffc6810cfe0dd48e749e38cfa17aa4e8c6090bfa2d522c8c6810c121814533859114dd1506340867d0a8124de3318bcc8b3314b45a685ad178624dc54581ff0b3124de29685ad17862d34189830100ee081c0d3860117611d7653d866114fd1c4e340867f06ea45c2361c2230be11a5e30a8a728d1b177c4e8464b8bee2dda313c3fd1f39188e340867d0e1918562fb81f314dd17d62fa8a5f07822e1a2fac3b3079a298a2eac2b311ae17064c4817d123916762ff8bb68b3317ec5df4565964a014c5cd45418b5a17d2296c6810cfe062c1b985890ac5127e22385d300891276194817288db11bc2b8862a88d312442ce86448853) (ReplayFast.packedGroup 6 0xdcc1e983c11d1d062614c86d681eb03d468084951b1d03d624984911a1100c62168cb8804f17142f685da804b08dc30740058062009c012818916d60014232904d034e2d2407a81d3176103d6012802700620014232904d034e2d240c48b6b0a5a16a40dc8b24800b0094013818916d600c4296800501ea2ec438985a50b522e6c5dd85650d6a053c53340f5804a009c0c48b6b006214b400280f520a22abc0a381c1176e16b42d785ab1736159435a8bba8383009c012818903822daa07ac025004e06245b580310a5a455c12980051772159c07a8bb7038317dc0e9841b1769062601380250062455c129852d0b12001426a84e304e61dbc5dc8483155e413423981a7169206245d885670b3a03d62d685af0b562e6c2b280f517750626018915704e616243b784d509c6120c67c85bb0a5900960e0803122ae009431b81888383009401891570c6e33e2012c031004a16243b784d509c6120c0e04025806200940e0ccf9031311348264025806214b48ab8253000a119401283dd07ae062452d8b6f16f22d9c2b3804d01ea2dec2d981c316390626018802507ba14b40c485b3043e075c0e08a52843f00c429685b3142629aa0c4c031004a0f7429240258062455c2968025031210bc10f8f6f03ae00c429685ab004a0c4c1808589082a1a5c103421f885e2dcc7b785ab0c950626018802508ca14b42c680050e26168c2d285a9043e296c5b38b7316ee2dec58e836d0b862c1c0c4871d16f215b430b86b6843f0c3c18485a50b520ab410f84dd09c612845298a7b14c60a2c2488a06843f16a42d2821f037e013459a814f0d6910be5b78a6b142a3dba20dc1f316910b361918f1115c9084e1698f6e81eb185c7f2876d0c55009e20d8031004e0b3407a82130e2616640f98bbe842700c42968ba3173e07cc2d48595168903d6013841b01ea2e8c0f98a0481eb03d421d80310426069c254904c859b00c4013841b0a5a29bc53181f30e2616b44e88a6a81eb03d401380310a5a0b342cc8b9f168a168c3008ba6859b03d40138a05042700c429685ad13a103d6013841b03e62e8c5378b730e26075c5df4027883610ec018852d073603d401381f30426168c1f340f58d0200c41b9867f0b1203d47d4852d0b52274416640f5806214b42c480f514ae16443008a6b0b4629ca07ac0f50c1218043b580310a5a168c24b40f5806214b48ab80f5085e2d3207ac5a301e9106e20d85410b1d15a60498dee8a8300c420d852d0e26168c531842b14e514967b79156883700c429686030836181c2fc8b4d0b462d5220dc43b006214b401381a7209a12a42fc852507ce16b420d45258b4616a45bb81bf1661139e3b78fe2895300c42c4804109aa138c5c5442f86260c541848b3d03aa471220dc6030bf22f0a166c42b178503d62158b54806303d421d80310e26282c20d80310e260b3407a842f0c062d3424bc1bb165110be20d80310e260b3407a80050316125c5c68b29005a15bc1fb81891f3a1c3c0df8b6f0ba22f1c2738bc3085e166c25444e786ea1a0433f867d0b5a3c842b1442f953e10bc5e144a9971a15bc1b5843b00b212a45e185c30d5e185c5e585b1141112a61118540892f185420dc4e700630b34018841b173e125c2da8ba2892f00c420d8b9f059a1a0433e81d503862d1459188ef0bee2e9a20dc031170e03d421d841b000a1a0433f818b0afa14945d183f70bf22e9c2d1856307c221aa166c031059a1c4c24b8b4501ea10ec20d860709522e8a24bc2cd00621c4c07a86810cfa07cc5d185f90ad10b3607a8031059a2e7c292860317450b3624b82cd14d5149607a843b083612a224bc37501ea10ec20d86810cfe1354271818b092e18545c68bc307ee16b42b18587178e11fc237843b09ba1354574852f0a4a28d230ac60301e9163e3018a6a892f17e407ac0310c2a03d4535871314c503d630a803101ea2e7c24b866d1759125e018858f0b7600c45b3818b0cfe1a042be85630022008400e8497006207440df8b45164608fc105458f9efa087e5b385a9037e2c8a07ac6150e262e3407a858f16de06fc5948713150a087c54f8047031627fc2c38bc716de00b4002814f0c85163e07a87130c2a2e3400285d1178e29f423787151eb22f3433e835d0d562ba4290814b098903d638986150c462f0c07a858f0bf62d3230ac0310c2a186c5c386231729186e30a861b0c4e00c453146278c4629ca30dc61501ea00c430d8ba70b1e00c43028b45141a070c591461b805a185407a858f000a19f430d85d10c462f743028be316aa0d7457786ab029614846eb461b8c2a188c0eb8b768c2b03d42fb858e8ba319fc2e8458f8062139c5d18a630b1e2e7c2dac1f3168a1a0433e85ff174e1df42cac1bb1645163e0f98b450b06185453181bb16461134798456990be2e9a273c18b0e260b345df858303e627fc5a68b29037629aa166c6810cfa1c3427381f317222f442c781f314de00b400286810cfe062c3ae81c3165a16d438f8f37059a0a2414f8acb17aa02ec24a901289cf062c27389ff0b061b3a273c4e71632070c44d44e7837a28c207ac68108361bec313803117361c4c5d880f5164a017c2fb8bb70e9221b207ac03117361b0c5dc8b8909ce1c4c5d8867d0bee03d2273c713176216540c4856906d60dd4002868109ce19fc18a84dd09aa)) (q (ReplayFast.packedGroup 6 0x39c30d46c38042004419786c28d9f024420e46c3811e46dc07e81728d6f2bac80e46b5887e41fa321c09102f518b60be8b0e8c370dcc1bc91a88c2b0b3c80645ed848e0d1c4df45ab9ba2370c0dd8c3c8b3b0b840ad4595863a43122b2c3211e1a2a022afcf0f02d1150618e8ef48a4b06ec64e43df985a06d46ac43638bda0c3c1b1886309e60f7c1b98379032e1f1c884885b15021e3c3958ee110c50d8e1ef8253061e15542a680190022157c1b9837905c206741b181970fb6442444a86390c4a35e46a181c50366359c6aa823d03550d8e170852506861a9419383628a4b13cc2ce83df064215042b28513032e1494293874f0f0e2a0434287d50c42165455e87ce8acb065c3f245418a9a0f7c12982e106ea157c1b98379221218e42a088a10c4a12b46bc88a905764754427454187be0de41b991090a2615041ef84f306421a1430a878e8a83189440743df834e0f7c2d581a70bda0f7c429883702ee039480a886f034e21ac2ad854d06e6176c2e985651b090f7e2f68801032e0b841ef830f1082471c3ed43df8886065c30d87bd06e60dd41ef855b0a9a0de488486e11b3a176c33385408c37065c30d82e10aaa153400c80110c8643e48e381ab0c59190e2ad854d0f82438422687bf0bb61f3c12182370ba6358a316c19d030f402c0c3461b86520c943e045ed8c360c74187837706e60de4316884109e6065c2f687c1107a442428786430e9e1e1c34385cf093e20e42858099084518b631686af858a1a5e11d83588c970c3c40d462d8c360c3c1b983790e0a1e1c316864b1082442454088948c9718b4384872b0e0a1e1c30d85ed06f213cc6d486211f9a190c2878891150220f2321c87106ea0dcc293843b07c118b6384872b0bda065c18787db0fae13cc28785f48c3717b40cb830f06e643643ed87d709e6186c38287871b5218842568ab50fa9186e18e861b0c4f0afc8ac461b85be186c313823b1ff5189e1238197034e15542a680190022189c3e5887702be0cb4072867d0c46408c13e46278bda0c740cb830f06ea0dcc8e383e10fb61f5c226850f093e1f3a311c3471f61186e2f68197061e0dcc1bc884b0f86212488484ad108d17b62f6837523aa11d4311861b104d188e18e8197061e0dcc1bc87db22122cac44a91590e0a1e1c54090d91081186e15f851309e60c748ac87090c2b1cac2fac4430a4d17b61ba91d50ff11746289907c8b6b08f4794430f834e0c3a2d9c451069d16ae0cb87ca8b3b069c402459b86823e8a2ccc5050a61163e8ed881a834f0ebc2aa854d06ea0dcc0d385bf0adf0f041ea83cd1d21159e1d983bf18f1069e0d3859906e60dd41d983cb0ade320a0d3c599034e156c2a683750ace122c1d984b30b1e165444185db115a174c64245678b32069c2ad854d06ea0ecc2cd858f0b2a176c2b38c848b370dd42cc83b30796320c644837306f2166c23f84cf054e12822cdc59908de203a2ccc37306ea0ebc2aa854d18ea0efc2df8c788b1f38dc45184af112915be33380a68acf21fc2e988a488eb147c2b741a786e60dd42fa81a708ea0ecc1e08a5d0acd161e1e58c8288eb069c1b983750bea11d4530856688eb069c1b983750bea34cc1e684751d2d159e23a80a68acb11c466b454186e636046ca8d990ba61c8a23ac37706f214a429584ea832f065c1ba837308ea15046bf83bf1b0515060cb83b3032e0dd423a83cb1b1911d61d785550a9a16fa234c74508d1069e0d3837506e611d224bc3cf20b911d62178c75077231da217c3c5076632020d3c3cd034d106e23a8630880708e439d421f89fe1c045724197843e10bc0cb830f04e62252187c80506ea0dcc22883e0832f0c3c21781970806141c0088021003a006444088af0ab6153483985db0ba6452a0cbc42f0806133c0cb856f1145100e1b983790835065e1b984970ec610bc2b28805064613fc2ad854d00420064008801d032e113444085db07d62af42e9878d0f1e1ca435e84030c6201dc06584850c6e40d459f82050b6e08cc3094197885e159c2328565064613fc0ae86790ab615341ba8541032e0fac2ed8abd0ba61e14755848d0e81159e217850d061e146445785670adf0dd41bc89408acf1454451442f8aca13fc76f8567085e20141b9874f0db61e1c3a18ae500ee173c226841e8acf087c2b3874f0db61e1c3a183fd15c9159e2b284ff1dbd10be2b284ff085e149c2868566885f087c1b9874f085e125c43e456786ea0de4293850f0a2621fc4a0888a843f15bc2b2821f100a13fc1b98567092e1d3c76f85868acf16642c78565043e159c44a4599900a11342b745958a0e18b22c7c56509fe163c28885270e9e164636d87870c6211cc77d45678ace21f22c7c56f0aca087c2c388048acf0c8c27f849f157a174c2658700843f159c10f83730a5214ac5718ae11e15161e19184ff00420064008801d089a42d4440456f8aca159e1b98d808acb14944024365864a0d922a0c895032e220a296c33706a9149621d837306ea0f82254c3fb1b09125e36d8787158618c220dc41b08fd11d678f8ae4885f1b6c3c3863108ea3bea187c37306f21404187841b89020f5e31080cb171d0c3e1b9837923d90c2603b8bbd15c909ce2378471171d087e1b98d8a832f0ddc1b983790a0e11fc893841d0c42173c03b81968383311470141a786ea) (ReplayFast.packedGroup 6 0x84438147e582fa0c6427f91788fc31b6c3c386311e121a123edc505202107b60f681fd062d1f2e28e85f08f8710fc1b447bd80d600dc00847a78ca628fa3bac059074d14ce281844f0a651d463a890208ed7171c03783f280230044730475f80224792124c01104911d760088bc48e1f00448c4470d80222cda380c01117091b0e00891528d730044567468d8022458a0d2c0110349165e00885968cab004432a464b80223d02314c0111e8517ae00890cc8ac700447da455b80223ea2274c0110ac5008e008802289cf3d5c2a883f2881b147c328869881c303842ad8def081a101c27380b7016232f46a740e19bde0fbc203840d09d2010467c91570c5203847b385eb1bde101c2068059016118a667c8def09c2455c31b8fe28bd700146108d8d03aa075c0e18d5d1ade353c0d680570161139e0cf8def09c2010467c858909ce156c61081bf1ade3fa42518fe28ab700446f783ed22ae16240c585a70ac6117c1d244e7a00e128c273435d807a409201ac03506ba00142ad8aff039e296a2adc005039a075c52744758f1e1af454943bb8572456201ac47507760d74002855b14b6293c141866714f629dc12a85eb0b5216fc2bd803514bd17ae0028a4f14b606cc529455b88ea0d74002855b15aa0d3c1e683c1160215ac582455b8ab615ec2df85a9039606d458e455b8396156c508458f800a163c52d81c5149d163e00281c703a22bfa2adcb63079a296a271c66704fd11d60028b0d06ba2dbc0e58a6a86bb0eec23a858f14d60014586867d0bd62d341ae86ab0cc614845748bcb029617d45cf84e3036a2ca2271c4dd09c6156a2fac04d078237a22f5c005038e2c322c7c58f036e0eec331858f0bd60d3c0e78a4a8bd7137427183bf07aa294c2ad8a628b1f001456a834f000a0f54527455b9fe2156a2b9c6690905156e25283aa8a9b0014189830104020eb438744758cda0eea236c5e30bbe2772211c5e30d1900d630b857308da1dd435c80348777001458a83bb1706072c53f43bb8022001458a86810cfe137426a84e314fe073c0da8bcd1672063478285a915a2158c335857b17d22e6423f828308de0f345f684a5092a28b21bcc011068a07741238c351726058c89b86290046415c8b44377808240c480f408d8022020c0464375802202243af4129825233fc60e812b19a104a67cb8bff0252302a1b9cc6718d60eec634430f91ee0c3a1b3c0110b06165a1b1c00d1fad0c3e5108a25096223e2010d119133d0076825801d184a06ec6a8401d83aa06f460c4011861e206c00e8367061e206c2f5801100421d341b184f50be90d8e187881b06ea41a4008801d06c60dcc1bc91090fc10dd6010874d061e206c2f580110be900860109195104d041e18c90c280230c3c00e881b00220d9c41340119036008400886e106ea0dcc19b875d0ed60f942db909f0bbe1e6c3b2823b0c210046008830f020d0b563c7872b1dc108467778bd68417077411f822e834f0c641638354803b069c00e864a832f147434c401d803a00860088800803b163c402870d004211d400885eb0ab6153400e85db032e023c11f9030804311d4010874d0eaa3bbc35f820b229e20c2105cbd7080622d2010c475002214442908021003a475c29386ab0f85008638085f4803b11341bb4019863614b2008c30f103611d400c830f1036144400840198d860c3c21187d705aa0082008c7ed048600442118019003a02942f18237197d008640d91db0486156c2a6808f21c612742ed901d0ede0812008c0210032004400e820b0fda0844361858f861e206c2c787a7236e1f2a108c6c304860dd41b9882715321e5c36d9089042219840d383e5069d084612188210bc20c9c69a87f901361f6c211837506f2084431f88150942133c2ce8a75015e032c3de8077064605b2361c70d0d86090c2ad854d011e438c2ed82e120391b0e12183270ab61534386808f21c6176c80d86c28fb70c3c40d84ed09e613d453a87e08d87090c2ad854d011e438c30d86c3093a176c57547cf867e1f3a167c2cf1ed515562898a98884f0cf421342d5884615543ed8341047a077416a8b1a8fb7008400c8011003a082a3ebc341047a3c8a108ce65042238c23eac08f04011f3e16785748f9712ec407476d987219b46ff8c9d038e398a3a5cef9036a073c71443df87be351a0e4c74b0eda07140e481b11c291db63b681b322491f1e1a1869a8f87108c1ba8d91085636c23e0cebf1d7617fc72a470f86261c3a3dfc09308391e4e37085da8efb36ec6e381bb18651db670081b71c791dae0d3834e85ab0b547af475d887a202230ac3250c291d1e3a78ede8e8b0cec15446cf87f20fdc654437786ee0dcc367472384860c9c830471d9b0232946ca470f800a080a386c71d0f7917ae28988268847156c2aa84230bd5166e11e859a8d9f142c367461b86520d7a211c30f08ea206a0cbc61b10421fcc0cb83210f7a127c404861b06ee0dcc048850b084610742e7843b0089186e3d38183100111d61b384750e190d9e39184750e8a186c23a855b0aaa008400c82e106ce09040ac85ef0e1d1d1639184750d4a186e707861b102a12b4407472386c62082389c3430e251c760cb88208e2b0f0c63b47138d4a439a387cf7502491c363d384b510291c0627984f1110d1bee21f83eb1e4d1b5e31b8ab48c37))) (q (q (ReplayFast.packedGroup 6 0x95c3a786010a4d09be27a87050e121b6c3c3872b15261d0c3da80770a1e149c259843b1e721ebc79f87b081a71ee4069881d0fde06048bd880a81a7153c2b08639003e003c07f80170f7206340c588ab107e224c31280d519ca339c67d82c5036e33cc3368cf6802f005c2ab8778802f155c13e87b9069a1a3c31d80d305a609bc3db87ab06662b041a680d305a60adc18d800f003e005c43880f90c420aaa137c68f0c76155c13e87b9103a05f41a680d305a60adc007801f002e03e4155862104de19a45c7855f0fea220a347c5570f722b04347855704fa1ee43f4881c8feb146c42547e9869a034c16982b70636003c00f801701f20aac310826f0cd221c45f58bed06623c52155c34d01a606440c5828505f20aac1a680d305a61fa200bc34d01a6146c00b850108b218dc7798f4709491a3e13e87b906360d3406982d30ca21a3c3f4883d11611fa627f82b7031e062c3f4884d04760ccc400816b0656173c5ed47e9856e0cac2af468f8aae2b043dc45578f720c6c1a6855701a60b7c4278823103a1a3c896455784fa146c351865110950aae351823084fb09f428e834d001e007c0c8818b01a61a8c155869d0aae1fa432f902101f20cac14247e98aae1de61a680d30656209a2abc27d0d46147400f801721de04941a6855701a50aae1a680d3003e005c351851d21de0494155855785be0562155c2f9069a034c351851d001e007c0c8818b104e0aac32f8285204203e2155c6a30a3a212a13ec8230f7209f440e82b7069a034c18d83370aae0aac34787968aaf1ee413e855710391a3e27f819103161e1c3428621065609fa32dc44f10ad155e15b834d01a606340c8818b1022145c2ab82ad0ef247243f4862120be2a622abc2bf0fe90aae31d868f0a2e204213ec81d0f720aac1a680d305be208c19b84ff0636063c0c8818b065609fc13e862101961a142ca878f04661af4831820085570d340698557031a005c00f8561032221bc32d82d3104e0be408e82aa90df1ee4560886e8abf0cdc2af48838322062c06580d1050a18dc44e486f869a034c43787b906362044427882306aa1c0c7778a410fe9157e18d8191031613fc4388b210abd21be0c682d310de0ac2440c32b041121fe2798ee090fb1b6c549484990920bbc8c04877848a4602438d12906a9219e18d90cb21b521462898690908f0b741af483b88a23f123eec6910bf2149a3d4c7dd186116ae2d587a91c1606d463047dd837e36e2230c18f03220c9c8978461062d1ece8e088168f53071c0d88c508f432144069854f0ac220ec31c800f003e03f43ee87a90f661edc312818d0316211c2818f870f42301406a8ce5036a339a423c7b70aba153c0c6818b0bb61ec42e98e2b1bf606d464c47dd90a2034c3ee883b001e007c07e87d10aae153c2df818d031621160a0814b17f230040db8bfa908705040a5814d17fd21060a0814b026a2fd241dc01701a61aa487685571e7614d43ee854f001e1f44227834f072a029a3eec0d30aae153c0c6818b0fa216fc21447d188a23eea3d6d12f09320802069d09d0fba219c428854f001e007c2b080f70f5a18e442080d3108a20ea069c84301a6033c3e8484399b6189440547ad803e214400780f70f5a214442387a28f5b140486f918310ce337c66c87ad108633523d6c8670316332c2808851031a19b4333866119a23bcc66d87ad10de0954158883290df005c00f811c908715742a785fd0bee334c66b844f0bb51f764338851001e007c3db8843213a03dc3ee80cf10de140486f88b12306177c66c486f90ce211444b4867a13a219c3dc817d0ff9219e42887a29083214442087b2909715742ab869d10961a6242fc337232e430a42ac83522fa215242bc503211910a62148c171aa206d469f48538572214a3bcc18d03221de2428c85f0aae153c007801710ee214422885350cda0f9c1f485371f9e3cea428c85f10e221dc17088350aae153c00780170ac216fc42885b910ce1a8c28e90df0fb6408429b886f0f8a3d5c31c88570ade3012433c55d0a9e219c43e844f230621542ed85df0ba63b1a43ec85110ce460c2ef84411d7921de2ab854f031a062c61b85bf08a23eec3fe486f801e007c43748718aae153c0c6818b10ca0b847dd845110e1217e42f881c90df140428280fe90bf1fbc11d831d0aae153c0c6818b10be1fd416c886f10e316fc61b486f831a0b642448811058a06440c584510a6a30dc3518051109e208c15690c30a2e0d14381916f0fd121b60c6818b10d7371c431ce01036a315242fc2c5063a0ccc86185650e06202c777850121be43a4411485b8a02437a429cb9722b518fe3c386db0642095c7808dde852718fc149484f866e208a425c3490bdd21265408eff034d211e3dc80cf0fdd21163dc87ef22f62072420c7a90f6e45ec3d0483d84763b9a3cacd130f2920e615d82c51089122608a84888f3b1e7484f4837863e05f48bc48318a3e46323d6c831057a0ae43d648318f520b0441a4827801e007c0c8818b04fe09f431b80f8904310ac6104293848a0a4a21bc43f086d165e2d38df0845f08bc2cb822890370f441dc8eb0902b159c63a480f8dae37bc5ef48098736115425048058d461f6a400c31d21720d5a1b3c1dd04523c4c1b382008abf0c6c2af80188ff31b6c3c3916c8fe7120c5ad847e8fdb) (ReplayFast.packedGroup 6 0xbf441187b323090886137822085fb1e8477e8016854b377463781b51c310a663678ca28443063c0c5808f04410a5638e86cf0951088e3a58ef91b8a070c6fc40d3831a062c06983de84430cbc104421d89e620020f7c18d03161df43bc8862835b1b0c0d6401d803a19b46b58c2d037635620d6c5090c523bca070d0a722061a6205dc337213e08ec385407983321d72034c2a505460c5a033c3d90be500a66158af515e600a46d181d51ad2075c6bd81c31aae073c6a281f3017617dc6d782210083429c14a8299006707bc8204029985603840d6806900ce30ac0148d890082337401985a900f232f465c8047043a1b143638f331eb20fec6bd81cb1a8a3df41d783db1b1e11c417e84311a123de46d7421d8052088c6c4407980ce30ac0148d890082337401980791972011c10e87190d92088e1e68064843b01e4615821d01760fec6bd81cb1a8a07fc057421d9856010466e80292266362203cc06900ce30ac0148d89008233740198ec11b1e0edc02680650d8a3ccc53c821c80d330ac5798d9b044635ec0e58d4500d201e402b882b007202da03cc0b500d3010466e80291b1230ac6cd83c9044635ec0e58d4500ce00cc65e81f1197232b4023806907f201943628f330d9a3e7403c853b0d61088e6158f051a1201240148d890792019c0208cdd006601943628f3314f20d72033cc2b008233740a1812b1af63c1468440419856019c6cd80291b1200b41e480411a1201241118d451fd241446bd8db3026e15c403286c51e663e741fb83f9017607fc6564223839603861118d7a80833c146bd85a900822d5a033c0e10b5230ac1d583db00cd0eae61580e109160eac2d4806781ea3c140338b5687f700a46c4866b14fa36ca1aec66b1b65038607082238cda36da070cc2b1af603846c78041150908766d986671b6d03866158d7b0b520e6c0708b571a1204dc0ac84a711a9038661580679af601065798af5039607446a28d69007a086410e82691e0500a661580290082368c0708d451fd235ec579803f00ce342441681ac80cf00a40208da301c235147f48d7b15e6040c0df8d5706ba015c03381d11ad106b60df8d5681c301046d180e10ad6363a070c0411b46071c0da8d691aae32f42d48cb915120382020c029008235ec01881ad1a8900c62c4876e805300a46d18af3185600c46c782231a8a159c0e18d56844700a46d181ad839e30aa020c1d7185500c661580291b4600c40eb8d7a806300a46d1859319ba30ac1ea80311ad22bcc0e78d450082128c6d984732032070c6848d5700b606b2018cc2b005207546d14029844635a40148d8f18563db44304029805232e401883fb1b3500c60148030844730ac0148223197215ec21583dd1bc215ac6d784311b1d10ae65c8d9b085a214a111c0291972088c684805d1b1e03841fdc57b07ba37842188dae844700a408180671a8a088c0da8d56844732e42d4805f1512363c070c42d1b35019e00481f100ce01842d48a890161019e0f881f30736169c1ec902b151233e40708f7080533374033805500b2015c6848c2b1b1e355c0958029109e0f044378fa50a71019e57988551a8a3d846c7882f1aae33746158029028a0f044328d6903e607c405d8cad10de1b1436680ab1b3610ac1fd8daf00f6088c03380a490df012c032486590aa35146158af3105e21860dd8d5690ab21546ab8cbd1ad2071c6154855836a30aa429cf611b1d213e02a805901e9133627d83eb09990a9e33882a70ced213648f8a811231212e0b085eb226d20fe1be821e8df713ec2e986fb0d0d045628f81149073436484d477984661de20f6c00503d9159e002905286bb00141ae44978782159a217c3cd085d0f1e1e3849690670af47dc4115822a461a2c7c58f208920be0029038905b0014823482b800a4092244c2d9091120a61939154904f05f486d42cf867e0b3a40ec50120cd17b616985ec8f4f0164551476b8d461e9a207c40f0ed520462eb8acc9017001457d46b180661ac2264c51909911fd65848aa884cb001413241a585a606920d6c005035909b6002826c8fd30adc6ec47d585be46723dbc2d922ed1eae127861e8c730d0c3528230801f003c31c818f031608cc3d787b304661eac19587a0801f003c31cc2330f6d003e31c87d504661eac19587ef047208cc3d5832b0316063c3d780170f7220bc41687b1001e20a23eac6390f8b08dc4154639831e062c119823b0c721ebc3e287d5012621941008b9709fe0cac3a78ee10f4221823eac7d50aba153c2ed47d58316063c3d787c5040a3bac03b809310ca1d0c371879110a91ede19387aa8c7306343eb86390cfa460a3dac349062d1ec618d88528f5f0cbc3ea47ad8a26127a3d5c55d0a9e063c0c587ac82d713f40b54779831a062c347c77d0362071c6214175857209140ba463f85a609fa31cc341047a11822b0c31b1255157e3a78a6c8aaf20e441a82bf10650aae6a98d41036e368213ec2d922cd09be2ae854f0f25034e0c6818b003f10a43368186801f1ee427a87ef031a003c00f818b01a6049c0678b0f01ee332c0d88ccc81a70634069826f09121e8a137c2d90f45034e0c6819101a6194c1a391a705b20ab2069c8230fde1ee442791d301a6005c18d834d031609f438286db1dba032c13782d90d5618fa13ecac50d2213d418d835506ae)) (q (ReplayFast.packedGroup 6 0x12d4048836d1f0a1e92176c5d306d60dc41b783ff0e521e34176868686db204c256880c85eb2174256885884bb0db47a2836d04ba2032148c2b90531097686c851309e619e41b8836f0fe22a043c28eef0e820bcc84f40c981ca032487b837502260552081c36b06e20bcc17582f50fe21ffc54086250f0a1e2c37b86f30e6611dc065815b02aa0adc16c81030aca09743fb81b105210db63d284bd09762034284851309e619e41b8836f08020b9417983370e821e14342862110061ffc89d8f2b06da201a200c5090b323cac03b8a710fe2200c19084f306d6427c3cb87270f0e100434285eb100d166628984f30cf20dc41b785990e061c1438487410f0e1cac17586850c42200c3ff913b03062994403459994e21fc43ff8183034d145e0c187fe882318e43ff4405888e1c021b6c07708090a9e40c81778a2e05dc36784af100505de15385a502ee21a442d8858854f05dc15388250a3a4152153c177113e226433c82a70fa61a9c28e815d06da223c7dd843b0a62140c43d85150d190a9e0bb86a90fb620920bbc4110a2e0a9c3678803101a1eec0bb85988a2f0db440942a786da1044153850d0a2e415444742a78c52104417086a90cf61b3c0ae837106de200c40f82a709fe18843af462986da1b3c40988030b3312dc3d2436d86da10462d287fe86db146c1b686a90b310db61b586cf06da10441fa86290d52362c8768f4d1b4a0f5461646298caa104436787c90c5221ca32ac43f08231aa41b6851b0d9e0dac6c5853121da14d420883910d6621ec2c28cdf08e636d21b6d09d0b4a1ffc3d0836d0c7222243f188b30d9e1c9443a436d8f42195435c86cf06d91ae60ae82f30d721f321b6c5df0a3219ec1b6836f0ae21cbc2198441069d195632a87df09fa22123d0c51b0b4a1ffc28191008ebf1d048a346c3831e008c1c684808b4b42743af86cf104a169436187c88b4b057419b87a109fe16923d0c8730d871104361475f8ebe14743518533100d1e7627b88008efb00d427546c38a320db41b786c28ef30e941d3854700120e52380c36b06de1c0235cc36d06de10fc28c86b9213d1d7e367836b06de200c2228701103d169633d837106de16923aec2391dcd169628c85a48c530dac1b786288e4b174c1b5836f088a087a367c6cf0d9a209440f831d0e4a201c3a5cabd0e6346543c24725903e1b34412867b0d9e0dc41b7844b0a1a453c3cb909d0f76057427f86ac8e3308e418e843f0e1f178c1b4470b82fa219a380c31d09f6174c859453b848e0b4454b4309870a14ec3108abf1bb6173c1848f908da310fc83646cf8fa21ffa366c4510ea51b1631086870b9e2afa361d14f0d73177c39846b18a0a14ba34cc4fb0ba62002202c67906d60dc41b784fb0e821c942e984048d1b0dac1b8836f09f61d0439290aa8897140c225465589fe13ec3e6464b8ba62b92314c5d3043d17ae310913a8b4b1bfc3ce458f864a3eb22c4c1910ae915fe426890e8ae30dbc1b886ac8acf0c8c022453b8a0e2e3c77d80cb0f1e3f846f34299863a2b246d44295852a0a62234c4131611108e63181bf1c190a2e24a84911a49014e29d86670cda16ec2d285a90b46108c1a780291aa636b46bb80531fca185c14584690e41128e01180f701fa02148d544238b7616942d485a3069e108c25144e3807a0862211c4e30fae108a2aec32f02f1153e15d90c08a7716ec2d485a70a760d3c6a7453b8a76169c33681bf1ade16ec1a7453b8b4e16ec1a78c2089d3319c0dc8c46894716ec2db84e90a76128c2a745578e121cac3818eef066e144c27987dd0439153e41e914f12720c743cd909d139e1d9451984431db5128e274853b04761a2c2dd85a3107a128c49c909d0d5514ee2dd898089d316ec27489808a730d242a744e98a7616ec2d485a3047614e427485110aae0c742798f8f06620cd42a789528aaf16ec4cb454f847e3c8a29dc5bb088613a44cc45398b762662274c5bb0b4a168c263899489c71a943e344c78d46065a254c7610ec63bbc3c384c68947177c11f8e6689331cf43bd44619a4a124469641ad8afe171c05c400f801e06b2218c00f109510b600787bc86f3003c1bc4375801e0dd2046c00f0119004600780108857003c3af4249801e0922180c00f0e1d0bf60078700855b003c35c41ef801e1a320d2c00f034906460078654831f003c325418d801e18a20c5c00f0bd502e600784e88047003c011401786920d1c0d4400f855a0bf405c823b002e06340c5800f039206444368667058a09fc3f740b9802e15742a782ad0172063c24c912e81730c041568017031a062c00781c905fa20d43338017031a062c05c81ef0b1e16ac78a855704aa0d1421587a886030ab400b818d0316003c0e482fd0322138a156c32b05f2005c18084610316063400781c905fa064433082ad0aae07ba215c23b0f89003e00782fd002e06340c5866d21210fee0b38cb0838f071c62943c9837630fa1d5c1b9038a30ba17ec00f05f90d763358dd085fb005c0c6818b2159088622680b6831f005c0c7818b0da106de6fb81b71c4e06d464941b7839e06dc62640d3865a105a00bc243002e1ff200fc01f07bd005e069801705fa08843d9426f888613cc77840178f46060c40b826f100a005a137c22104de1ff400b87d910461ee41198dec84df1ff411087b90636) (ReplayFast.packedGroup 6 0xca4840863909e2210c17280f3084e2162172c2e50bca1fba434c17b0c7213c476f84f10e9e1e1c213886890e7231c25e895290e30b74315486f91b612f44cc486d936e45f44b848638646218a434c9210c9626da431c321121d216625d89aa9087210c3a6884d8a2229b2424c5df12bd210e77788c717ae236a04cc32f0131027e04f87e2810f141c04344cd8cf21332417c2c710911c564268f2e8dd3181c37441239086048a13bc2770e291dee195877a8b1f0cfc2c7429386760a4a3efc3190fbd145e1928516847b3d7c0ee8341047a44dc193882e8ff30c8c3fc47d1863621c2012c33d0049040619181008527041414947518a021d421bcc32b06f11dc619a833712bd1ab6160885882f7110c0bd4683858e0c645e942eb84762aaa0bdc17b0fa20bac4aa91bd10c626822b1c4bb13350bae0bd87d105d616944ae42eb82f61f442b184f105d63b822b1c33511b211ae11c821d8ba60872175c7550d7e217212cc1df03c20fca0bdc7d1237614444c180ef931619e41f585270e9e1e1c39385d3157a192c2b88a9521621a0c175891312c601dc356817b08d6261206ec15f068e196428f8cb70cfa091c80180ef01ba09642b185af02321dc2433c913151a258a432c20f0c8d218e288831d06e12186195862a90bb08d45554859863645623e8c8590306234446387d111b1216615988cd10ab12ec8db898490a72f5c1918f1a8c6b117c31a80b88ffb198c252462b8f0e18aa211c4231c86386c0dd8c728847108c0e887fc909f09f4797484d950a3fe414e84a68c57424c31547db89e21f6a425c443084d1fc66f78a5904051d7e08781130e3a3e543af4099a33602643f8412b825634ba41ac563040120be1368200905b15dc8b245ef9fde17ba415c51f196d20962ff8d968f73077c03a45ef8f7217ba411c2070b06176a40fc15b0eb20f9240cc06d102e31a40da8e12902f072c8f548139d9e1282406c23d03ba0c9c84c85b48247048c5fb81471839201e2a38d0e900b2f2425048039ca61ba475d85ff1d7d1ba62fd86051d791ae60b086e88b373bb4102455b89e613c448041e586820c9c7c5859b0d72154c79081e50ab51ae61a081dd22623e2c00a86b88fff12ec4ab47fd8372314a3fbc5bb07cd1fd626887a1210612823f8c2010ede160e103858304010b963f791bd05c91fbe4d189b712e21fae288857085cb144c154874505ca25dc24f897c86db257c4ae894d06da25522aec1df0ab9027e54285a916ae027a3f1cdf30cc216a47a584a68fbf0c8418f89328fbb0f541e58c768fb7111c21347d986460da23ebc32301ad1f4e7ec8f928fa3178c15347cd872216143fa47c988b2128402e8fda8f8f0cdc199897e8d970b5454043d7a2760f5c89e4007800e1b2a3e2c4a50942044c6de47bd99f208123ddc03f02a91ee60f082068f6b19f40ee87b48f67174c8c947ad9bde15ec61b47a98bee365a2e5c5cb0f4b01cc1f9469d8a921a7403ec07d0d3d1e8e8ea861909111e8626890328ef70c2c5534771848e0ad22ebc5d90bae02e238ac0051fe50f1e88883c70e2a3a3a3afc56300e916ee2dd85bd01711d768ab903508fd1cf688f88108e6718646618f22810b021438e43bb86320eea38ec1130e391cae50d8a171502279a392c4bb1309119e22c850711190ffe3c2878d0e520fac23383fe8e3b043c01143a387460f82389cf1b0aa9107619e841c8abb021403a84d30ab91c2615e8876838f071c6e24701802a002407e412b825633d2126c24d0569192632482ac8d9f0c643ae46c58a261002360c5e3086d1ae62a9825082df05bc33b468d847a077419385b50402160c3b79157090919562e78bc8812b0cbc04a464185c23d7a315c6db0d81151631587710a8900a68a789b0800f00a400345458052151214ac2950e3918a609c8d0a8bd713fc54645a5863a035a2ccc51106e115c6190849e8aaf1b1434245438d4a416229fc329210d145e1a186a521e50d9e1238a4c849f3c4c1008367049e07b2285d19f15791306194908488ef1a94844441d8bca10f483b4411823e33f2202c2df1739100619b82391dca2a62151c4410b723b6a090c7050805030e15180c302410dd611c855708050dc611c83351f1d048602d812086df110c2ef8e0686d7155c7fd42f5847a0bb616e8fb2854f0c7411c836881af144424f4029903e00a415384f502ba19e428882ed01ad0bce31b913a85db0bb401482a702fe06041b8836f0ffe20943d282e10a2644743cb8a991ebe1faa176c029054e05fc0c087ff212a1e9212ec243211105de11c8800805305dc0148818834f0cbc1ad4103889a3cfa014c7bb0052207a06bc57108864742043c385089a376c20e402984ba021c01487a509762032014c0290f4a12d44098639104900a601485170f4900a641280d7005212f43d240d78f4a12d4409402994e2119427986790a8614fc2458651005219043bd873d098214443f887ff1dc20dc41b7874d0eaa1d0435f82f3034d021e12e8087104a1c4c3ff408784ba101404340979f4211da043c2ed101a0bb404384f30a220d3433c837106de201c80a87f115021e140818740810f0bd420882f5111221a428580971e5a3e1c04380d705c2441c01142f585ea1c4c45384ad113d0bb64fb880684bb09741b5880709e6144c21e82ec86db0c843d6436b9026))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ae050911a82670b1c0be8926826304c40a48133182504c663781311a55240616c8cae91ef113455f48ef889a02c2470c3531f3e0cdc4f048b9a2761f12032c3af00c922d66fa82b491670c0c117c30b049608ba3a5c23f03ba20e229cc99f131214e43a589b29163020438e8158915f0cdc8d148ad857e02ea455c4e302b522963608f5122f914e64c480270a72174c4d94539936a22940ee823f107226cc48e831d157a08ec1f5843f0f1a087c1b4876506f6177430985390b6e16e44ca853d1f860f92454c2bf12f5229e1a3918a914b256c38c89b291470b7c3ab489f868e3dac2ba8b5f0d41036606c80e90045214e7f78f74804f009c46b889f0486427435490590d1617c42ef88531cce08dc470485391b222dc42988c6913f009c46b872311b5009e46b889f004d1b461f585df0da1228628a910a8df70c7437d489f919a2364468831d157a1e14777889f229e236a44fc31d157a1e3439485d309f61474351902111a610fc858837d0d9a0d3a44ec519235d226e08f8d2291331ad4394878d15c9225e16288b8912b14042414893831608123f0c3230fc108b611683a4912308fc789488f8c023682446d04d0411222e74c83cd191922267bf80b4845b1dd411648158ade205243ec06d1922073c75e442f885e3a6a116c5ad0c3208b2313c3e90b4e0f82013c8d70c4e234435482430e46416446c85d31ad636ac0138db10c0217fc6ce8da508a21e062bb85db0aa21e02313c8d911ae234443e876b119a0c7455e87910d7e189c465488782be0cbc3da48858d464432441c651098d21f646d88d9119a23443a5c31d0e9521ee875864a90ef2aec8ac486d896a21b2438c32b06cd21b6077826b1339219e5eb89c486cf0b4c1b3484d9eea188c5af85ec89830c9483d446d9db225f2078c03d0d72008a077c0ef030614440788a6c88d70cd423540ef88da215428b80ee88db09ac236884c88eb0c9c843446d84d603bc25a83430486130448d896b08ea11b44d742e59f9629d212fc32704861a9412f40ef81de0b92264ceef0aa903be26480ee81fb1ae407e42e584d60b9242ac26b109b12d44c340ef81de12d413584bb236e26922afc2c3046e346a172c4b5136103be13591d309e20b94159844301dd0b9625a82e488db218c55e42e584d616948e984f10abe047c236824114da0b9448d446d8be211b4419cd07027230a22d2c17f1235157e135855f0ac70b5c7af455f8be211b416b83799aee053c61442e790662442172c74f0db62a3419389af10e225aa135c1e504d623420d2c1a5062a0de2135c2e50abe1694172855f0ac60b9c0f281dd011e0cbc11f82070b9e1484355826b0e8a21344d0426b83ba023c197823f040e1ebc2e28799000a057c1a28657186a0c5c791886704d60624338484d83060b2c5504745866625da31dca031525157e2b182e503ca0b9c31d89170a42008427a89a10abe25dc55d85408abf13d42908021047e268c33e83791406157a31dc1e5122e158c29081e505ce008427a836e8ac70b9c0f2898285cf0b9c17283410482158a173c63b03ca0b9a31dc1e511a2079431c89a305ca09041a08563127e0b9412081e508863b842ef874f0e8a1b6c4bb8ec90abf245c5468966899313c40c1836e83cb079417284c90abe0acc2d2c53d0bce1eba2afc55f03ca23342d288d88993157c0f282e511b62364466831d0a2613c43d9849f0f0a0acc777808f065e29d42e88173099e18ec43687f483cb18e42af844711b2174c17282410006236446d832705ea420446488cb03ca0c842644809901210ca2afc55f109a03c42af47af865e023c11f8f130f5e176a078c7550d7e03c23d7c32f03ba023c2c1479983ba1eba2afc55f10aa1e62426c183109921b61a2815f065e0774047823f034a1ebc1278173000a00f405186b9094503c60c182ea81bf03c406f88698142028c011424f868a057c19781dd011e08fc127820a90cf0cbc0ee808f047e29443d790971e251e662af8799056621323ccc2e5047e157c15984f10e9e1d5435f82eb0f311fbe874897286f30b4c1bc47998db6262c4898bb310cd157e17283410482157c2b1c61b05ba09040ee87d68abf18e42af82e5136e247c289817f14da0bd43a7887d12dd157e17282410abe05fc22385d3000618e4490832705ea4204431891103ca132619d809b0991157e31c855f1242144c24f82f510c5157e31c82f50abe144c436847512e1157e19382411e3a157a172c17b0c720b92173c8d102fe245a172c2e505ce2342172c2e705ca05fc48b91b70ac50b9e17388c705ca0b9c0bf890d236e1ffa3c9c8490d210b9e17388db10d205ec121808f13ae1072173c2e710d205ec1948243011e46dc24e908112fe1fbc16e86b716d22e943c9855103521be611b902885cf144c172886902f615543cc86f9097604d40a6833d0652090c53a808f236e4204267849d135225e43fa91af0c760b9a434c86905c921d611b8b0290d321a446d88b70a26236419191ae90d305fc42cc921123e111c2e985130049210e0ef80a48fdf26dc4d589710e1225fa3ebc329011e1ebc8d8849c887b16b405c436d864e090c84042e586da0b940bd863913450db61728955237a212a154c44305510b9621e87d705ca05ec31c88c706da03cc3ff47d785ca25743eb890c85cb05ec121817b10d2) (ReplayFast.packedGroup 6 0xbc06981810a421874233891905be110c427827d12220afc0d080711c2500be01780c901b900be0178511019a110c2138371063a26da066c4f5013a29c4296402f805e033406ec6c30a590336195842501ba110c04e8239066a14442938f8f0eaa0c7435f846d11b1027627984ef135101ee25d88da800f001c125402f8a3e194441882f308b215743e484a11e8e3d6c1094007800e262c33c84f3005e09ac4c180c90ba6244c572815d0f0a1e3c777872d0aaa2634328851f088e14442f183eb10121bfa017c5210c3a119c4c284430bc600bc35585f11d8601c625c844d069d00be04985e30a421874233898505be117c328853b12e612e41a7844d11de2f3c1d0815b014a43c40b18071034220647128e230d2a09da003c2991226262c191800704d6260c22385d3093e132c10f837b0dae09cc4c2400793160a6448983f509ea1fec28884430a4e178c3a6874f06561bac36d83670c621d0c4b982370342032c0178339042a085c2ae81db013a261403d80cd000d0a6606482988a8b024c10244738d8611ca296c58b123d11ce48b821d123d108618d86c48533034c135424b929a0406321810112ba092c28b895f06da253c86c890d05be0a6443d89548533090c049901d0b9e43ac572424b92a2060448688ff019215844ab41018c860404125895f0a26257419282df21b20db4121890d129e18ac19d87970f25092e28b81018842190c4ae89510ee20c7419584f30fce257c289810112ae03b431b87d51c0a1014845830b0496253c8dc8aa1053214b45e985cf0b8615b438185dd0b9a3bbc05c85d10b1a18f42a24101863a43644868101095a14b44ac827d23711086321847312b90e8688a87a1094e10841d085d688e7254418e832b09e611cc4ab86372116253c8dc887688e725442398561895a2562239c0c90a7624344a78333237208ec3e884730ac11fe61b7895e8c87253432188c710da1fe406988de8ff321b44ae84f321c6243425d89570a0e3b8425d89570e9e1fe425a89588c87231c32182b310da2544486895d0976255c28382eb0e0a1fe4421464390da190c3ff48df82fe243230ec0d30ba909462268556826f1874128412b8256050c09b8cc8825b3054639812d180d22e611b85b90c2119563a18ae500ee195244fc2d30ca6227a44ec3eb223a1234219488b8bca0aa242fc31d06d1214e22187489087210c226885f10a6238a42fc4b5097a2732421c84311ce238c18488538966237a421c4b5097a276c18489cc8fbb13d45014749830238ea380c44d06111b0e18d818109ea187a35cc4f309ea24a230fc5110b83110c1b8458b89e62aec201455d8c6e44d229cc5070ff110f628f853d0ca207bc45c43fb8a0e1b0a1efcd5b07f633a2131ca810c4a035413140f1848603c44c442e59f4e378215ac3470ca60b64086c10d22e503c64b680f113650a8e18c885f136903c611f8b6d01e208fc18c8233058a0d4c2b287050e0e1b843c3876512b6269c48e8ae51df6173c31088f705462652078c24301e104ce190889c81e303c4119853913a204cc4fd89f513d227f418e84fb0d72472a099c23f01e208cc099853913a226cc4cf832109f61a1c3c886bf11c22622099c53913a23e3418c88e10e0a1e1c15a8a810ba628dc51a91b702650ad629c89d1017628e20facc87192a0ed463e4187801a002409240f1848608fc07882b503e214e44e881270cfa023c0fa808b03d2061c7b985a9002a016c0d480f7025219b40c484df21dd061e09385d5030e19b41ef42b581e219f429c8127011e07d40f481f10baa10a415a89cf03120b8a15acae71492073c569417982f21f744454179878a0f441e98c7881e308fc29c8843133e26cc2e985c101e2049c0bc82b50a72049c19791b702e6138c3808f7318710ad6332866d05ca0b8a14acc27028a335a078c53913a205e407889b3133e174c4df40f18a72049c17183470ca603c442185c1065e46dc53a8173099e1c043a486a083cf331409c8bf681e30a540558539024e0b8c329834702f219f442185c1065e46dc53a855d02e613442678fcb0e021a8433482b503ce03c215ac70104120c2c0f082b50c3e395c7de803f0942162c21e48438a7227441198b3a8d73174c4fd42958a72049c1718347047e05e433e82950b8202c419791b702e61c0442182090d7200f425142958a7208fc14a8a8507ce2654031885313c732341df8c80852b05e42149157052a267a4eec03f072926fe636814b1ae9214e222899e8b8b002c59741798b8a08fc29c8807024e0b8c0bc8fef114d05e640385c5047e14e409382e310a619b433e81f703d6173c001818903e6133c0bc85d50851197e34f869b09b2133c32f84828b8b07cc4df85770bb6171429c823f024e27747b980150012048c38091b701ed27764ee8539024e46dc2ea818693bb14e44e88123024e03ec380818714ea052c09a84cf1816229c7a349bf83e6201c29c8127137e46dc4e749d185920b2c4f449bf847e07cc09381f7137e06ac3808173139f17547e449bf83e630da492c0bd1f55223611d823713911b3e00480f689fb2c24446425984b213aa099c33709fa08e4367817d0266249c18c8f4e8d9f08e43678ded124d13f64e98925137613f441b49a5822204340c54941866e2f5c49fc79f12731afc083493780b60562499c2431a69)) (q (ReplayFast.packedGroup 6 0x255c4ae8a810c4a12b43c589590de624040ba894e81bb26844aa899b095a08e48d0899d120225da066c96712de1c6412540079226001c48680c901b9001e0649119000e033418083191236111c29e891f0bba08ec1b44301923613c4487853b0abe247c11d82bf066606e618e90bc819b032488c80070372033448641b98a1e122c22384f1047e07741a4891f0ba62b743c2878d096618ac3968729122a2a54858807706f602bc04d80a101460ce421b8301031e0f942ee866d0cbd001e0038912820f02040ee823f03ca1c746df8eea800f248419b914f0f3e1afc083890f0372246c003823f03ca0b7c458855a8373122c451862a81931b84489863d0b4a1b842ae8093063a243411c85e304de173c2b087ff07f6032425981b912290fee33e851f08b220c408781130b0e0fea3ffc91923422444480862a8ac31b8431e8093121e001c3ff80ed020615823ffc6e10c7a243c03f862a8c7b1694049823f04420d3c37084b9123210f431e45a58dc2244c29086e10aba1aac18e8921066e177c84f84430f2e1e6c3cf87870eca1afc2d285f1121a08e476d8f9f03ae327a2d2c31d09e61a1c2e786e1012608fc81885a483cf21040f34263863e098a27ed04f09f91fee27b90c08faf090c3eb46c586321b12019c00500651ab60be86ac83cb022c0f24329865243e203fc48b00fd1fd619389328f3308fc3cc4137849626ea077c25301dd00961298024818f031c09b410184a604023f3c12710d91f1e26787f48f6b06044c547b387c2165c1f44169805e247c50181688f273bdc011474d90d244e2387c70f12c9087610e815a8c5718ac48d454f81aa153a392c2e121f11c3e48a899713220d3c8bd46ff8e3e4242375c71d02a91b5e19a895c8d8b0ccc8f146958bc62122321c4b9130918f625980c884af1b6c12b915d135118d64b88555049518ae25689188bd30cdc2e8c93f229d170e22689808b0f058c2c3410d8ca604320f1cee108b2078a2c6c4f50b1910f622c843c8b4b041c2c5458d8ee21444429458b8b16258a086c2d9235a0d1408680228b17060448745878a0e13ac1f783fa871b03ac1c684848adf143c44e456d83020eea2b0c4b3069d157e4b98181122115764c58181123d156e0ac80af01421c72064c0c9130d14b6074815a89df0cec36844cb866625f224bc2df08be194429e85e90bce0ab431a91430ce511ce3e3835688db117c328853d164e0ab2233c71f075216a41f341e38fc21d3a0a9ce69194206ec71a409d88da094c0a981e3013a08bc2ad84430a22119a04ec25302a608fc290846d0d56078c6b5823b119901c604e807088db094c17a815288cf149c3a78787119a23443d988d883c7094c0a9886d03c608be33e834917260cac11f8093045e44dc3da422f8656077411f8093010607941038583045e008a0f1c4b50a42094c0a982f510da1aac19581dd047e024c10385cf08ce11945388d6b0476444c4c581e3122611242b3446788ce094c0a9823f0a420bd4355823b1ad5119e129815305ea1c92213c8d50966233a0f1c98513020bcc4c3407184d601c2041c1e301420fbc0418074874311347c8422f814608ba0eacc0b03aa34a21b3c8150ade125c2c343399eaa37c2174c4d1216d04b60ee8098825704ac096427791da0afc47941e5847e07741958f9881df0094125815301de0792082c2fd02e503be082851711b62f943cb878701de22dc13b88d10c96236213bc8b705ba236457282430126173c80e41e5820a03bc159410583ca09dc0bf82dd0916090c1b6811f122204142af427783ca438c43641e58306148430e885482a7092c012815303ca145c077809d04e6236446d88b70fb6109c468843b08920c24467427389e613d446141e5896a00920dcc44d16e1054e012824b096a2334077850f116e00bc46c809d0636100c1b8849f0e0a12cc21d88d10f0e155c46740ef94e2027625688d28113169446a402580fe001c1258025133a03bc12190d91e2e246c1a189b10aaa1e5c3c3864b135d0096871891b011205fc46a82db0486024c80e82211e2e173c4c983430892474c01289b08113438c4d783251236090c16e862b0f2e155428b89b080ff001c125809d07ea079416d832504860d7c1a1807f10b2111c0448323046e1c3a044c32507ea079416d824306be0d0c4db85130aaa1e6c0ad86bb01d222c44eb86c080ff039487b807f01121c740a9409d800e092c04e81b904e60b6c1928639134615543cb8787134224cc12190d912ee0d7c48b81a106060c1477d8237109e1f545d2899b211e43d2139d01505b6119c1218093203a09cc2e7834f0532178c4a2827708860c8c11b8ef0853312e44d44277897224620dcc6390be2178c16d8d770486359442781b91aa509ce0ad844d044202d410ec42d02b10276003809d04950856065855c813b09ac04e863905ba438c10a81db201215542f0833d0f2e1e6c3c386ef0486024c1b6901d0b9e1a1c572823705d243f448842158c720274425826b11b621bc25d82f31355027604e80f3005d076e46c817f123d03be07788d48193060448d402f89e613d448f4007800e092c0178987133a0cd411c8071135e08740c090d9123501c643688d4805f001c125898701a61b0c48d40078496001c017826b019201c40c080dda232033638c891e80e308e419a8472805f) (ReplayFast.packedGroup 6 0xaca038c0070fce01c48db8103019a150c00380cd0fce22dc13588d511a2236c46c8323157a1e147778a4106da232a081c00704d61f9c03f88d111aa231c28780cd11b2040c19091af116e14fc46d4103863e46bc23a88da819b001c29091b70ba901fe07788c8800f0094121832705c20d7c182807f0126081c2e7826108ee1c9400380cd1332254c4cb85130dce2a62066c007004a090c19382e106be0c1403f8093040e173c23b8725019a0a6457287851dde0cc434a84b910a226aa066c02504860c9c170835f060a01fc04982070b9e0cc418184770e4a1fd40038115088614440ae80cd06462b943c2878d1dde1d9431a872d1dde19e434a885112be25fc137860b048a0efc323820f087103360ae89b712fa25744b7867b0a26091454c85e1063e183c3cb879b05ee1aec3b2820f0c160efc21c407f804a090c23b8511000e13d40ae810d088601fc4db89ab134619e432585d307fd01fe0128243064e0b841af84770e4a001c34a810d0b3a032c288833109ea1a44066879704a6040c03f91cc821b00941218477064e1c9400386950a220b841af833106061fd427a815d022a167422180cb019a257c4db897f12e2268c33c83230206091432583690e5e1e1443286c0819b00941218477064e1c9434a851105c20d7c198800709ea1a443cb80cd02071e1c36d832315ca05b42e78077203903360128243064e110c00384f508ee1444170835f06621c9434a86910f361aec3cb86db134203344b7856f01360c7c4d78175015d04060498156804b040411f8233000e13d4086810312a2110c2f1816913160c8c13785cf06722604226902f070a26142568025130e258c8ab827d109e189406a806d12e6205c8544169820208cc11f810d020625442f184430a2214842f8898d15321e6c3b286ab1172170c761410382d21444221800709ea1d2419a810282d316340034157889a0e1404383a1083e189c31781ac821b040411f8233000e043422189511306178c3ec898a821b040411f810c822b0cac3ea410182ae05a404982211302190c0ab810102d2024c11089811316001c27a81150f2e12cc4c3843d0f461fbc4c641158646024c36d87871df62b9431085cf071a08141bb811482d304040ab85110886001c27a815d13060fac4c586790ba6192c3c2878d0e5a1d043948a9500ee02bc04d8437086a17742ef848d131a14f44c341578202055c18081690a22001c0c084f50886149c3a78f1d0656095c2c8896884af1d5435f874f000e060412b8696860305a4003818109ea110c3a381fb8a0e024c36d87871e3a2e5c3f081fd06ee19520b4c007030213d41b78ee1136e1d5411786bf060225ba0abc0070202055c0b4831b030213d42888ee10e9e164424f899a82d3060427a86df03021b6c3c38f1d172e3b7477d81fb03fa032c31083770909055e003831b0302077427a816506d626a41b78169136e032c06a867d069225bc0f281a505be2e4c3a6815686d7001c18d818109ea0594770836f02d21d3c3aa89b701961b6c35f867d0692470c03b830112de0cac0f287d5080a40c45c9886911650c0600381810d5d05d603b808b01020c040b64115890a032c06d816d10d21072080c101022a05d404983390442260219cc64307f60ce20bac101022a14444a880071306262c32585d30f0a1e34396872908421b0208ac511000e040c221831b030213d41b84103821a024c003818109ea092c22185270e9e1d5436d86bf1dba45742b680cb12ae253c08181150966254a086c511000e0c6c0c084f50b82092c4aa857112b9040608080930a2204342218951131a178c19e86910f3608843b288b91301043621980068203001c08680250202178c219844313060dac4c6410d800e1444086831f0866260c4a8898d0fb646bc0ba436b86d62f92219c4f503021b0c3fc410d821a092a210ca950136107603b80ae86d71e5c3cd86bb0add0ce625989868603032c375426184860716049822082eb1ed4003411592b204544ab410d82ca258c2c5842112e103764338a1c81af19443e2840c819b25744d0841d136d020e40787cc800f001c04180c984864364170861b060a1f5a041c0cd0192094c003824308ee020c48f892110c61c4a066c0c904a6001c12182e108ee020c121891f005e245c49088630126155480e8bc10f2d020e041890c8193001c121832705c20d7c1818083121e01fc3ea862a81071904003c0070106436437080c912c6262c3f589828193020c003808f065e05cc0658a7509da1b847a2874b21b2032418c80dd088e16647a281748193092c4b7846b12cd020e489802f000e032404183190c3e2432041c02f0632094c48f836f12421444770849f0e9e1d5448b87870d7e020c2bf8da907761884488838d02190326003890f01920094080807f0a1e0cd411c802f123e0c7424f912b06e2245c31084490c562ac448a40c9923e0c7406480d7122d0326117892104760daa003c0c9000e023c86c874b1e8a0cbc0b980cd12c6032c4c5898312a2261419085d322fa1894256878b130e1bcc4808973048a1fec13085e3038a09ba066c0070192023c86c874b1e8a0cbc0b980cb14ea133c26880cd01ba05d4180833912021c644d743398a4608e422383eb0e32178c8e6897d0d8a1c0c777872d229e10cc86989b68603122c38c91cc82eb))) (q (q (ReplayFast.packedGroup 6 0x3c40c18653043e4694075917b058a0b6400384ff135a269c28a823b06b2390438286bf091e07ec266899e81d7001c27f82d90ca646b415a818b068e03c4162823b19620f7c0b380eb05de42bc83789a70c42063c22d8673125620b415640eb800e0c742b290bb0b2a269c2e7862101d609cc102421f81b600bc003823905b203c44d68719133e024c110899502d20e741628e388307036c0c1420f800e24720c1c007030625b20f1c007213e26d20c1c007054505fe3328dd281b700a486f86a30a06140429a8451021a05fc0c1899b1342078c06d834e83c745ec6c889f3073a27b20c1c17f00521a8c86f850109da1dac18d853508a210ec0c183eb03c6265c25789ae83c7174c41f870e830725a44d48979058a174c199818282ff00a486f85010d4614d4228891b122a12bc48c40db895e2672014c0db136200a40bf896a83b726bc4ce82a712b1043675183a7236a0552081c34f1079036e081810d01b5060e11d90ba81b7060c4db823f01b6268c0aec44f012602da06dc51509fe19e411f815d15ba174c21f83eb0f0a1e3410f90c711421ca41bd845513561ad42808077090203ac06d8869015d060e4b889b70ee2060c049865b0b9e2b940c6c9390f21060e4af81158e32268a086c103021a0cdc049865b0b9e174408a417f866e24fa08ac96f0e622b92086c3370bd2259c4b786f50c95025e27f80d508ae025a081c9210bd2243a077c5030f7d03368a789aa813b001c4ca4085812a0cbc1ad8173010a1e8204bc625012d02268be872a80ff19343d54071800e26d2022c00712d900c600389b2805f001c4ad40259312001e0388007005e00941a685210dc21752012c007005e00c40bf8025013a040c464824100e20114049832703ba3d7c82c8201056e064c33482630d1a234a012c02f000e00c40b280cd011205fc463809d004a01fc0778071008a15543cb878715ca3bec54085cf0c42234c7ee84590a0e455c23f40cd805e00c40bf8007118e00940388045064613d425688d30aaa12cc3cb834f0f0e0942012c025000e00bc7168031805e0114003826b013a00c406682570207043403840cd805e00c40388253116e0904049832703ba3d7c11e836d0b0608043b790971fb22102018c02f022a0c8401788b70fce03bc46f80cd01120094490851309e62a643cb87870afe1a14343850708b218842e780930486120c8f48fdd00624072066c02512420db4173409d84d60272022c02f008a001c0ed409d819a00ba022c20f131500be0178007013900be0c18071008a00bc081818d0a26078c4b784bb12d20aa42b3843b08920c244b241e3800e01144644103808a060c08184f506de258a0c6c0450205060e022826b121d01160c182eb0089060e022818309ea01c40c685070e02078c0038426831b01140c1917b000e0094482851309ea01c4017844306de159c15488f48307011427a863b0319011612584bd09760a6419084f300e209ac0178183049e144c137844306de0114154892c849f13cc038826b004a093c49d418385320c84279807104d600bc0c1851308860dbc022892f0553173c11e424b853200941358007118a144c19084f300e200bc125826f117a112402285cf047a0dbc45d426f864213cc038824f889a0b542ab424b89e6001c13586cb117d08f604985b4830709ac01289470976001c4624103804a25c203dc32f112100be0038071005e231c03d890d0976255c439870112b901ee012802f12be144c00388c70496083c4a88319058e2f4c0128694805f040c017807b067a009434a82a8820701ec00380ef041e040c4b18375000e03bc4b78103849e040c03d8513047a083c03884b5097a261c0c18980849f040c03d800701de093c159826f1526132436c42b389762462127c10300f6001c077824f04df12ec4b4424f841e144c25d8985047b17943414103800e01ec07788c9067a001c08188b709ea222a081c513000e083c08188cc80f7001c038802511b601ec4d589b7047a248425a89b107ae21ba11ec02500f626ac00388db00e212d44d8818310dd01ee003802500f5060e048844d049d00960128183047a1484003861d00e1060e003826f0602060c4644025856608f4012809c8567001c137826b0d720c0415988c8860309bc11e896284e70864339426f84de049c135823d0a421754137827305d71f74549427384e60a64279826f05673b843aa86bf05d50a66135891e84e708f4135891284df09ac11e852104de00942ea426f84de001c135827315761aba137c23d04dd063600388d8801f194428f815f0cfa11647b284a107da0fbc3e4800f031a16b48df842484df001c466424f87420fbc89e83850746063206fc1a701be093a135c6e100e108f62a1823c84af23240bf890e847b08f409380ef04ae18e425a896a84af08f43f390e304ae09ac31c891a84d709ac11e8a930db61d3c0bf887e84d7095c11e87e721c609ac31c894884d713d40bf863a84af12d411ed095118e42541a186a512863d8c12188751195083e8718070835b11bc6bc418185b2064433a417b863e094c0c991571d4a1b748ef4175882e17520b4c3a702af0164057411580e2001c29085d5121e03bc086c0930479040e18c840080e3001c038809d04d61f9c46888d51192143c2b888d880e301c41218071047e001c0bd40cd800e) (ReplayFast.packedGroup 6 0x23ba03eca8523ba0f9a021c033047e08cc021807d00620c74017809d0b72110476d876902021afc3d184491f3d01f602182430049010e286909d006608fc12184fd0882010c4a889851226260c27c837d0bc622e43b187272162174c4c540438a1a16e41198243047e4274286803309fa1104291807d01060a0c7a680d706d2010c16f8159047e17c40198233085e184405680ab0ec23bbc066875f095e076a1b4c0db0a361284268852f0876045206bcf5b1d9e0054004815902aa0b7c07f40838be2325428983d31d3e020c08a407d8a3a148435190df16ca01f41b484d11bc20d9c06b84f28a47177434a85218a3a1a8c263888300fa0a0c83c836906cd14562ef85e313a9144e1e583cd1929143684e823f048608cc27244fd889e024c42b83f10162171486444e5869e260448a895306363b9c4cc84e18a3a43444cb8719131d0da627e839105f21a7212dc4250049040604e83df095e0e82019c23f048600cc07680e701e2040412d90d1089e024c42b83f10a3a146c3e58535016207cc1c280db0cda0b643ba90ff08520d3c1b484818bbe178c4e54369903621f212dc03301da039c078825b06d208cc12180db10b613844c6843f0902262a270c24301b6260a1b4c2430066039c076825b01b603c4280823f13722714491831f06d2437c4e54369887e177c121823306d2262a12dc0330202054407680f121da146c22c87fc820300cc07680f10a02039c11f82430466437c080843b089e096c4c5898d0bbe12044dc89c50fbe0da2240c98310c6435212dc23f006603b4078850121be08cc08ac6950902096c08a89b68903257442f895484b70644153894112cd06464a0896e820300cc07680f10a0208fc86f85f102b2039c1218fd10a5e14d406d84d90a1a262c08889a50162026c240810110ae0fc44088ea3224617cc0c8807f0ce6175c02985f104b512064b18983114a2542088c23f048643c436a80b1012607c40fc89830ba630e2019c15b0066140416f80f0806700cc24080ad02b6044441d853509b215ca240c033047e0444228815b02aa3f4405882d90da9044645180f0818f1ecc0584033822200cc0068009018e056c0aa82d9024a09668f3866921d9069e18882588223140406340338066031e86b80f08067056c01984d9090612042c28395089e3f02019d0d10c66435c0aa80c51f8a02b405584e10f72008c02d811108b213940ad85310cda43440d3823f0486036c063898b0d4619a41a58983090a00cc3bf85d3036d096e4c3869504b514463cb879f0f0e1afc1a98add058a259a287c4d31b990fc6281915121a101d60ef808100ea0fc441144f58c6e1d4203ec51d060a07740f0807d1bf913ce1d290790b5a131a278c325108d133687483ea83eb07d426683c3076e3a7a266ceb1079e3a52264ceb50c0a3ac2262c4550be2112c73344c39daa0f341e08e44897f457c1e083d51c9912f68f88026897708ec31644b9863a02ea25acb090f7912ce3519020814f3b3c05344ad926e0ea2120c241005d051e256814f028e2fd2256cc0b028a331a09bc41d07de1c2409b449f848a033c8bf423da1c608f4018820f0b9e150c57287851dde0db403883750676078a17dc34903ba1b84047832f04c62c6a03cc32b062e1c3403c808b05f505de0188025005e0a445a185d3000e05da021c08b0085123e37488030c021824763448d8062083c325829088ef174c15942fb85f6409a235c31d2175116e22b845b1a81115e0da84571aa5116e22b8d53037e35dc7f4814519b1115e0a781391aee3c146834007800e2db21b0c00706c1115600391748897001c44640f1800e03c2224c0071151009e0038026888f001c2fa4443800e375a21cc007228110de00391b2886b001c8d24433800e2f62213c007224110960038b128843001c46b441f800e239220ec00713bd105e003894a880b001c25f4401800e130a1ffc00709890fbe00389c087db001c4f243eb800e28021efc007134d0f5e0038902878f001c51043a3800e27621d0c00713590e360038a24830b001c0c24375800e25ea1b8c00711f10dbe0038a2686d7001c50c435f800e23aa1adc00713f10d6600389e886a3001c4834339800e23c2184c00712150c0600388c085df001c48442eb800e24c2173c00712790b5600389268567001c4e942ad800e2722154c00714510a8e00389e0853338442498d148523001c4cf4273800e009c0be843f130509be3148c2c84d7262c0be891e84c707748c88f1284b70e742208eac84af146c2254107820e3c4a129c441078d09462bb8d10817319fc34080b8849f382462f81bf1c7d092e18d8351104d087e351821f045b0d246fe421f8c9244120fdc2f92035064e60e83d51ae505ee003898901b7001c06d89b301d7001c06d896d01b6083c003817b01b603ac078916b000e13fc589831d12f6091485789a703260d5416687050ba607ec4cf4193800e2c4c4bd823b000e091485789a7135a13fc18e86c521761c142e785d30de2008404981010a8a08b40c9899482f7001c06d891d000e036c07580f1043e001c8bd84ff12f6269c15c82450f620a44310817a843f001c27f8b13063a26b44ad897b0e3208e415c82450d8a008485d8705012608842e786f1132a05a42a28193873a064c12d8cb281d7001c06d896d000e036c48e800701b6)) (q (ReplayFast.packedGroup 6 0x1f40588d868107025c041823f0be201fc03e80b1829631f204bc083047e17c403f8097087602c41e2834f0a6a19b41f440b1878a01f4098843b00fe4274019823f069e20ec0588a8500b63dcc1f140b1826202c409e814919e2386405e80f901f606640da8ddc816304c46278c6f027e300c05e80f901f606640d98c3a812f020c11f85f100fa02c404b85b302620ebc2898ecf01ea053463740f582920edc73b40b1847e01f42f880830162052c64840b1810608fc2f8807f00fa1144058834f014f144c33680a681630d3c03180f4812f32440a48e7e810708fc2f8807d06f208fc2f88033213a01f403f80831852051466c80971f8e03ec1b190210cd2207204bc30d05a609d440e87d2810708fc2f8883300f901fe03e909d006608fc1218233010601fc01f80b10a5e43447e28537209a45342a38b650af606ac08a8695012e0aaa08ac0830ea502c603f803f010601f484e8033047e137426f851d0a361f2c0588267022a04bc34a8832825f1a5407b41158066047c1c4829b1fbd03de0a580f5826a304a058c23f0f96146c28e807f010601f484e80b101ea1a541bc40b1807e00cc08f892507123f1c23e80b10656091c0f8827e81eb1a5409840dd8ba6260a063c4d12059025e06380dd04d501fe041853500fa00cc11f82430086048c03f832b0cd21a8c186866305a63f3c28d834b09a2135c13284a1050a01747a4407f8246010c29a915705c619b414e807e8107113c2288def015a01f484e8033047e020c0218759007e1acc76b8479072a14042a4857b012e14a401a81a704120bfc19584eb01ee006c1f940978cee19bc7fc82228107113c2288def015a01f484e8033047e020c3bf8393072a14042c280970a6243b426c811f09061fcc3bd832b0c7d025e1ca857b0a8e0e4c280877f1bde14a401a809716ae01fc091409788f23f1c0d38880810737bc01f83631fb2048c38a82a104b20e447a685850cde01fe041842880fb00cc013807d03e6433a03ec033004e113c04983f1022a00cc013844f0a06024c84e823f0486025c2b58fcf214a17c429a852f10ae204446a86670cc219b426c81f700fa21e403f82b106c60e5c7c487f280ff047c3ca807f036609dc1ce8d17051a387a03fc0f5051602ec1a783b91d0101f62dd80b100fe2d1c03e86d50f2a3efc14c828b036a31c205dc28b1cf1025e0198027089e140c85282430066025c466909d116e0c6c3f480bb11b5025e0198027089e024c42b81f703d6173c281852f09be13748528243047e42745428233169e02c427e8aed0b8a015c87f900f0036062410984a31f920d3c3448097025e0dcc0e78e75088e3a12097c1cd0396225c5f781671801025e47d88dd11fa16e404b41158066009c04985d90cb5044630187a8818f009c135817d05960c7448b850b1219022635086630d3d020e3368844808721040f38145025e3022019c0c701120cac041804308a2143c11f82430ea60b7c2f8834b02b6056405e81850322135c01981e903f2062c58585cd00ba1fda019c23f0086020c063808905be05640c2819109da135c26a852d02b6090c22887530696044408a831d065600cc11980b10022077c18b877b0b9e1dcc34383e90f1a16dc3b2860d0c2610fc28a418588a2140c04988ef1f9e1b52063c0890656020c02184510a6a08fc168824702b22694058807d018e215c0f98184822b022419580830086114429a823f022a140c049885711de3f3c0f9807d05be056436a8247030b061413f411581120cac041804308a2143c11f82430322135c0cf808103d207e43a982df0be2056c0ac85cd01b2269408a419f847e020c02184510162026c08886d70ea626dc36889a0818f022416f823f0106010c22880b10b8a00cc13e8247018e2e941cc41918112010c0418451006608fc7e782df0a5a05640c880b1018e1b548fa83988323020c044804308a2090c16f815902b602f411f852f0f96137c852832b0a1e07a40fc89a50316173408ac34b00ba2c2c3fb41118486262c044832b0106010c228853500660b7c0ad852d02b202f408a852f1f9e137426f8111048e1e4c4d28ba503be031c03483170732215c0f991c9030b199c61b41158106010c2288753213a08fc12182330a06037648984810302260a066c5d31131025e2f0833d0c1a218c25440898106010c228909d006608fc12182330ea60224245851b109e09f47e790d109da025c4e180cd12aa10fc08a40cd89da03340c889b6819b0c7428880dd058a159406640dd81ba0afc4b040dd863a42ec2e98966812f17c41d781271316120404b89730342354c20087390dca061204bc923138e26e42a789bc8113010c04184510ea6427411f824301b6120402182430106114484e80db13161d4c019823f0466025c4b180890f0a3bbc3ef87c301b9025e0cf80430486020c228909d01b6262c3a9850f006608fc04988571e6a173c1bd81db13d6288c49a80971501076e4898ae50f0a08444a8419f8486020c84e80db130d060619187c2810708fc0178243047e03c486c8043006608cc107802507be00c418d85e30e320a44049838701061aac03885f10176204464f8449030206fc4778cbd1c65020e0188719052211342f184f90636020c05582170dda1bbc3c3870723263e7c2e78449175e227a055c19f0342188c1ba40838136) (ReplayFast.packedGroup 6 0x1aa427a416f8426233c10f8965013a07c410b82dd0d5205ba10bc6371fa907c610f81f1013a1aa4111832505ba085c4ba8657048e19d416785790f11088e10f8964842f18e410b86d883e30274354821313de0c9416e907b1fd607c210fc213119e0274354821f0db21bdc7778993044626641498be512ea254c16b88288447027410f89930962216c4c8421f813a1aa41088915063e1b8c3c8821f131e2af44cb42179dde085a10fd1f30139085e874899882df05bc338421384ba1aa404e4211a13a02720cdc4590df9040e4c081031332066c270809c8337254c0818999013a42741088705132e0d3c04e807503361dac4ba8541077623a20cdc075013a0d340cd4211922a0d3c36d821100ea27c48ae8a2f10b60272108c34f0db61d0c03b878715ba02744c781f3889e07aa081c1f30636040a0f9d0e5013907c62608975023e45220f5c033016d079602180268393136c29841a185960b241ac40d583420c041af80d507ad06861b081a105a906be67c91d882432184090419b910a036a08ac14b191d03260178bd700e1014e019819b05b6014c21d81c880a7014c0cd82db00663c5c1a187f521c206bc62585b708aa01c419885190d221e6c3b2860b0c2208dc0c24053833600cc78b82db04ba0d0c3fa90e1035e312c33391c902b616dc1818ba5064e1f5422a80c904c2024c2df8cf901ae1adc05b80530b9e10ec261860b046e1d847778114835f00cc6f98ff521fe07940578093035d066e0cd82e1064e43e43fa80331d6e22ac62541af835e114a0f2c033016e02d40408aec835f207c0d78158839307c405b419b84ba0b840978343060a00cc19382010126080c40390f908aa17c43fa812703520a940cd8c4b075e087433380b50b5640f40228255038230ec016844283371e040e4418588ee10720b5d09903f501e622881f280eb19f40f28349045e2e4c434820b0bce1ebc03a891f045e0d240f2867d172621a410585e70f5e01d448b822f0692079433e8b9310d2082c2f387af00660cac06681f500ea098c03b86fb122501d606681f503ca19f41a48b9310d20774019822f065601d403c81eb0416098c03b85dd030a262c4be89a109960afc21f823b063605ac1a98707016a1d942288ad90c21061606681f503ca19f41a48b9310d20774019822f065601d403c81eb09fe0c8c0c2897713061d1411d82bf2176173c101819b043d0616117832b00660d240f2867d172621a4105826300ee0612066c1e50cfa0d245c98869006608bc195820b04c601dc2f387af042200c45a180cd052108460f2867d06922e4c4348033045e0cac105826300ee179c3d782e7082e13ec2e986b50e521e3456e82f505d501e62188078841308241ac831b05a9082618c831f05d507a6196815f048e0d1c80186591056379415785af03d22d5a0fcce390926346a0fbc50706d507d6354905883e704440f8c21d016906c672c85f91cb505b60f8816c833f067c85681b1079107c6067804483d70d1485041e9844a37920f3c3451169076e5fe814b199d073e38d8530839b0734692813918cd073609d814f1819071e7368e73076e31a20e1c2c1058e0fb20dac1b5055a0cf415441b5866e0cd41514137883e04dc1d141a181a20d6a0cfc1c71c1906661ac82eb078e45ec1b74191832239b41e88e6e83230f2c1e28e7c830b13ec06641819966059c675413f858a0d7a097c0331e3104561f790e90545044622880b681c3349c09c8c68815b01b471091991891010602083d307a20ee464140a789ee42f204bc6230d5501064f183d507823aa2019c0a7008200cc11f8243012e024c37080250062001c1198421005e083c16584030bc60b3412587d10e0a1c1c2e783df0c421b6c3b286310196121c1c2809d088222e2053c04101e20cac019823f048605d404bc025010700bc018807f8e320a4203ec37109720c22020c23f0486427403e804100c6010411f86950082177403e909d006608fc28e86a3114e220c25984c70d9a038408f82830086401c64d842880c7018c2f1890c80c705f42f189508083020c366807d00820d3c04180a7047e2d9404b851d00fe1a8c2598533213a090c07a8063015a0df42dc8c78815b26140be8918814f0104041807f014e220c366834f09e607d2053c083014e1b3432784c6814f020c1c184c6812f1b346f040418106010421d87528083020c33e807f047e025c6c38d8116ca11446f08c1f1b062b840e781d7038634f46b680411a99025e0418753012e113c228823f16ca427405680a70796090c119845109c9029e6f08c25194e0f346f0898f07fa367c0f98afd0851025e6cb80ad089e11446148cab079a263c1fe8da703e635040da81cf1aa621e46d0408380fe01f411f85f10106136c04b80ef022a04bc0888d9708a220cc1bc80a7131d044603f808309b603bc11f85f100fa0454614843b027e35040f98da70222116c6d0413f88ae073c6d0412f80fa020c03f84db01de045404b823f0be204bc6cb83f707f2369c0fc8caa825f01f4041851b00fe136c0778115012e137c26e823f0be200cc0568cab10660de41fe811f052e369c14d8716822b4274019824301ea02c408a40ef889e03ba08ac243213a08fc08a817d048608cc0c0898a822b243448982a704d503d648b817d130502c6139843f122d025e11f85f100fe)))) (q (q (q (ReplayFast.packedGroup 6 0x427448c89a909fe00a439189850ed6003c4bc80e9066620dc469402987be427448c803301de25a44d58029130a07d44ab82370d521d6c46980fb019e33b2077c3df213a2464077895700ea07d44d58029130903be1ef909d123226a427f823701de26140148335135614740d7816508d506be1ef82bf0ed625e20b2c9a907be174c868899a81df00cc82d83de805300a44d4823b175500a64d4831d005222b44bc402982fa234c0b289a909fe0cdc34583df01de25a4014851b058a08ec868846b0ba6266a077c03301de06944ab40ef81de234c0be87ed10b903be01983df0656091c1688079035e08d41ef803300f226a418e89a907be088c4cd90d109b603ba111c22321a908fe3c886bf0e760092118c5d51af9089e1138d8d020a360a113c181034e35fa109c5010c65072626981c88413391c0828e4c83ef0604722416b860a0be40b5418b8066062a0f8c3af080107be1d7837e83d30ebc1ff41e7875e0e7a04ec3cd0139073e2dc809c83870f3c04e41a7879602720d0c3d30139064e25b809c83230f0c04e418d878202720c0c3bf013905de1dc809c82330edc04e4117876a0272082c3b3013903ce1ea809c81e30c4c0d340eb81ee20ca074c34d01d5037e82784b481b70c7c24f40d3865a0412066c34d01b5032e28480de816700cc41c407b811e01ea055c0330861029e04588b0814715ec4ee408d802a1b3a042c09d09863d3425f400f839e003a041c3c5013901fe02280a70061003e041851f0c721944007853d0062028c03f835905d602142ea83710332033c0f78fdb08b2106c3f985d303ed0216480808480ff194404180f1001e021403f863901460824018853d0bba011410784ff047618b43e184210522122415a87a3011a089c22680b2810b18e404180a3006202140128045084a029e21087e5041d021631c8025001e029c21e80850061029e31c8083006200940228291084a063456e4085810a0dd2051c00f0a7a179c37087ae8123070c0c0407f8232028c0d181e6801f00c4007827d022e00bc1ba808507f601fa042c083008a0ae4122865107be1fec85780cb010a083a007c117063a001c0418045084200bc16382390fca3e7c2b2820f0e0a0f7c3c3800f15ba0a42041c08305a60b7c15b81cf0c7205dc2128031063a02ac19680f3012205d411d83df014e0a42048c031063a109415b83550e0a1e1c56e83df052208ec27b90050122200413885cf00660812055c1cf041e08fc041c1cf0c72033422586510156147c35082f901a60c0c1408621019a05dc0e78639000e020c0f88031041e13fc89540ab815608ec0bb4083a00a020a055c1cf019a03a428f8639113e00cc85384331c0202ac0174177839e045e31c802481d3073c31c80d3092e112c08040d3839e18e406580d308da03a429d80e504b60094018820f063a07c431886db0e0a112c1ab40e9839e18e401281cf01a618e4074846d0062175401784030106108438282f30db60f7c413820e81d3073c06986390ca207a43e3846d0a3e0094079815f08be07c40418091089a1084018802f04720dd476c87050f0e096c1ef84f71b52200431085cf0ce60ba439e85ba81a7034c066c1cf0199034e0e7851f0c72194407480d30342453408b86191eb6188c2ea809d0866064a08bc6510a3e068407480d30322034c07486510a3e06848a681770c460d1c2ba882b0b5e045c4928fef011a20120c8c651032106861098f6e83231f4c25340d381a605de07481cf08a618e432881a11ede1acc0bb81e9013a10cc0c841a1839e03a40138453013a110428f86390ca2084c359817703d2068476780e1842e03820d0c4330341084e7ed8459102505de2ea817681d3147c32880e904260be413c86a105ca19ca074c0e901da14ec0e78231013a18e432882430fc600cc2258a1f03820f1462d42138a76194410982438ce609ec7978c368427073c118809d0a3e18e4328866705ca1a841818307239215e410980330b7e112c2d384c2846308c417c8303081a194433a85a30af216fa11fc639047e073e44186a30ca241240e786cd1e0e1e8211fc2d305be0adc0b285d5004a0dd4210803106661ab411d870b0e0a1a641ef8539052108ce24984911a4108be68e84951c9d073e28d81ce844309047d982b28363123c40182210361089629b8fce8443200c2fe86031cbd048e2168122828f056c0918026825304a409d814681830304062821e83cb45340f2421f82aa0792039c40f07e601cc0574103843e0884081418b831620d210bc14f042d087610e80b682f305e41f4809c8447111404e42218c12209210fcd61111e364a10bc13b181d084e0028def19f2101c7b242118d5601d422541c7873a02720d0c1c7076231941de8e6a827f068409f837083030ce415c835e80830f9c020809c8243094c04e410786ce0272080d0d900a60094195820f0636040401980750062069421b807109fe0dd422488af21760e842e781068203083c029802505be00bc0808033024200c2080c02f041e0d34019803103e20e8438c8291012608840b4809d073a0604076810083e300940f880d3010507c601285d5005e08e4018802f00fe00cc16f802f012608843d18375109e2d4a0b7cfb3005d040e6af85fd1ac90276081834f02de02741098211122a233c4cb85eb0c6229144b280cb1322) (ReplayFast.packedGroup 6 0x41427441ad80ce027462c41998066007c0b78e630cda093a0b7c16f0332149471741998afa16fc2d380330cda07bc2b49157203a08420b7c0330ed904de2e9803080db06cc0e58c40803f00cc0e2401d8066007c00e8423037e08ec11b806d026e1aac225800f0e96078a09bc01f0066007421181bf047608dc03686670652186c09b90e3067e29c486c8027209a0fbc1d182c3035a0702036c667006601b40b78137a2ae138c7af805306da121409b406d8d560844345800f000e08640cc842b00d906fe6a48d5b037e306a036c06d023e10cc0744253806602d20f1d1b7061d00a6022882f00510246019808f016d0066012801904aa0dd404881e30f3e1afc36281010089024611d802480f71aac01984c480330094018831d050208e4038802f04ee1e5c3cf87870d7e006403d85cf04a50066019820f0baa3c7400c832b01210a061408031006601c43558e4304ee1e7c35f8289004a0a1401382c106e90a2618e8024850b09541a984730c3a0242140c2b7004a0954018831d06a61c0c0388eef04ed075e01981d684ff00cc21c889a837313ec0dc427d943e0986019826084f703cc7264279858e011213bd14f099904ee604813b01d109d60a58cfc829f052c0a780e884e7413410285811a2109c6725809d18c5099e079809d1d4109960d08177010631d2130c03b016d097672881171c9509660ee87330451095621b802484a71a1c2768a74849700a425883a084671a94351844a83f307e4331822f846608ba123c14d029631520f4c5a30b7e1d9c3bb8383032d05fe0bf81e903023a4a122c5fb1d720414753424385f24192023c047013a06346bf42418482063404e8e968483322c0828c7e846b08d463b818d1d1d08d604e8105190108b6295877c832f065c1168b6482fb261c0be891a842b041c3bf81ce841b2b8404e804884133a540c68c7c81df146c07790ed08b205443fe41cf839e324c0c68eae83ef19b40bc41f183e231ec0d38c9283e302740798e9c83df07bc642810518f507be04e818d1d2507a60bf8e9c83cf15241c583f28093012461241d99b1602746164007804a001c007823b02020332003c0250842001c107803109fe12ec022400780ea001c21082cb0049001e0ec8025000e01fa0ecc20f0baa00c40128323000e0d54438870483af17546b541af841a0904176417f834e04147574091812201341b8415d9dde078a068d08106e9032610780310646049c21c803302ba042c01480d12146106c36c85cf0ba63bbc0078291012640c4064415d86ea083c01881270872057403890e90f2e1b6c3c385eb0c62123410a804482bb049c007843881b70c8433c82450baa10d4019820f21ba01c419d81e30f2e1bc417b80db03b20c9c04990748217042c022802900621c241ba410b81aa0ce41eb835f05de0aec3fd40bf8ab202fc5d441099c96394408c8c6281fb1084013803302b9028e0ee8345186a03f2036c8db097a1082033c18d020a315a032c20900bf069c0fb404d81220fac15e83588097325c0d38c7e8093069c60f40479842041460f402d80de00b201fc6a3045900b620483f2800330c40008dc7005a075c6e7402d9862011c6868049027200fc6e98fe7088e372c02581f107b21cfc6e486c9005a0192025cc31008e343409c803f1ba6111c6e5809d0ad6372201fc6611ba90006618800101e6373c04e8dc9009615ac6e54001808e3434618804b1b9604e4026804b1b96011c686800104963f9a000cc31000233840258dcb008e343409c81f10e6a1b4c02f8ce280033ff4618803f1b9e03cc0258dcb008e343409c8fe703e21cd439f86d30d92000202fc2890dfd00066188dcf01e6012409c80652122000402f871f1bd60a247f38108807f012c6e58c31008e343409c880b15f2042c0d0809d014601b46e4857b00ce00fc2038dd11eda0e5c6dc846508f6102c6e98fe70c2e167c147840509321912085c04b1b9630c40238d0d027201361ec8dc904460d72025cc31008e34340248139031a124c22381f11ba61cd47cd81e70b26091a023cc31008e053c0258dc6808f30c40238dcb046a042c6e4809d07c21134013404b9862011c6e5804d0216372404e82591b9e3c146dc85a10096079c390825504a5012e0238dcb04b2373c248817e808f30c41218c310216372404e82591b9e0f6c05b8c310216372404e82591b9e00b40d7825d03d21cdc79981ef07ea30c4016809d00ca011c0258cbb1b7210b4782814684bb30c4016809d08e233842168cbb008e01920d7cc310216372404e82591b9e0f6c02e86c71eb207c42459116821709646e78c31021606347678dca821709646e78c3107b2372c0858db9037e371c0bf8c310486111a085c2591b9e0f646e58c3104aa042c0d74259986216dc84881d7021609546e38dd31fe2111c6e54255848630c2129cf5903e1092e7fb90908487052c69c4235831a090c11a84931a1a042c6dc9091037e19946e342478cca373a11ac243046a3724026812704960f74123424b9baa0e6c3308040848f373c2c981f12002079a121c127035d08d609381af07360dec1f281270cba3744111c46f14fa3ba40f441af888e374a051c0f3013a373c0518dc882cb1dd405a40bb88c2124c05d40ef8a36140429891e70cd2051a074cc1d027233fa067c9371ed100a6077896907be)) (q (ReplayFast.packedGroup 6 0x640008563000a0044093820f021641647af8031047a218c246866909fe1e3c34686bd00ee05b2000c02f00620004213801d003e0014022801921c60c9c00881270066036c068401f800a011400c90e3041e000400885eb02ba1b6200ec001000a01c402281330521006600080050022049c018801f0baa1b8400c81b5004a0a440178279003900660088127003e1754197808f02e629d426a815f236e000400c8799007a028a00fc025000201ec0008437003200c40028011024e00a4065807e800f02fc3d740018022000412f8007001e46dc12540178b5a004e02b8f56800300cc23a8011024e003c08f8439000a0004019804d05c6075468d40058022049c019801700560014225801f002610cc028800f0872346a009c01f002617b402d8622803f00ac0104013803e023c00980d280a300ac00881270032003c08f4005800a0b4c01580170896014c00c4005803e29c415b802b000a005c00881270d56003c11982d30062096c18781b90521007e01580170022049c01985d500a21aac00f80c9001e08cc20840518056004409380170896075a015c2dd006613c47648005002e00ac0fd88070352014202bc03302ad00ae04780570a2e00cc764802a80af0b740198ec9002e43c4028c011006600bc37c8374800b014400b800508960044093832b02ea00cc007805300ae007c064841080af005c002844b00a2014c0078013200a0bf402b85ed00b6025a02bca71002e00142258011024e0cac0ba80310066096c2198439023e009468d8af107be173c3ce4053801e005c0088127109a09fa028c01700f600160098017000a12ac0198093015d00168718033000a0c2c18281e105ba0d945d286a50b1200aa002d0e30066024c89b832b040200142c780530057005c2f8845505ba01a400880010066032468f8d3103a634aa009c0170656004409380010066002c009801b02c6077c0c58005005601442c790e31ed2046c02b85f108aa0b7403480c91a3e34640de8d3080d304c4008405780a2004c00d832b0016062c0b181df00a70d0c136812e80a300ac0ef80330656020410385cf02c6006c00980170022049c0188175089601ec801802f0866046c11f800f15ca10e410780991a3500ae0ef832b006602042c1820702c6006c00980170022049c688802b089601ec801802f0236003c21c85e31a3d00ae16e80130656077c00b80330102081c40381ab0002312a00bc1af00d9004621080170dc2014400b802b00661d2c86c832f011e29d404a8173015e133c02981590022077c0594053806605ac044807a80a3005c00080330e960cbc04791b70bde024422982730b5a0f92015c01721c6014c01340178002005c2108053003e001c3db817b004301b403d4017802e03f4029802100da05ea010c02105c20b7c0bd4021800200cc0678c4a802f108400780530031000601080010b5200cc00b802b067e158c16b81ab16ae186c02b808d128616a45ab805101f9015e30a86610f9d01463368128805700042d483a9001245847fa801700660c9c17a8f8b101a0bc40498250802f015c0108075027e00ac00085a9006601440438231065e023c03486e104c6005c34d406980ea015c010813f005608c43cc84e3065e07745c18b7f0062000400c8069025601f2043c02100ea04fc028805700560004355800f1f86021c04f80bb0186047c443801e813f08ec1c640878002008403a813f00a21aac0078fc3005600cc7208e3909220e8202bc02100ea04fc01580010b5200cc5428b570896315468d8e43013e07e402b4075800216a40368ff516ae17b403d406d8066069403a402b805601b4169807580ea0062036c02b206e0002015c0010b523cdc336802100660b8c14f802b150a112c38a8c63045e348c02bc13906a100ae010866b0cda00cc02b802b025a024c04385d501f6035466f4057804200042d48f310b7e1e642bd85d503b100ae010802705c600040d180ab03ba16a479b866d0b7a02e40c4832f0baa09ba010c02105b20004657802b00ae01b42b180a102b6056406c801101c605ea036c00123ba00aa033c1ad00ce3912015c02105b205640108033134a02ba010c0010b52008417084ac8043006400085a900663fd417d8075001e05ea00fc0070d55007611c81b8800300cc00e8001003e01b4211814709c600ac010823704220bd401740218066093c123802700a6039409b80208057000400f806d0066108c0a384e304d2007401581ff03da02bc04d8109048e04040134109846e0844352834104420db415184ef07dd01b600f8001003a00cc336866b1fd2054c0c2806d0f0207fc0b781fd02e604241078c0702ce2fc20c2d04d22ae29c416e82df0ba901b603680330cda19ac0a980011fd2007c00e848502de08ec11b8109193a31fc0c2846f20b20f1a084c1bb021238720b7c03318c6392c084c14b044501b6336801f000215f40198def0b7e09c42d185a7048a05ba00fc0010afa00cc00f81b3050616fc0cc85a30b4e01b4336819f048a04220cfc0330ad2455c1bb81fb05ba1a6c03d406d800215f400f85bf0b4e06cc00e8033084604642b48cf922ae1b8480e87570ba90006019819f0cda06fc000806d10d506fe34781d1075506ce2bb8033003e07fc2df80b70b4e104c12081198cda07040d681b303a206ec08c8e108367) (ReplayFast.packedGroup 6 0x1a4019801b002600a4416802d82fe01942fd860501b2041474f400f801e015c001803300e21a7c18282f90b0500a67a680810109003e00b800f16ca00fc1c18006801f01c4001805b00d200cc7a686b30726002c0048f77009e36f400780c9018e02fc143821e801f01a402d8393001a152c0078462802f000c0348016803f007c0c6827a803f31640c08c5c803b11740244013800601a4009401180ea01cc22c8048800701a401d800300ea00f400891e104810046001803d0021000e001804500e600c401d805b00d200741208f5b1d9e035c0f2401d808a004601d806904ce012a001c011000500660318eb31d2e070c645401180b6410c0198029007601a40088067002b07bc2fd8046802302cc016855100b6410c019802900de00ec03484e7074a017488a866103e200ac008808b004e01fc00a401180d200ec01a80330056056407e85fb0261000e03480370022014433680031d9e056404480fc8007000c00e80370022014400c803b00d200cc03381ef0bf601a401d805b0cda051c00f80c1008e154c0468027014e016c046802708c6228c07381830195011e06d81050411004601b80a9007601a404780470cda3b3c0ac801101f902a601b803b00d24784023408d80b600e603e80f50ba609aa01bc03901fa0074001803b00d200cc0f8802b000e00dc7518f81011717ec07540378076001c02d80c108b2126c10f803700fa03e2044c14d000900e600e80030076016c03480070112116424d8159002b0b7c00a8038811300ec003805b00d23a8c061406381a2045c0c88c7e803b016c034801b00a1000e03480490006173c034804906220c1c01d80a90066014400c8089000e083430c82290be200cc0548307062201a430c8229003e0bfc0af805b0156022c101805d00c605646df87fd003a0432044c05100d2012418a816102be00ec02d80330cda199c0a3847f006e05c407c80d70f063cc408c40498192014201dd03d00d2016c8278033011210542a4802d0a8e00ec06282150c0a01a402d903d0066022482784150a9200b405f80fd01aa320c6128a6914d6050409a8c01182211ec05e8075007a047c08e807d0092185404640d5831a052c6c64089882a152401683ad1bde413c3bc80750112116406482ff0622080a062c07301aa2d345a58c5d031a031472640d580e603cc52b8a5503023164062cf570ef2017403a83811fb502fe02d806900c101260e3817c805700ac723809d18b900d602480f3013a360a00dc5cf006a037c02280bf01c6035400d866d00c20d8c10a401b9da6037c2e78033000600f401480c901c6006c06a8463006a011405f814708f2031206ac0df0b9e000c01a8045017e035458480c58f02001a00dc03d0036031488780c881c700d406f8045017e00f42e78033000601f47698029019203040718463043e039423c8577000d039610f89dd003e011c003866d02b2009c0c9817c81c700d406f8045017e173c00180d5094e2c243308006817f173c019800300fa201c1d28f5700520354004805d070207940ac815505be02fa031c02700c603aa06fc033100e222406f87810241037e130877e81bb099411a40db8412027464340d9899217fc2fd8eae81ab01d4039819a819f19b402940cd812e01ac05a4015822600540aa403980fa00e40308f57100e033c066403980c200cc01c40cf821e018402e8033019e00e630c8f570a8e201c0ce8039015e07ec12c85c4819f3d5c40380331125033606680610066055403f8f570b6202fc01b8204819b044c0aa807f2369030e03f806102aa056416f83a7002b002400a807d01fd01fe030815502b2033c0f8803301ce03b406180cd00fe032a067c6b301861de205fc10d01fe01d406084a4810f061c0928393018202fa040c1cf0c0a17ec758818d192901860038061028e05644ee85f30a8e1eb47db84ac80c301f40038def008200cc06f8061007a033c0408215039e1eec1c7803b1a22201c79b85db015e166c2e482f904561712040c03301be01cc2a68def0b9e081420a803b010216140f3808702aa11e423d80f105fe1fc2043c0330b9e081404081510e3a41ac06680ca80c30184019800701be022410a800d00121eec16c812480c300cc00380df010e01c426c8def0082173c10282430152105401d80810b0a3c8405f80d5041605440308ff90cdd03560c780be81a705fc3028eb301a3041475040cf806601fa065c0dd131500060f48000819308b400040c7832e0002061c0ef000102fe1098000807f00fc00040bb84ae000205cc895000102ce0e48000814707d4000407980f20002050c6b10001027e11280008133031c00040978222000204ac753000102467e78000811f41240004089a1da0002043d021000101fe3ad800080fb4274000407b9fa2000203bcfbb000101d628d800080e7140400040718a3a0002036c6a7000101a6228800080b7113c00040578d460002029c535000101462988000809b14bc00040458a56000201ec529000100c62828000805f140c000402b81e6069c62b40298b8e01ca012c001089e00cc05b80b5008243440bc80590a3610647ff81b0804307cc000401f8d52000200ec0010a021d7200cd0df000100460a7813a800f0f94083400581d2053c0ca4001800a006419380010682158c008815f011e438c003849c8023))) (q (q (ReplayFast.packedGroup 5 0x2dc05a8c23002a04e40a28d03085a334a007c033000202d405b8c1b002a003c0a2842d03b500260008033016a048c05b4007800e002400b8014801300040044017800231a40a68c22800f0004003800980120102003c00b01fa005c00080190292001c68140198002005c6938007800200cc05a80b7085a001a00bc139002b002c07e401381260082007c13904e9002e000800b02f2003c16f9157000600cc05a804100b20b64233809700262bdc05690910c0e06da009c0030066000400580cd016a010402c809900a6003c0c780118cd202e2007c03300f2000a006c00100ed002e00180010066033c03c4007800e33bc0a48cd2800f04f40a18d708007000401980b5000e000413081eb0016000c0208fd304fa026402980330cda199c10e8fe301fa10b40e6817701c1002e039802f209d001e0008053001a19b40008053001e03f4005800703d6048c070400f801a000401980070cda0872005c00d0016000404181a101ba086c5f9400d800205e2005c09b000d002600080ce800f00041294003800200cc026807502c90006001805b00d200cc0578001000e0024033824100360052004c00f0006016c0348033002605a43d385510f4a0042003c00100d200cc00385470af61604009800c800f0004019800f00b601a44ee83950016002400384e7221e02cc7028667001b020400f4007800600cc034805b072a002402789dd001e00440a3821f000e0b64043400780b601a44ee800f000600cc1ca8009009e0034008811d043d00060018033015e003c02d8069002e172c00080bf01fa001c00c89dd072a0024027801106c6010a00cc05b0b96003c0398069071e3c845b2886900e2058400e4007802e01a40008006801f01a400c800100b6003c03487810031003e00c802900d2016c0078391002a01a402d800f072200cc0334029800600cc76080ae803301a402d800f072200cc015802d003200a4034805b001e0e4400b81f10bf63a7c04e8c94805b0064034805b001e0e44019817f00c2019411380fd01a600b4046806d014617c200cc05b100e004c034805b001e0e4400d8018805301a402d800f072200cc014801b100e00c4009825d0bfe00da018c05b1a2100a6034802903e218140348033002e017a014c069006600a42fb8605034e3922014c06903e1003e019800f1e4200a401880350a8e01a401d8ecb08d2004c00c403b8066003c7908029006200d42a38069007617fc73184690026097201dc033001e3c840148031006a151c0348ed108d2004c01bcea7022e3ae201ac0350bee181473340359d9a17ec72e4031800600cc4164029801e3c842a3800300b6) (ReplayFast.packedGroup 3 0x3a00cc013100d004600a80110002014c00a80910f421a4c01986610205005e00c801b002e00cc00080b7016a01ac00a8003001601040bc8b1700b2106457b8581013e008c05280270146092479e801d05c6053a00ec3450499006e00a80190066000405b8003008205e458b8fc30b02027a00cc0170016000407e80530cda053a00bc015002300cc00080b5016e10b40018053002202ec03d814715ee07da008c0010132014c01980b5016e01542168003222e106457b8011028d005600c8015003604e400780170c0e341200dc017001e181c61340198002005401980b7016a10b414a80170c0e003a00bc0330002)) (q (ReplayFast.packedGroup 2 0x143008216800b002c07e80090009000e0068033000202dc0078003001603f400880750176024403d80a102f22c5c05880390ee61f02008c033000202d40208df10a8e15440d880250bb5003e00a800f0022005c0008033016a308c6148c250b2e208200ac001012a005400c8f52801f005c0008c230c12) (ReplayFast.packedGroup 1 0x2c07e807d0002025400680130006003c0058001016200e400387110229000e007800b000200cc00180fd00a619b4123800901ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28255 : (runProg 6 (evenMask 217) (s28255,get4 s28255 0) p28255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h20 h39 h44 h56 h64 h68 h72 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28255 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4212 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1142 86),Z5658,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1946,(R Z6758 u68 68),Z1946,Z1946⟩,⟨(R u56 Z2850 56),Z7567,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z4602,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1356,Z6046,Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R Z6848 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7710,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z511,(R Z5027 u126 126),Z511,Z511⟩,⟨(R u93 Z1488 93),Z6364,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z7298 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3613⟩,⟨⟨Z793,(R (R Z5258 u15 15) u79 79),Z793,Z793⟩,⟨Z1735,(R Z6531 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z7445 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4248 u15 15) u79 79) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,Z5733,Z1181,Z1181⟩,⟨Z1974,(R (R Z6784 u68 68) u80 80),Z1974,Z1974⟩,⟨Z2946,Z7606,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z329 72),Z4672,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1396,Z6150,Z1396,Z1396⟩,⟨(R Z2236 u108 108),(R (R Z6882 u64 64) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3263,(R Z7758 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z562,(R (R Z5072 u15 15) u79 79),Z562,Z562⟩,⟨(R u29 Z1507 29),Z6414,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7341,Z2435,Z2435⟩,Z3647⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1799,Z6582,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7475 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1235 72),(R Z5962 u68 68),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6806 u68 68),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3020 u60 60),Z7641,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4916,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z6254,Z1419,Z1419⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7127 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3341,Z7810,Z3341,Z3341⟩⟩,⟨⟨(R u44 Z578 44),Z5172,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1581 93),Z6456,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2499 49),(R Z7407 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3733⟩,⟨⟨(R u20 Z998 20),Z5527,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1827 44),Z6658,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z7496,Z2681,Z2681⟩,Z4140⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4534,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1332,(R Z5994 u68 68),Z1332,Z1332⟩,⟨(R u109 Z2122 109),(R Z6826 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),Z7680,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z495,Z4970,Z495,Z495⟩,⟨(R u124 Z1458 124),(R Z6310 u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2322 109),Z7203,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5235 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1654,(R Z6492 u64 64),Z1654,Z1654⟩,⟨(R u113 Z2519 113),(R Z7428 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3826⟩,⟨⟨(R u93 (R u86 Z1077 86) 93),Z5580,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6696,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 Z2796 56),Z7523,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4184 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4220 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1146 86),Z5667,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1954,(R (R Z6764 u68 68) u80 80),Z1954,Z1954⟩,⟨(R u56 Z2859 56),Z7573,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4619,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1360,Z6078,Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R Z6853 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3183,(R Z7726 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z536,(R Z5049 u126 126),Z536,Z536⟩,⟨(R u93 Z1492 93),Z6372,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R Z7305 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5263 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,Z6540,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z7451 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4374,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,Z5746,Z1195,Z1195⟩,⟨(R u39 Z1982 39),(R (R Z6789 u68 68) u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2969 u60 60),(R Z7622 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4692,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R Z6941 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3309 124),Z7770,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z566,(R Z5125 u126 126),Z566,Z566⟩,⟨(R u93 Z1529 93),Z6428,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,Z7347,Z2469,Z2469⟩,Z3675⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5296 u15 15) u79 79) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),Z6590,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7481 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4492,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),(R (R Z5970 u68 68) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),(R Z6810 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3026 124),Z7648,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z455,(R (R Z4924 u15 15) u79 79),Z455,Z455⟩,⟨(R u20 Z1427 20),Z6274,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2299 45),(R Z7187 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨Z582,(R Z5181 u126 126),Z582,Z582⟩,⟨(R u93 Z1594 93),Z6464,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z7411 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3741⟩,⟨⟨(R u20 Z1002 20),Z5537,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1831,Z6666,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z7502,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4551,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z6006 u68 68),Z1341,Z1341⟩,⟨(R u44 Z2139 44),(R Z6831 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3091 124),(R Z7686 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R u29 Z1470 29),(R Z6328 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z7227,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨Z694,(R (R Z5240 u15 15) u79 79),Z694,Z694⟩,⟨(R Z1658 u80 80),Z6502,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2525 49),(R Z7432 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3832⟩,⟨⟨(R u86 Z1124 86),Z5603,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6708 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2831,Z7537,Z2831,Z2831⟩,(R (R Z4198 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4230 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,Z5708,Z1154,Z1154⟩,⟨Z1961,(R Z6773 u68 68),Z1961,Z1961⟩,⟨(R (R u56 Z2865 56) u64 64),Z7579,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4652,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1381,(R Z6112 u80 80),Z1381,Z1381⟩,⟨(R u44 Z2197 44),(R Z6859 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3235 u64 64),Z7735,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z546,(R (R Z5061 u15 15) u79 79),Z546,Z546⟩,⟨(R u93 Z1496 93),Z6386,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7312,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5270 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z6552,Z1759,Z1759⟩,⟨(R u49 Z2577 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,Z5773,Z1199,Z1199⟩,⟨(R u39 Z1996 39),(R Z6794 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2976 124),Z7628,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4730 u126 126),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1410,Z6210,Z1410,Z1410⟩,⟨(R u44 Z2246 44),Z6971,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,Z7783,Z3319,Z3319⟩⟩,⟨⟨Z570,Z5143,Z570,Z570⟩,⟨Z1553,Z6436,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z7384,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3684⟩,⟨⟨(R u20 Z990 20),(R (R Z5302 u15 15) u79 79),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1819,Z6608,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4514,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z5978 u68 68),Z1304,Z1304⟩,⟨(R u72 Z2074 72),(R Z6815 u68 68),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3031 124),(R Z7659 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z472,(R (R Z4928 u15 15) u79 79),Z472,Z472⟩,⟨Z1442,(R Z6292 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R Z7191 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R Z7845 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z594,(R (R Z5224 u15 15) u79 79),Z594,Z594⟩,⟨Z1627,Z6476,Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z7417 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩,⟨⟨(R u20 Z1006 20),Z5550,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1835 44),Z6676,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2736 56),Z7509,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z6014 u68 68),Z1347,Z1347⟩,⟨(R u44 Z2151 44),(R Z6837 u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7696 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z503,Z4997,Z503,Z503⟩,⟨(R u29 Z1474 29),(R Z6338 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z7244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨Z715,(R (R Z5246 u15 15) u79 79),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6514,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7436 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3847⟩,⟨⟨(R u86 Z1133 86),(R Z5615 u126 126),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u109 Z1917 109),(R (R Z6730 u64 64) u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7543,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4203 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4235 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1173,Z5720,Z1173,Z1173⟩,⟨Z1969,(R (R Z6780 u68 68) u80 80),Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z7584,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4667 u126 126),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1391,Z6126,Z1391,Z1391⟩,⟨Z2229,(R Z6875 u68 68),Z2229,Z2229⟩,⟨Z3258,Z7742,Z3258,Z3258⟩⟩,⟨⟨Z558,(R (R Z5066 u15 15) u79 79),Z558,Z558⟩,⟨(R u29 Z1501 29),Z6404,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7328,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3641⟩,⟨⟨(R u86 Z926 86),(R (R Z5276 u15 15) u79 79),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1763,(R Z6568 u64 64),Z1763,Z1763⟩,⟨(R u49 Z2587 49),(R Z7465 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1210 56),(R Z5868 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z2002 39),(R Z6801 u68 68),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2997 u126 126),Z7634,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z406,Z4908,Z406,Z406⟩,⟨Z1414,Z6220,Z1414,Z1414⟩,⟨(R u44 Z2253 44),(R Z7080 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3328,(R Z7793 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z574 44),(R Z5155 u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1564 29),(R Z6448 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R Z7399 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3727⟩,⟨⟨(R u20 Z994 20),Z5510,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u44 Z1823 44),Z6620,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7489,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4527,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R Z5986 u68 68),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R Z6820 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,Z7673,Z3044,Z3044⟩⟩,⟨⟨Z488,(R (R (R Z4935 u15 15) u79 79) u126 126),Z488,Z488⟩,⟨(R u124 Z1449 124),(R Z6302 u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2318 109),(R Z7198 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z5229 u15 15) u79 79),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R Z1631 u64 64),Z6484,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3767⟩,⟨⟨Z1042,Z5567,Z1042,Z1042⟩,⟨Z1847,Z6684,Z1847,Z1847⟩,⟨(R u86 Z2779 86),Z7516,(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z4170⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4593,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1352,(R Z6022 u68 68),Z1352,Z1352⟩,⟨Z2171,(R Z6842 u68 68),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7703,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z507,Z5007,Z507,Z507⟩,⟨(R u93 Z1484 93),Z6354,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z7285,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3575⟩,⟨⟨(R Z721 u80 80),(R (R Z5251 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6524,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7441 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3855⟩,⟨⟨(R u86 Z1137 86),Z5633,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1937,(R Z6750 u68 68),Z1937,Z1937⟩,⟨(R u56 Z2843 56),(R Z7556 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R (R Z4208 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4215 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1143 86),Z5663,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1948,(R Z6760 u68 68),Z1948,Z1948⟩,⟨(R u56 Z2852 56),Z7568,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4604,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z6054,Z1357,Z1357⟩,⟨(R Z2185 u108 108),(R Z6850 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),(R Z7711 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,Z5037,Z512,Z512⟩,⟨(R u93 Z1489 93),Z6366,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z7299 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨Z796,(R (R Z5259 u15 15) u79 79),Z796,Z796⟩,⟨Z1736,(R Z6532 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z7447 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4250 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1184,Z5737,Z1184,Z1184⟩,⟨Z1975,(R (R Z6785 u68 68) u80 80),Z1975,Z1975⟩,⟨Z2952,Z7608,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z332 72),Z4676,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1400,Z6154,Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R Z6936 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3296 124),Z7761,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z563 u79 79),Z5104,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1510 29),Z6416,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u44 Z2442 44),(R Z7342 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3651⟩,⟨⟨Z979,(R (R Z5284 u15 15) u79 79),Z979,Z979⟩,⟨Z1800,Z6584,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z7477 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4462 u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u86 (R u72 Z1241 72) 86),(R Z5964 u68 68),(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6807 u68 68),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3022 u60 60),(R Z7642 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4919 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1421 20),Z6258,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u44 Z2267 44) u60 60),Z7165,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3351,(R Z7814 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z579,Z5173,Z579,Z579⟩,⟨(R u93 Z1583 93),Z6458,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),(R Z7408 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3735⟩,⟨⟨(R u20 Z999 20),Z5531,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,Z6660,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7498,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4144⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4536,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1333,(R Z5996 u68 68),Z1333,Z1333⟩,⟨Z2133,(R (R Z6828 u64 64) u68 68),Z2133,Z2133⟩,⟨(R u124 Z3085 124),(R Z7681 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z496,Z4973,Z496,Z496⟩,⟨(R Z1460 u84 84),(R Z6312 u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2323 109),Z7207,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5236 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),Z6496,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z7429 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3827⟩,⟨⟨(R u93 Z1082 93),Z5588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u68 68),(R Z6700 u64 64),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7530 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4226 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1147 86),(R Z5670 u126 126),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1956,(R Z6768 u68 68),Z1956,Z1956⟩,⟨(R (R u56 Z2861 56) u64 64),Z7575,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z4620,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1369,Z6080,Z1369,Z1369⟩,⟨Z2189,(R (R Z6855 u64 64) u68 68),Z2189,Z2189⟩,⟨Z3211,(R Z7729 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z537 u15 15),Z5050,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1493 93),Z6378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6546,Z1755,Z1755⟩,⟨Z2574,(R (R Z7452 u64 64) u80 80),Z2574,Z2574⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z5754,Z1196,Z1196⟩,⟨(R u39 Z1983 39),(R (R Z6791 u68 68) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),Z7624,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4702 u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1407,Z6186,Z1407,Z1407⟩,⟨Z2241,(R Z6942 u80 80),Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u126 126),Z7771,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z567,Z5128,Z567,Z567⟩,⟨(R u93 (R u86 Z1531 86) 93),Z6430,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨Z2475,Z7349,Z2475,Z2475⟩,Z3677⟩,⟨⟨(R Z985 u84 84),(R (R Z5297 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,(R Z6598 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R (R Z5972 u68 68) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R Z6812 u68 68),Z2067,Z2067⟩,⟨(R u124 Z3028 124),(R Z7651 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,(R (R Z4925 u15 15) u79 79),Z459,Z459⟩,⟨(R u20 Z1430 20),Z6276,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2303 45),(R Z7188 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3372,(R Z7836 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u44 Z583 44),(R Z5185 u126 126),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1604 u79 79),Z6470,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2508 113),(R Z7412 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u20 Z1003 20),Z5541,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u44 Z1832 44),Z6668,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z7503,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4556,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R Z6008 u68 68),Z1342,Z1342⟩,⟨Z2144,(R Z6833 u68 68),Z2144,Z2144⟩,⟨(R u124 Z3093 124),Z7688,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z500,Z4986,Z500,Z500⟩,⟨(R u29 Z1471 29),(R Z6330 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z7229,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3536⟩,⟨⟨Z695,(R (R Z5241 u15 15) u79 79),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6504,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7433 u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3842⟩,⟨⟨(R u86 Z1125 86),Z5607,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6710 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7540,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4199 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4231 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z5710,Z1155,Z1155⟩,⟨Z1962,(R Z6775 u68 68),Z1962,Z1962⟩,⟨(R (R u56 Z2866 56) u64 64),Z7580,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z4654,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1383,Z6114,Z1383,Z1383⟩,⟨(R u44 Z2198 44),(R Z6869 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3242,Z7736,Z3242,Z3242⟩⟩,⟨⟨Z547,(R (R Z5062 u15 15) u79 79),Z547,Z547⟩,⟨(R u93 Z1497 93),(R Z6398 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z7318,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3635⟩,⟨⟨Z883,(R (R Z5271 u15 15) u79 79),Z883,Z883⟩,⟨Z1760,Z6554,Z1760,Z1760⟩,⟨(R u49 Z2578 49),(R Z7462 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,(R Z5781 u126 126),Z1201,Z1201⟩,⟨(R u39 Z1998 39),(R Z6795 u68 68),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2986 124),(R Z7629 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),(R Z4731 u126 126),(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1411,Z6212,Z1411,Z1411⟩,⟨(R u44 Z2247 44),Z6973,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3320,(R Z7786 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z571,(R Z5146 u126 126),Z571,Z571⟩,⟨(R u29 Z1554 29),Z6440,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z7390,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3710⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5305 u15 15) u79 79) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u44 Z1820 44),Z6610,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),(R Z7486 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4516,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R Z5980 u68 68),Z1307,Z1307⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6817 u64 64) u68 68),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3032 124),Z7661,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z475,(R (R Z4930 u15 15) u79 79),Z475,Z475⟩,⟨(R u124 Z1443 124),(R Z6294 u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),(R Z7194 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5225 u15 15) u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1628 u64 64),Z6478,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R Z7419 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩,⟨⟨(R u20 Z1007 20),Z5554,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1836 44),Z6678,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2748 56),Z7510,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4583 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R Z6016 u68 68),Z1348,Z1348⟩,⟨(R u44 Z2152 44),(R (R Z6838 u64 64) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7697,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z504,Z5002,Z504,Z504⟩,⟨(R u29 Z1475 29),(R Z6342 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z7245,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3566⟩,⟨⟨(R Z718 u80 80),(R (R Z5247 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6516,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7438 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3848⟩,⟨⟨(R u86 Z1134 86),Z5619,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z1920 u103 103),(R Z6738 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7544,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4204 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4236 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1175,(R Z5723 u126 126),Z1175,Z1175⟩,⟨Z1971,(R (R Z6781 u68 68) u80 80),Z1971,Z1971⟩,⟨(R u113 Z2933 113),(R Z7587 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4668 u126 126),Z300,Z300⟩,⟨Z1392,Z6132,Z1392,Z1392⟩,⟨Z2230,(R Z6876 u68 68),Z2230,Z2230⟩,⟨Z3259,Z7744,Z3259,Z3259⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5067 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1503 29),Z6406,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z7332,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3642⟩,⟨⟨(R u86 Z927 86),(R (R Z5278 u15 15) u79 79),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z7466 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5954 u68 68),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2030,(R Z6802 u68 68),Z2030,Z2030⟩,⟨Z2999,Z7635,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4910,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1415 20),(R Z6234 u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2255 44),Z7083,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3335,Z7803,Z3335,Z3335⟩⟩,⟨⟨(R u44 Z575 44),Z5156,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1566 29),Z6450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R Z7400 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3729⟩,⟨⟨(R u20 Z995 20),Z5516,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1824,Z6624,Z1824,Z1824⟩,⟨(R u124 Z2662 124),Z7490,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1328,(R Z5988 u68 68),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z6821 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3051,Z7674,Z3051,Z3051⟩⟩,⟨⟨Z489,(R (R Z4936 u15 15) u79 79),Z489,Z489⟩,⟨Z1451,(R Z6304 u80 80),Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z7199 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z5230 u15 15) u79 79),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R Z1632 u64 64),Z6486,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7423 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3771⟩,⟨⟨(R u29 Z1056 29),(R Z5575 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z6690,Z1850,Z1850⟩,⟨(R (R Z2781 u120 120) u126 126),Z7517,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),Z4595,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1353,(R Z6024 u68 68),Z1353,Z1353⟩,⟨Z2180,(R Z6843 u68 68),Z2180,Z2180⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7704 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z508,(R Z5010 u126 126),Z508,Z508⟩,⟨(R u93 Z1485 93),Z6356,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z7291 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3585⟩,⟨⟨Z722,(R (R Z5253 u15 15) u79 79),Z722,Z722⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z7442 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3856⟩,⟨⟨(R u86 Z1138 86),(R Z5645 u126 126),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1940,(R Z6751 u68 68),Z1940,Z1940⟩,⟨(R u56 Z2844 56),Z7558,(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4209 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4216 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1144 86),Z5665,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1949,(R Z6761 u68 68),Z1949,Z1949⟩,⟨(R u56 Z2853 56),Z7570,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4615 u126 126),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R Z6851 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3181 u64 64),Z7721,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z522,Z5041,Z522,Z522⟩,⟨(R u93 Z1490 93),Z6368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),(R Z7302 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R Z5261 u15 15) u79 79),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨Z1749,Z6534,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z7448 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R (R Z4251 u15 15) u79 79),Z35,Z35⟩,⟨Z1187,Z5738,Z1187,Z1187⟩,⟨Z1976,(R (R Z6787 u68 68) u80 80),Z1976,Z1976⟩,⟨Z2965,(R Z7611 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4688 u126 126),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1403,Z6156,Z1403,Z1403⟩,⟨(R Z2238 u108 108),(R Z6938 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3297 124),(R Z7762 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z564 u79 79),Z5110,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1527 93),Z6420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2453 44),Z7344,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3671⟩,⟨⟨Z980,(R (R Z5292 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1812 u103 103),Z6586,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u29 Z1255 29),(R Z5966 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2042 56),(R Z6808 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3023 u60 60),Z7643,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4920,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),Z6270,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7173 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3352,(R Z7816 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u44 Z580 44),(R Z5176 u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1590 93),Z6460,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z7409 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3738⟩,⟨⟨(R u20 Z1000 20),Z5533,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1829 44),Z6662,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),(R Z7500 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4146⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4546 u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1335,(R Z5998 u68 68),Z1335,Z1335⟩,⟨Z2136,(R Z6829 u68 68),Z2136,Z2136⟩,⟨(R u124 Z3087 124),Z7683,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z497,Z4974,Z497,Z497⟩,⟨(R u29 Z1468 29),(R Z6314 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z7212,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3471⟩,⟨⟨Z671,(R (R Z5237 u15 15) u79 79),Z671,Z671⟩,⟨(R Z1656 u80 80),Z6498,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,(R Z7430 u80 80),Z2522,Z2522⟩,Z3829⟩,⟨⟨(R u93 Z1083 93),Z5593,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6702,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u39 Z2807 39),Z7531,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4227 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5671,Z1148,Z1148⟩,⟨Z1957,(R Z6770 u68 68),Z1957,Z1957⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7577 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4649,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1370,Z6082,Z1370,Z1370⟩,⟨(R u44 Z2191 44),(R Z6857 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3232 u64 64),(R Z7731 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z541,(R (R Z5059 u15 15) u79 79),Z541,Z541⟩,⟨(R u93 Z1494 93),Z6380,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z7308,Z2382,Z2382⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5267 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6548,Z1756,Z1756⟩,⟨Z2575,(R Z7455 u80 80),Z2575,Z2575⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5768,Z1197,Z1197⟩,⟨(R u39 Z1984 39),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2972 u60 60),Z7625,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4704 u126 126),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1408,Z6188,Z1408,Z1408⟩,⟨(R u44 Z2243 44),(R Z6944 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3317,Z7772,Z3317,Z3317⟩⟩,⟨⟨Z568,Z5138,Z568,Z568⟩,⟨(R u93 Z1532 93),Z6432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u108 108),Z7351,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3680⟩,⟨⟨(R Z986 u84 84),(R (R Z5298 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6600 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7483 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z5974 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2069 72),(R Z6813 u68 68),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3029 124),Z7654,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z466,(R (R Z4926 u15 15) u79 79),Z466,Z466⟩,⟨(R Z1436 u60 60),Z6278,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2312 45),(R Z7189 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z7839 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z5222 u15 15) u79 79),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1606,Z6472,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z7413 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩,⟨⟨(R u20 Z1004 20),Z5545,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1833 44),(R Z6672 u64 64),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z7504,Z2731,Z2731⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4561,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z6010 u68 68),Z1344,Z1344⟩,⟨(R u44 Z2148 44),(R Z6834 u68 68),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z3096 124),Z7689,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z501,Z4992,Z501,Z501⟩,⟨(R u29 Z1472 29),(R Z6334 u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z7237 u64 64),Z2329,Z2329⟩,Z3538⟩,⟨⟨Z696,(R (R Z5242 u15 15) u79 79),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7434 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3843⟩,⟨⟨(R u86 Z1128 86),Z5608,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u109 Z1905 109),(R Z6712 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),Z7541,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4200 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4232 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1170,(R Z5715 u126 126),Z1170,Z1170⟩,⟨Z1963,(R (R Z6778 u64 64) u68 68),Z1963,Z1963⟩,⟨Z2893,Z7582,Z2893,Z2893⟩⟩,⟨⟨(R u86 Z290 86),Z4656,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1388,Z6118,Z1388,Z1388⟩,⟨(R u44 Z2199 44),(R Z6870 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3246,Z7737,Z3246,Z3246⟩⟩,⟨⟨Z548,(R (R Z5063 u15 15) u79 79),Z548,Z548⟩,⟨(R u93 Z1498 93),(R Z6400 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7321,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3637⟩,⟨⟨(R u20 Z897 20),(R (R Z5272 u15 15) u79 79),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1761,Z6556,Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z7463 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),Z5797,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1999 39),(R Z6798 u68 68),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2987 124),(R Z7631 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),(R Z4732 u126 126),(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1412,Z6214,Z1412,Z1412⟩,⟨(R u44 Z2249 44),(R Z6991 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3324,Z7787,Z3324,Z3324⟩⟩,⟨⟨(R u44 Z572 44),Z5147,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1555 29),Z6444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7394 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3725⟩,⟨⟨(R u20 Z992 20),(R (R Z5306 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1821,Z6612,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4518,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,(R Z5982 u68 68),Z1322,Z1322⟩,⟨Z2083,(R Z6818 u68 68),Z2083,Z2083⟩,⟨(R u124 Z3034 124),Z7662,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,(R (R Z4931 u15 15) u79 79),Z478,Z478⟩,⟨Z1445,(R Z6296 u80 80),Z1445,Z1445⟩,⟨(R u109 Z2316 109),(R Z7196 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R Z7847 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5226 u15 15) u79 79),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R Z1629 u64 64),Z6480,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2513 113),(R Z7420 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩,⟨⟨(R u20 Z1008 20),Z5558,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1838 44),Z6680,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2759 u22 22),(R Z7511 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z4164⟩⟩,⟨⟨⟨Z244,Z4587,Z244,Z244⟩,⟨Z1349,(R Z6018 u68 68),Z1349,Z1349⟩,⟨Z2156,(R Z6839 u68 68),Z2156,Z2156⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7699,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z505,Z5005,Z505,Z505⟩,⟨(R u29 Z1478 29),(R Z6344 u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2333 45),(R Z7247 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3569⟩,⟨⟨(R Z719 u80 80),(R (R Z5248 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6518,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7439 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3849⟩,⟨⟨(R u86 Z1135 86),Z5620,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1924,(R Z6748 u68 68),Z1924,Z1924⟩,⟨(R Z2839 u103 103),(R Z7545 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4246 u15 15) u79 79) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,Z5724,Z1179,Z1179⟩,⟨Z1972,(R (R Z6782 u68 68) u80 80),Z1972,Z1972⟩,⟨(R u113 Z2939 113),(R Z7596 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u39 Z319 39),Z4670,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1394,Z6146,Z1394,Z1394⟩,⟨Z2232,(R (R Z6877 u64 64) u68 68),Z2232,Z2232⟩,⟨Z3260,Z7754,Z3260,Z3260⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5068 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1504 29),Z6408,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z7334,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3644⟩,⟨⟨(R Z933 u84 84),(R (R Z5279 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),Z6578,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4448,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1229 86),(R Z5956 u68 68),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u39 Z2032 39),(R Z6803 u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3012,Z7637,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),Z4911,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z6238,Z1416,Z1416⟩,⟨(R u44 Z2260 44),Z7087,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨Z576,Z5160,Z576,Z576⟩,⟨(R u29 Z1568 29),Z6452,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),(R Z7401 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3730⟩,⟨⟨(R u20 Z996 20),Z5521,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1825,Z6654,Z1825,Z1825⟩,⟨(R u124 Z2668 124),Z7493,(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R Z5990 u68 68),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R Z6823 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R Z7677 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z491,Z4968,Z491,Z491⟩,⟨(R u124 Z1452 124),(R Z6306 u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),(R Z7200 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5233 u15 15) u79 79) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1650,Z6488,Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z7425 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3813⟩,⟨⟨(R u93 (R u86 Z1070 86) 93),Z5576,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1856,Z6692,Z1856,Z1856⟩,⟨Z2787,Z7518,Z2787,Z2787⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),Z4596,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1354,(R (R Z6026 u64 64) u68 68),Z1354,Z1354⟩,⟨Z2182,(R Z6844 u68 68),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7706,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z509,Z5011,Z509,Z509⟩,⟨(R u93 Z1486 93),Z6358,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z7295 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3589⟩,⟨⟨Z789,(R (R (R Z5256 u15 15) u79 79) u126 126),Z789,Z789⟩,⟨Z1723,(R Z6529 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3857⟩,⟨⟨(R u86 Z1139 86),Z5646,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1943,(R Z6752 u68 68),Z1943,Z1943⟩,⟨(R u56 Z2846 56),Z7559,(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4210 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4219 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1145 86),Z5666,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1951,(R (R Z6763 u64 64) u68 68),Z1951,Z1951⟩,⟨(R u56 Z2856 56),Z7572,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z282,(R Z4616 u126 126),Z282,Z282⟩,⟨Z1359,Z6072,Z1359,Z1359⟩,⟨Z2187,(R Z6852 u68 68),Z2187,Z2187⟩,⟨(R Z3182 u64 64),Z7725,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z534 u15 15),Z5042,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1491 93),Z6370,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z7303 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5262 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z6536,Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z7449 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4252 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R Z5745 u126 126),Z1193,Z1193⟩,⟨(R u39 Z1978 39),(R (R Z6788 u68 68) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2967 u60 60),Z7618,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z382 72),Z4691,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1405,(R Z6166 u64 64),Z1405,Z1405⟩,⟨(R Z2239 u108 108),(R Z6940 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3300,(R Z7765 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z565,Z5122,Z565,Z565⟩,⟨(R u93 (R u86 Z1528 86) 93),Z6426,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R Z2459 u64 64),Z7345,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3672⟩,⟨⟨(R Z983 u84 84),(R (R Z5293 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),Z6588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7479 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1281 93),(R Z5968 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2044 56),(R Z6809 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3024 u60 60),Z7646,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4923 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z6272,Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z7177,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z7833,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z581 44),Z5177,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1592 93),Z6462,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3739⟩,⟨⟨(R u20 Z1001 20),Z5535,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1830,Z6664,Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7501,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4148⟩⟩,⟨⟨⟨Z194,Z4550,Z194,Z194⟩,⟨Z1336,(R Z6000 u68 68),Z1336,Z1336⟩,⟨(R u44 Z2138 44),(R Z6830 u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3089 124),(R Z7684 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z498,(R Z4977 u126 126),Z498,Z498⟩,⟨(R u29 Z1469 29),(R Z6326 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z7224,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨Z682,(R (R Z5238 u15 15) u79 79),Z682,Z682⟩,⟨(R Z1657 u80 80),Z6500,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2524 49),(R Z7431 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3830⟩,⟨⟨(R u86 Z1122 86),Z5599,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6704,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2828,Z7533,Z2828,Z2828⟩,(R (R Z4197 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4228 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R Z5700 u126 126),Z1151,Z1151⟩,⟨Z1960,(R Z6771 u68 68),Z1960,Z1960⟩,⟨(R (R u56 Z2864 56) u64 64),Z7578,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z4651,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1380,Z6088,Z1380,Z1380⟩,⟨(R u44 Z2192 44),(R Z6858 u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3234 u64 64),Z7733,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z542,(R (R Z5060 u15 15) u79 79),Z542,Z542⟩,⟨(R u93 Z1495 93),Z6382,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z7311,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5268 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,Z6550,Z1758,Z1758⟩,⟨(R u49 Z2576 49),(R Z7459 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4414 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,(R Z5772 u126 126),Z1198,Z1198⟩,⟨(R u39 Z1987 39),(R Z6793 u68 68),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2975 124),(R Z7626 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4708,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1409,Z6204,Z1409,Z1409⟩,⟨(R u44 Z2244 44),Z6951,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z569 44),Z5141,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z6434,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7352 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3682⟩,⟨⟨Z988,(R (R (R Z5301 u15 15) u79 79) u126 126),Z988,Z988⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7484 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R Z5976 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2071 72),(R Z6814 u68 68),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3030 124),Z7658,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z471,(R (R Z4927 u15 15) u79 79),Z471,Z471⟩,⟨Z1440,Z6282,Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R Z7190 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,Z7844,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5223 u15 15) u79 79),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1623,Z6474,Z1623,Z1623⟩,⟨(R u113 Z2510 113),(R Z7414 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨(R u20 Z1005 20),(R Z5549 u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,Z6674,Z1834,Z1834⟩,⟨Z2734,Z7506,Z2734,Z2734⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4564,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,(R Z6012 u68 68),Z1346,Z1346⟩,⟨(R u44 Z2150 44),(R Z6835 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7691,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z502,Z4996,Z502,Z502⟩,⟨(R u29 Z1473 29),(R Z6336 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z7240,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3540⟩,⟨⟨Z714,(R (R (R Z5245 u15 15) u79 79) u126 126),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7435 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3845⟩,⟨⟨(R u86 Z1132 86),Z5611,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u109 Z1906 109),(R Z6725 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7542,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4202 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4234 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1171,Z5718,Z1171,Z1171⟩,⟨Z1967,(R (R Z6779 u68 68) u80 80),Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z7583,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z291,(R Z4666 u126 126),Z291,Z291⟩,⟨Z1389,Z6122,Z1389,Z1389⟩,⟨Z2209,(R (R Z6873 u64 64) u68 68),Z2209,Z2209⟩,⟨Z3255,(R Z7740 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z554,(R (R Z5064 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1499 93),Z6402,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z7323,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3639⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5275 u15 15) u79 79) u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1762,Z6562,Z1762,Z1762⟩,⟨(R u49 Z2586 49),(R Z7464 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5810,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u39 Z2001 39),(R Z6800 u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2988 124),Z7633,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R Z4904 u15 15) u79 79),(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1413,Z6216,Z1413,Z1413⟩,⟨(R u44 Z2251 44),Z7029,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3326,Z7789,Z3326,Z3326⟩⟩,⟨⟨Z573,Z5150,Z573,Z573⟩,⟨(R u29 Z1557 29),(R Z6446 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7398 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3726⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1822,Z6616,Z1822,Z1822⟩,⟨Z2628,(R (R Z7488 u64 64) u80 80),Z2628,Z2628⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4526,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,(R Z5984 u68 68),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z6819 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3035 124),Z7663,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z486,(R (R Z4932 u15 15) u79 79),Z486,Z486⟩,⟨(R u124 Z1446 124),(R Z6300 u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2317 109),(R Z7197 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3430,(R Z7848 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5228 u15 15) u79 79),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1630 u64 64),Z6482,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2514 113),(R Z7421 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩,⟨⟨(R u20 Z1009 20),Z5566,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,Z6682,Z1845,Z1845⟩,⟨(R u86 Z2770 86),Z7514,(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z4168⟩⟩,⟨⟨⟨Z247,Z4588,Z247,Z247⟩,⟨Z1350,(R Z6020 u68 68),Z1350,Z1350⟩,⟨Z2161,(R Z6840 u68 68),Z2161,Z2161⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7701,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z506,Z5006,Z506,Z506⟩,⟨(R u29 Z1483 29),Z6350,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z7280,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3572⟩,⟨⟨(R Z720 u80 80),(R (R Z5249 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7440 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3854⟩,⟨⟨(R u86 Z1136 86),Z5632,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1936,(R (R Z6749 u68 68) u80 80),Z1936,Z1936⟩,⟨(R u56 Z2841 56),Z7552,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4207 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4247 u15 15) u79 79) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z5732,Z1180,Z1180⟩,⟨Z1973,(R (R Z6783 u68 68) u80 80),Z1973,Z1973⟩,⟨Z2942,Z7603,Z2942,Z2942⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4671,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨Z2235,(R (R Z6880 u64 64) u68 68),Z2235,Z2235⟩,⟨Z3261,Z7755,Z3261,Z3261⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z5071 u15 15) u79 79) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1506 29),Z6412,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z7339,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3645⟩,⟨⟨Z936,(R (R Z5280 u15 15) u79 79),Z936,Z936⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z7474 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u72 Z1230 72) 86),(R Z5958 u68 68),(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6805 u64 64) u68 68),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3018,Z7638,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4914,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),Z6246,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u44 Z2265 44) u60 60),Z7114,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3339,Z7808,Z3339,Z3339⟩⟩,⟨⟨Z577,(R Z5163 u126 126),Z577,Z577⟩,⟨(R u93 Z1580 93),Z6454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z7405 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3732⟩,⟨⟨(R u20 Z997 20),Z5526,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u44 Z1826 44),Z6656,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7495,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R Z5992 u68 68),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R Z6824 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),Z7678,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z492,Z4969,Z492,Z492⟩,⟨(R u124 Z1455 124),(R Z6308 u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5234 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1653 u80 80),(R Z6490 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z7426 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3823⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),(R Z5579 u126 126),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R Z1865 u108 108),Z6694,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7521 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4183 u126 126)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4600,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1355,(R (R Z6028 u64 64) u68 68),Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R (R Z6847 u64 64) u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7708,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z510,Z5014,Z510,Z510⟩,⟨(R u93 Z1487 93),Z6360,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R Z7296 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3591⟩,⟨⟨Z790,(R (R Z5257 u15 15) u79 79),Z790,Z790⟩,⟨Z1734,(R Z6530 u64 64),Z1734,Z1734⟩,⟨(R u113 Z2553 113),(R Z7444 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861⟩,⟨⟨(R u86 Z1140 86),Z5653,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1945,(R Z6753 u68 68),Z1945,Z1945⟩,⟨(R u56 Z2847 56),(R Z7560 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4211 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28255 ok28255)
