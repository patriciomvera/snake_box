import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s30801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 7969885253729721565240) (lf 57349)) (node (lf 15637880999) (lf 7379472335485979164702) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 1130533257969762312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908965) (lf 135250333057104) (lf 1908965) (lf 1908965))) (node (node (lf 4899086345) (lf 13087522846) (lf 4899086345) (lf 4899086345)) (node (lf 1369129474381430800) (lf 98967589650476) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16309199059) (lf 698140415546802196) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 81373255860236) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175837705) (lf 963877534855512118) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558581) (lf 9298167915131978907694) (lf 35737953558581) (lf 35737953558581)) (node (lf 794713) (lf 15838961772) (lf 794713) (lf 794713)) (node (lf 17249050849) (lf 135249863294996) (lf 17249050849) (lf 17249050849))) (node (node (lf 5973155849) (lf 1135023667417153620) (lf 5973155849) (lf 5973155849)) (node (lf 12953575599) (lf 117660629778496) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 138004547862576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 129754720993336) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3178869) (lf 8781623064364780814404) (lf 1597579)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 747682759690207244) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788191944442740780) (lf 1130538761970434152) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1130522263658627092) (lf 121510599237781) (lf 121510599237781)) (node (lf 974963) (lf 135249326424076) (lf 974963) (lf 974963))) (node (node (lf 14161207443) (lf 963875879145463872) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 7822320306140008218676) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 101165136543766) (lf 3547567) (lf 3547567))) (node (node (lf 1288081174635470862) (lf 6715389541134645952528) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1153027620231151800) (lf 9298113886230101524552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1130534360702631992) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 129755660517446) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 9076897081329353392216) (lf 10000343173)) (node (lf 130303739076749) (lf 7896071241543333707806) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1071941932861472780) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960495) (lf 81372987424776) (lf 7449960495) (lf 7449960495))) (node (node (lf 774698310208405636) (lf 900815593925050414) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 6715425586424339398702) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 891797948437413910) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 1153003977508569102) (lf 7986913369) (lf 7986913369))) (node (node (lf 954862087049461892) (lf 1135017070347386952) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 9298122882434240004148) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 137999849750566) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 107763145932836) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 9297942718657935556624) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 138552827412566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (node (lf 3244363) (lf 17181638744) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 8265096195010743402526) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 1130504671069667342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938927759) (lf 954862082686738484) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 105564793733166) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 11141341222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 140747018207246) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 14227767363) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 116560447045686) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 1130537658029604902) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326245) (lf 12348489776) (lf 3326245) (lf 3326245))) (node (node (lf 10846928735012479320070) (lf 7822320286348798918672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 1130494775062216712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1130534361642156102) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 140748628820006) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1153056756886061112) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 8264916051025648255006) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 1130537656016338952) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1130533263338471512) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 1008913529518686238) (lf 9731907717) (lf 9731907717)) (node (lf 7717969971) (lf 7379517379178834346028) (lf 7717969971) (lf 7717969971)) (node (lf 16309182611) (lf 1130493676355878932) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 675616913140924428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035244958226898321416) (lf 900825483422752832) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362543159) (lf 100067638165556) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 16846323828) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304157438144) (lf 1044916484390125588) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1261056277933621256) (lf 1135030264486920288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819226783) (lf 9298113881832055013440) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 138005084799024) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 108864805060676) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3424633) (lf 140750776565830) (lf 1089541)) (node (lf 26941055131685) (lf 9297969747952281223198) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 882790748511567884) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 1099009161364930670) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3020038157) (lf 13087637548) (lf 3020038157) (lf 3020038157)) (node (lf 93089501971846011145191444) (lf 9298059827641410191404) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1130534358286712852) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 76971183046668) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704425491) (lf 1135012667535679552) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 112162266251316) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415)) (node (lf 3227913) (lf 129752439291926) (lf 3227913) (lf 3227913))) (node (node (lf 999886538786652302) (lf 94567664025616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 117661435084876) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852630117) (lf 140749837656120) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 14496235600) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 1153056760107286632) (lf 11074117765)) (node (lf 1062952877763674252) (lf 7822320294045380313118) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 1107970729880502284) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 82472499068936) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 13087653934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 972862741730230294) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986683961) (lf 101164599672846) (lf 7986683961) (lf 7986683961))) (node (node (lf 3691175955) (lf 13691805772) (lf 3691175955) (lf 3691175955)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 891803996086911014) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 127554355527716) (lf 3473693) (lf 3473693))) (node (node (lf 10773348927598900822020) (lf 7822230214356251344912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 9298167936022699835476) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 134156257230956) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 6641611587432091074604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 85221681266702) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577896691) (lf 828737103596027912) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 1135006073083625524) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 9298023799943902789678) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 12349300792) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 82473304375316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870386419851410) (lf 14362001475) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 138001057775664) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 14496235568) (lf 3309863) (lf 3309863))) (node (node (lf 12282355879) (lf 7822338300747308433424) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 1130504670667014152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527)) (node (lf 3539291) (lf 1062940778772955174) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 9076689904751377694788) (lf 1335429)) (node (lf 127554490237064) (lf 7084333437505344225310) (lf 127554490237064) (lf 127554490237064)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478765) (lf 1130538760896692312) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900799099506311300) (lf 783720904101576748) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308936883) (lf 8264961094718503436332) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 828747553519894548) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 101164465455116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731948680) (lf 12885426211) (lf 9731948680) (lf 9731948680)) (node (lf 466997) (lf 7379562419573154644020) (lf 466997) (lf 466997)) (node (lf 123159866687688) (lf 2097403) (lf 123159866687688) (lf 123159866687688)) (node (lf 3219847) (lf 882786896194338836) (lf 3219847) (lf 3219847))) (node (node (lf 156134677839884) (lf 6715326490739862650896) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806208975238779568176) (lf 112163608428616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 129755526299716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1044953867785797712) (lf 4630585349)) (node (lf 59926403964941) (lf 100066161770526) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 85221547048972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484301) (lf 140753461534830) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 1135001675037114412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 16845553686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805995245751) (lf 9076689873965052117004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687637) (lf 918844280247222339) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 9298077846437966217268) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667)) (node (lf 3195149) (lf 7305739397988488773654) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8265096220299510841420) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 107762542051396) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 16375513168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 878296495001272336) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 7896125284738862252062) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 698140415144149006) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 90169080578056) (lf 17248936169) (lf 17248936169))) (node (node (lf 25840603750411) (lf 819754099167117364) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796967) (lf 9297969756748374245422) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1130533258909286422) (lf 119311441649815) (lf 119311441649815)) (node (lf 7047159865) (lf 118756785979406) (lf 7047159865) (lf 7047159865))) (node (node (lf 5838921751) (lf 963882476215304259) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 972868789379727398) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 17181212708) (lf 3408159) (lf 3408159))) (node (node (lf 15369347237) (lf 7527091316375616405520) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 698136016694919176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 138001997496390) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 17181818990) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 7527055302971760164908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 1130531059349127182) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 7969876220142187741192) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 900827140072210486) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 7896125293534955274286) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 13288824902) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131196) (lf 101165002326036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825393685) (lf 15033983072) (lf 3825393685) (lf 3825393685)) (node (lf 532543) (lf 109964048269376) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 138001997414448) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391789) (lf 16375513136) (lf 3391789) (lf 3391789))) (node (node (lf 15503646887) (lf 117657408552976) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 1130512367248523272) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 127553751547984) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 972885277557686320) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1062957271447371844) (lf 1335431)) (node (lf 3154485291) (lf 6715425577628246376478) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 10403020812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944845590604) (lf 1071984265065775208) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 7896071249239915102252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308436063486623764) (lf 891797948303196180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1135041812513849524) (lf 118756651761676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3422740499) (lf 954868679756505152) (lf 3422740499) (lf 3422740499)) (node (lf 12953526455) (lf 8265006135112823734324) (lf 12953526455) (lf 12953526455)) (node (lf 190221820510282) (lf 137999715532836) (lf 190221820510282) (lf 190221820510282)) (node (lf 3350935) (lf 1153055654958497812) (lf 3350935) (lf 3350935))) (node (node (lf 156134677839884) (lf 86871082516496) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187618913452080) (lf 117661166649416) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990851) (lf 138001057972280) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 17181474884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 1071986461069115472) (lf 2483200005)) (node (lf 59926403915789) (lf 9297978755151535980574) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 1044920335097200652) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307497500845) (lf 140753998405750) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743109) (lf 819750800632234030) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 138550008840236) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 137998776008726) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 9003074034455920082956) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966046916740) (lf 954873077803057219) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466539) (lf 138550545711156) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1107975678689460260) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 140747555340310) (lf 3408145) (lf 3408145))) (node (node (lf 1351843) (lf 7527055287578597376016) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 117661971955796) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 129756868477016) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 864780748316999696) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 117658348077086) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 738675560569667598) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819116) (lf 108860778528776) (lf 17181819116) (lf 17181819116))) (node (node (lf 87420906365067) (lf 918833290969448500) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1130538756467507222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 135249460641806) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 7822338321638029361206) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 118758396592166) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 10402988040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 7305793448880598712356) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 9297942734051098345516) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396644407632368042000) (lf 1130534357884059662) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566579) (lf 1062924286098538504) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361898509) (lf 12215148598) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 117659421818926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 14496784472) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 127553281785876) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5973155863) (lf 963886874261880899) (lf 5973155863) (lf 5973155863)) (node (lf 4228243487) (lf 7896125303430559924288) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 138003205521456) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 108863999754296) (lf 3178801) (lf 3178801))) (node (node (lf 12416508069) (lf 6420241643651337650206) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 1130522262853320712) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 130852286480464) (lf 15638257865) (lf 15638257865)) (node (lf 3162467) (lf 140751984590896) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 972878680488017976) (lf 90117)) (node (lf 15637733513) (lf 7527046288075924013086) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 1071941932593037320) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908937) (lf 138005219033168) (lf 1908937) (lf 1908937))) (node (node (lf 9740205138888510980100) (lf 954852741804097566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369129474381414416) (lf 7896017206044386557996) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 1130485979774369812) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 6124985642184786214924) (lf 7852433461) (lf 7852433461))) (node (node (lf 44531361882121) (lf 1008906383028650038) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 7084369478396991160372) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 16846258284) (lf 729161) (lf 729161)) (node (lf 17249050817) (lf 17181081620) (lf 17249050817) (lf 17249050817))) (node (node (lf 1261056275651919880) (lf 1135024764781297750) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575583) (lf 123158187999296) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 130852286480432) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 130854232637496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1153040265016705092) (lf 1335443)) (node (lf 11745452171) (lf 7822230222052832739358) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 85221546786828) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484331) (lf 140753058881640) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140957195) (lf 918828892922937388) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864357) (lf 7822320301741961707564) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 1044920335634071572) (lf 134704738771141) (lf 134704738771141)) (node (lf 974951) (lf 17181016076) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 7896107282434980642868) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587)) (node (lf 3383707) (lf 107762206408726) (lf 3383707) (lf 3383707))) (node (node (lf 105014031999119) (lf 7084324422609508073488) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 8265105225299742343240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1098979474550980664) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 130855172161606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 1153055659521900632) (lf 11074084997)) (node (lf 846771849111306380) (lf 8265006123018195828766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1130534357749841932) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7231790284410349322248) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 900827139535339566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 7084360467899201519662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130512368188047382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 90169483231246) (lf 7986913337) (lf 7986913337))) (node (node (lf 116560313360516) (lf 13690830883) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056347) (lf 9298167918430513791028) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 1130504672680280102) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 108862657576996) (lf 3375389) (lf 3375389))) (node (node (lf 10773132750418740527108) (lf 7084360451406527102992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1098986071620747332) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 134155988795496) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 13087408144) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 8265105202209998159902) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 882790748645785614) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679251) (lf 135249057988616) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911371) (lf 963869282075574307) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 7822284274044454305838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 16845684774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598835772) (lf 828740402130911246) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 118209782145159) (lf 14228676692) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 117659958689846) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818512) (lf 1107976778201088038) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 13153894448) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912193109418018) (lf 7896107262643771342864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 85221278351368) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1098987171132375110) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 7969822193439333613606) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 891820483728162884) (lf 1106053)) (node (lf 15637880969) (lf 9297933719155262193694) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 1107970729612066824) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 1071975468972752984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 1134996726899245086) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 7527091331768779194412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 90169349013516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 900827140743299136) (lf 79724190736521) (lf 79724190736521)) (node (lf 466999) (lf 7896026217641687826484) (lf 466999) (lf 466999)) (node (lf 123709622493385) (lf 16510050422) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 9002839851673342902292) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 6346391609265000529936) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 8265105220901695832128) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876131) (lf 135250333057072) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 13153992772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3449251) (lf 9076770970644182138950) (lf 872488965)) (node (lf 26941055131661) (lf 7084369466302363254814) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167521805) (lf 954857689941966892) (lf 5167521805) (lf 5167521805)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 1130537656821645332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896983) (lf 972854491231944716) (lf 7986896983) (lf 7986896983))) (node (node (lf 172037) (lf 1135014321366990912) (lf 172037) (lf 172037)) (node (lf 1548459) (lf 7822338320538517733428) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1130531060825522212) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 134150485868566) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459926) (lf 7822194185559232315408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 140754334187576) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 15570108496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 1153056760509939822) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 7896107270340352737310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 1130538755796418572) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877742) (lf 7305586267904576503816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891648401540) (lf 954858789453594670) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 7822230230848925761582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1130522263792844822) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 107761669537806) (lf 7852597337) (lf 7852597337))) (node (node (lf 2080563207) (lf 954875282128011340) (lf 2080563207) (lf 2080563207)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1130512369261789222) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 129753378816036) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044026257412) (lf 9297969740255699828752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 9298167937122211463254) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 140750642962500) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 135255768875116) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9597689991) (lf 1135014318145765392) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 6715398563727063498796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 137998239399950) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 7969822176946659196936) (lf 16443662547) (lf 16443662547))) (node (node (lf 783705509597364358) (lf 864791194952532022) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 7527172397661583638574) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 16845832248) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 90169885884436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963870385950048390) (lf 14362894422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 8265105215404137693238) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942040) (lf 107762541953072) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 15570108464) (lf 3326247) (lf 3326247))) (node (node (lf 11745419399) (lf 8265060158517142978576) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 882790748243132424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 140750777180230) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 9076770953051996094502) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1153030369411907652) (lf 1597573)) (node (lf 127555698213000) (lf 95668115193886) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852041) (lf 698139315498287116) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 140751985139800) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739467) (lf 810742501865848876) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 9297978762848117375020) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 107761535320076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731932296) (lf 12886237248) (lf 9731932296) (lf 9731932296)) (node (lf 532537) (lf 7527136372163099492404) (lf 532537) (lf 532537)) (node (lf 123159866671304) (lf 747687708499165220) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227907) (lf 891794095449096212) (lf 3227907) (lf 3227907))) (node (node (lf 19059081228) (lf 7084261372214724771856) (lf 19059081228) (lf 19059081228)) (node (lf 1441187619047702584) (lf 7822338331533634011208) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 891813891691561016) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 130855037943876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1071975465952673872) (lf 1409392645)) (node (lf 26941055082509) (lf 7822239229252087496734) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 137998105182220) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980484269) (lf 1130538762775740532) (lf 16980484269) (lf 16980484269))) (node (node (lf 95117487743115) (lf 1135014320024813612) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 116559775957036) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 738675561106538518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 1062926485121794060) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5704687637) (lf 918844288233209928) (lf 5704687637) (lf 5704687637)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1130534359360454692) (lf 2056395) (lf 2056395)) (node (lf 3244301) (lf 828744800177422358) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 8265105227498765598796) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 138001863278660) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 16509747280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 783715955024183312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 8265060166213724373022) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1130485979371716622) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248919785) (lf 9127198728) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603750407) (lf 864790095440904244) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796951) (lf 7084369475098456277038) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 1130534358420930582) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862825528) (lf 127552879132686) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650327059) (lf 1008918477656555596) (lf 30238650327059) (lf 30238650327059)) (node (lf 499765) (lf 7896107283534492270646) (lf 499765) (lf 499765)) (node (lf 778271) (lf 1130522264866586662) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 101166210285606) (lf 3440927) (lf 3440927))) (node (node (lf 12148056197) (lf 100065222246416) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 698139315229851656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 972886381565771846) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 135256305746036) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 1062934733740933134) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16309182643) (lf 891787498379329544) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 918834384642424867) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8265060175009817395246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729175) (lf 16845946950) (lf 729175) (lf 729175)) (node (lf 9445872513900345000124) (lf 107762072190996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972877333) (lf 16912769148) (lf 5972877333) (lf 5972877333)) (node (lf 4228309039) (lf 8265042170506912530496) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 10402529328) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457325) (lf 16509747248) (lf 3457325) (lf 3457325))) (node (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 85221278613512) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 138004279394384) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 118753162035248) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 140750642348100) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 7084360459103108497438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 16845471756) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788191944845590572) (lf 1130534363923857512) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 878301994438541356) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1130512368053829652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1103514964915290292) (lf 127552744914956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 954870336271843392) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1153056754470141972) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 9297870661063897497616) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 123158724870216) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 1130522266074546232) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 13288210502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 140753863868496) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 7527136360068471586846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1130531059214909452) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 76974940848136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787525) (lf 864786790262095907) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025301) (lf 8265096202707324796972) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130504671606538262) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805122822326) (lf 1153056753933271052) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 116558232961156) (lf 963880277192015939) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466523) (lf 7896161325630509187124) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (node (lf 3375385) (lf 1153056754604359702) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 130856380121176) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 878307490117713936) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 123155906297886) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1130493675953225742) (lf 130306960629957) (lf 130306960629957)) (node (lf 17181819112) (lf 9127460872) (lf 17181819112) (lf 17181819112))) (node (node (lf 96216999387275) (lf 918841538447507508) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 140747891458070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 17181032462) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 1135019269370642508) (lf 118209782145171) (lf 118209782145171)) (node (lf 1024061) (lf 7896125297933001785398) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1130533259983028262) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 129753513033766) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1062958374113345606) (lf 7986798663) (lf 7986798663)) (node (lf 3539285) (lf 8560172045895129923620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 900809546275553310) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 6715425585324827770924) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1098963530759962638) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 140746615816200) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175854089) (lf 954863187500105782) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729173) (lf 16846094424) (lf 729173) (lf 729173)) (node (lf 210014640652350) (lf 129752305074196) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3825377289) (lf 1008922877850550356) (lf 3825377289) (lf 3825377289)) (node (lf 516143) (lf 8265060184905422045248) (lf 516143) (lf 516143)) (node (lf 827427) (lf 127553751547952) (lf 827427) (lf 827427)) (node (lf 3211569) (lf 12348686392) (lf 3211569) (lf 3211569))) (node (node (lf 11208532105) (lf 6641602572536254922782) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 1044920334828765192) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 138004682096720) (lf 1908967) (lf 1908967)) (node (lf 3195235) (lf 140753461166128) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 140749837041720) (lf 90119)) (node (lf 12416491657) (lf 94568603549726) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 1130534357481406472) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 17181139024) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907719) (lf 954849988058832926) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 10403086356) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 7231790286609372577804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398541) (lf 1135007172595253302) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 7379517383576880857140) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 15973179502) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224555201) (lf 891794094777827348) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1261056277933637652) (lf 1135024762163740739) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 138004682096688) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 135252279214136) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3375481) (lf 972886377069412422) (lf 1597587)) (node (lf 15772016811) (lf 7896017198347805163550) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 828747552983023628) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 1130534364192292972) (lf 15906726093) (lf 15906726093))) (node (node (lf 3020005387) (lf 918841537910636588) (lf 3020005387) (lf 3020005387)) (node (lf 64325255864341) (lf 7896107278036934131756) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 1130531059751780372) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 738667310071709708) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 1008913531800387648) (lf 1220629) (lf 1220629)) (node (lf 1414164371881738282) (lf 8265042163909842763828) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827027) (lf 972867689868099620) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 10066984982) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 7379472327789397770256) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441922748) (lf 9298122893429356281928) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 1130537659237564472) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 135253218738246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 1153056759033544792) (lf 13221568645)) (node (lf 1062952877763674276) (lf 9298023791147809767454) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 1098963530625744908) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493627318318) (lf 7305577260705321746440) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046280383705464964) (lf 918829992434565166) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 7379508373079091216430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 85222218137622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815065) (lf 91268994875406) (lf 7986815065) (lf 7986815065))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 7379562420672666271798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1135030266232471756) (lf 882796796832153638) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3391773) (lf 11006509092) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599370608674) (lf 7527082309176361648144) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 8265105231896812109908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3178833) (lf 135255500439656) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617434119) (lf 954842291477438480) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 9298122870339612098590) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 891797947900542990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679219) (lf 17180983304) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1269808) (lf 1777753) (lf 1777753)) (node (lf 208915598770236) (lf 140747018469390) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 819742003734659206) (lf 14362001443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 123157516910646) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769360) (lf 1130538757541249062) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 13288128560) (lf 3211559) (lf 3211559))) (node (node (lf 10847144907794593103878) (lf 8265042144118633463824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 137997836484616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863)) (node (lf 3391835) (lf 9076626837863919976486) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 7969885260326791331908) (lf 1138821)) (node (lf 101166211170440) (lf 6641611579735509680158) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1130534362850115672) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 1134993975838007326) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 91268860657676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 918839888039215168) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 8264961099116549947444) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 16846340214) (lf 123159866687700) (lf 123159866687700)) (node (lf 3187075) (lf 9076626827968315326484) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 6420178585559972954128) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 138005219033136) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 118760409858116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1153040265150922822) (lf 1409359877)) (node (lf 59926672416811) (lf 7379517371482252951582) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 891797947766325260) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676941) (lf 1108016360619688046) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167489029) (lf 954857684640227372) (lf 5167489029) (lf 5167489029)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1130538756333289492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986798679) (lf 1107962482066325516) (lf 7986798679) (lf 7986798679))) (node (node (lf 434197) (lf 918844280247222307) (lf 434197) (lf 434197)) (node (lf 1548443) (lf 7896125296833490157620) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1062939682415673380) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 135249997512726) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459918) (lf 8264916043329066860560) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 138552156323916) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 891820488761327684) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 15838576720) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 774708755769425936) (lf 1153056760912593012) (lf 11074183301)) (node (lf 1062952877763625100) (lf 9298059819944828796958) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 140747891376140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 675614716265152520) (lf 16040960233) (lf 16040960233))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 7896017207143898185774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1044920335768289302) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 108861181181966) (lf 7852597305) (lf 7852597305))) (node (node (lf 3691241495) (lf 954875276826345539) (lf 3691241495) (lf 3691241495)) (node (lf 532541) (lf 7896071254737473241142) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 91269867634726) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 134151425392676) (lf 3522845) (lf 3522845))) (node (node (lf 12148121765) (lf 7084369458605781860368) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 698134917183275016) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 140754334285892) (lf 7449944167) (lf 7449944167)) (node (lf 3162451) (lf 17181802604) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 774708756708950046) (lf 10134560903) (lf 10134560903)) (node (lf 1071952929991475342) (lf 7084333445201925619756) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388905489) (lf 972862741193359374) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206245908618) (lf 878307492667850806) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 109962840309806) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 13154607172) (lf 6510288983) (lf 6510288983)) (node (lf 139104664527069) (lf 91269397528596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870386419851398) (lf 15033172003) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 9298122883533751631926) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 138001863180336) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244331) (lf 15838576688) (lf 3244331) (lf 3244331))) (node (node (lf 15503581351) (lf 9298077826646756917264) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 118757658394704) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 1153056755678101542) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 972885277557784644) (lf 1138823)) (node (lf 127555698196616) (lf 8264925058224903012382) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874249) (lf 1130484879725854732) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 1062977065811017832) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033287691) (lf 810742495423397932) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 12544308436063486623812) (lf 882790749048438804) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1135041812513980628) (lf 108861046964236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1130494776941264932) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 140747421122580) (lf 3260675) (lf 3260675))) (node (node (lf 19059408916) (lf 7379409277394614468624) (lf 19059408916) (lf 19059408916)) (node (lf 1441187619047702576) (lf 7896125307828606435400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1130512370469748792) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 134153572876356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 1108004263508508752) (lf 2483134469)) (node (lf 59926672416805) (lf 7896026205547059920926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 972862741059141644) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906480301) (lf 140753864188020) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787531) (lf 810743601377476654) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447589) (lf 117659287601196) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 747682760361295894) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 1107962482066587660) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 13423108168) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1098968479434702884) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 7969885235038023893014) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9298122895628379537484) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 972885282054144068) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 2097232) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 810737552788455440) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 9298077834343338311710) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 10403037198) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753462198504) (lf 101164197019656) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 81604190059559036492267526) (lf 878307492533633076) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 7379517380278345973806) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1098963531296833558) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338862694456) (lf 129751902421006) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47832447049751) (lf 1008918479804039244) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 8265042165009354391606) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 107763280150566) (lf 3490079) (lf 3490079))) (node (node (lf 15369412773) (lf 7822239221555506102288) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 1130484879457419272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1130522267014070342) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 17181868148) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 7895990184446622285868) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791060496) (lf 1130533258372415502) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 918841538581725238) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 9298077843139431333934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1269840) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 9932767252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825393673) (lf 16912449603) (lf 3825393673) (lf 3825393673)) (node (lf 4228309023) (lf 112163071557696) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652184) (lf 16844980272) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359023) (lf 2097200) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 138548129792016) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 137997836746760) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 129752774836304) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 129749620490288) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 8560262135479863541828) (lf 1204363)) (node (lf 11745468587) (lf 7379508364282998194206) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 738675560435449868) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 1099005862830047336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624270987) (lf 878307491996762156) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 85222083919892) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 129751768203276) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 963875879145439267) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 7527172400960118521908) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 1288063580368977934) (lf 6420241635954756255760) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 141300197728441) (lf 138551887888456) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 1130531062167699512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 118760544075846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 9076843038133824847960) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 1062934733606715404) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 78074452492296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 864786796906020910) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 9298122878036193493036) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 882790749182656534) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 81373390077966) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 116560313360530) (lf 963880284506996808) (lf 116560313360530) (lf 116560313360530)) (node (lf 2056371) (lf 8265096207105371308084) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 140748495478820) (lf 16980386013) (lf 16980386013)) (node (lf 3408153) (lf 11006246948) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413)) (node (lf 3375433) (lf 134154915053656) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 747682759824424974) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181802728) (lf 118756383326216) (lf 17181802728) (lf 17181802728))) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633258023) (lf 9297978763947629002798) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 11007123492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 6125057700878335901710) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 14227767331) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 8265060179407863906358) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 1071947981182058534) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 135251071254566) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 1130493675550572552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1130533262130511942) (lf 7986798631) (lf 7986798631)) (node (lf 3408215) (lf 8560181053094384680996) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 900806791725080606) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 7084360466799689891884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102158438002440724053245970) (lf 1107970730014720014) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566565) (lf 78074720927756) (lf 8389566565) (lf 8389566565))) (node (node (lf 44531361898505) (lf 954863182198366262) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 15570526312) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 130851816718356) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972860937) (lf 1135023665269669972) (lf 5972860937) (lf 5972860937)) (node (lf 516127) (lf 9298077853035035983936) (lf 516127) (lf 516127)) (node (lf 876647) (lf 138004279394352) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 118759604551736) (lf 3244337) (lf 3244337))) (node (node (lf 15637733541) (lf 6715389548831227346974) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 1130531058946473992) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 134150821412944) (lf 15638257865) (lf 15638257865)) (node (lf 3228003) (lf 140753863868464) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 548871) (lf 3228009) (lf 9076770962947600744504) (lf 548871)) (node (lf 15637880997) (lf 7895981169550786134046) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 1098963530357309448) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1044953871208480856) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 1008895937332641822) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 112434676543674628493180980) (lf 7305577262904345001996) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44533509398537) (lf 1135014320695902262) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 7527091336166825705524) (lf 4362543159) (lf 4362543159)) (node (lf 119311441764553) (lf 16846274670) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248821441) (lf 81369229557780) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056277933637640) (lf 1135030262339436640) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819292319) (lf 8265096213702441074752) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 134150821412912) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 17181376568) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 1062958370958999622) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8264952079822667284510) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1130504670935449612) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 5167489035) (lf 11544059948) (lf 5167489035) (lf 5167489035)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1071941933398343700) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 747674507178983436) (lf 974903) (lf 974903))) (node (node (lf 172051) (lf 1135012670153392192) (lf 172051) (lf 172051)) (node (lf 1564861) (lf 9298059832039456702516) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130522264732368932) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 118757322850326) (lf 3211529) (lf 3211529))) (node (node (lf 855771350710796430) (lf 7527046280379342618640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 116561923440716) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 1130538758749208632) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 17181491270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 1153055660595642472) (lf 10000375941)) (node (lf 1062944631225090188) (lf 109961766567966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162635) (lf 1130537656284774412) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943791) (lf 666607517010395144) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891648401546) (lf 11678277678) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759956) (lf 7527082325669036064814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 137998776270870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 9529851918) (lf 7986815033) (lf 7986815033))) (node (node (lf 2080563219) (lf 13690830915) (lf 2080563219) (lf 2080563219)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 118758262374436) (lf 3440925) (lf 3440925))) (node (node (lf 10773348923200854310916) (lf 98965710602256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 9298122900026426048596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1107993270875504708) (lf 15369543845) (lf 15369543845)) (node (lf 3211601) (lf 17181769832) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764917767) (lf 954870333050617872) (lf 4764917767) (lf 4764917767)) (node (lf 131404458745999) (lf 9298167906335885885470) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1130512367651176462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986896947) (lf 7305739390291907379208) (lf 7986896947) (lf 7986896947))) (node (node (lf 6420178585566483398790) (lf 1008905283517022260) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 2056240) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585663037500) (lf 1153056754067488782) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 963857191810515078) (lf 14362632278) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 138550679928886) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490649) (lf 140748629696550) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227943) (lf 655408) (lf 3227943) (lf 3227943))) (node (node (lf 10847144912192639614982) (lf 112159850332176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 963880284776317062) (lf 828747552714588168) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1107994370387132486) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 7969876236634862157862) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 8560181070686570725444) (lf 1204357)) (node (lf 127555698213028) (lf 6715398556030482104350) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259970569) (lf 140747891343368) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 1130537661385048152) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490069641) (lf 1135014319085289502) (lf 13490069641) (lf 13490069641)) (node (lf 12148170899) (lf 7896026213243641315372) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 137998641790996) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 9395634188) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731948684) (lf 918841539252813888) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 9297978767246163886132) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 2097307) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195139) (lf 7305793440084505690132) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 6641539514444890226704) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 9298167925027583557696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 882806692436803640) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 127556503011396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1153056757825585222) (lf 2483101701)) (node (lf 24741897609229) (lf 7527091324072197799966) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 1130512367516958732) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676909) (lf 1130538762373087342) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167751181) (lf 1008900885470511148) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025331) (lf 7896125292435443646508) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 10403102742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 828739302619283468) (lf 7986667575) (lf 7986667575))) (node (node (lf 696341) (lf 918844286085726280) (lf 696341) (lf 696341)) (node (lf 2056381) (lf 8265060178308352278580) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130533259848810532) (lf 2056403) (lf 2056403)) (node (lf 3490059) (lf 17181098006) (lf 3490059) (lf 3490059))) (node (node (lf 8191210140077751713934) (lf 9297933711458680799248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 7896161338824648720460) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130512371275055172) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 15972810832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 774698305241579536) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 698139315632504846) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 7969669054559328321544) (lf 17248936173) (lf 17248936173))) (node (node (lf 25840603766799) (lf 1135002774548742190) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130531059885998102) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852466233) (lf 9530114062) (lf 7852466233) (lf 7852466233))) (node (node (lf 5838725143) (lf 954875284275494988) (lf 5838725143) (lf 5838725143)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 137999850012710) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 135250937036836) (lf 3359007) (lf 3359007))) (node (node (lf 11611185285) (lf 7379517363785671557136) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 108862053679174) (lf 7986815079) (lf 7986815079)) (node (lf 3227987) (lf 135255903092846) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208302727) (lf 783715955963707422) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 7379481350381815316524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 1044920335231418382) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 882780299124572168) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908614) (lf 900819985864613942) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669463) (lf 112161863598126) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 16845930564) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 9932505108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1543675913) (lf 15033172035) (lf 1543675913) (lf 1543675913)) (node (lf 4362592287) (lf 9298167919530025418806) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 108862053597232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375405) (lf 15972810800) (lf 3375405) (lf 3375405))) (node (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 891797947497889800) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 138003205521488) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 1107986671322202160) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1044942872669454404) (lf 1204359)) (node (lf 1400875) (lf 9297942726354516951070) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 698140415009931276) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9814001136676590682123) (lf 878300894926897196) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 12544182333624451366932) (lf 1130511268542185492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1135041812513980596) (lf 9395896332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 954868685058244672) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 7896071253637961613364) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 90170355744804) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1153040261795479572) (lf 3293443) (lf 3293443))) (node (node (lf 19059408908) (lf 7526983229984559317008) (lf 19059408908) (lf 19059408908)) (node (lf 1441187619047669808) (lf 116561655005256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 101165472284728) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 135253084520516) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 140751984590928) (lf 4630618117)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 1130522263121756172) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 140754334679156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 819750793317302307) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 123156845821996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 85222217875478) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 140746884251660) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056383) (lf 123157382692916) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130537657895387172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 972859988790345750) (lf 3244303) (lf 3244303))) (node (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130522266879852612) (lf 16443580645) (lf 16443580645)) (node (lf 3227975) (lf 127557845188696) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 878300893047848976) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 116558836432926) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 16845488142) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973843176) (lf 107761266884616) (lf 15973843176) (lf 15973843176))) (node (node (lf 9961448974183116652550) (lf 900818892459933748) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130537656955863062) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 130851414065166) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488019) (lf 1135019267223158860) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 112162400469046) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 1130531060959739942) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 11140726822) (lf 3522847) (lf 3522847))) (node (node (lf 15369281669) (lf 9297978747454954586128) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 17181884534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 8264925065921484406828) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513262256791027728) (lf 1071941932995690510) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007157) (lf 972852292208951304) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 12214255651) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 116559910174766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 2056272) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 118757188632596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972877321) (lf 16913031292) (lf 5972877321) (lf 5972877321)) (node (lf 516151) (lf 7822338327135587500096) (lf 516151) (lf 516151)) (node (lf 843877) (lf 118757658394672) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 107764488110136) (lf 3506479) (lf 3506479))) (node (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 972862740790706184) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 138004547862608) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539297) (lf 1098997064119550000) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 8707836088069808390212) (lf 1335435)) (node (lf 11611234443) (lf 7527082316872943042590) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1130493675819008012) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845393964) (lf 1130537662458789992) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7453250302387237781643) (lf 900814494413422636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 7527172396562072010796) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 972862741596012564) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 134149814779916) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 10066722838) (lf 3514795) (lf 3514795))) (node (node (lf 1288081174635470870) (lf 6641602564839673528336) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 8265096218100487585864) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 1071957876786708536) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 127556637229126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 1153049062452035672) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 7822284265248361283614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 1130533258238197772) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1152999579059339272) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 878307492130979886) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 9298167914032467279916) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 1130511268676403222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 82472901722126) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087049461892) (lf 1135017068199903304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 8265105214304626065460) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 91269867372582) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 101166076067876) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 7895990169053459496976) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 123159664394326) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 135254426697816) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543626759) (lf 918841536031588368) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 7896161313535881281566) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 85221681004558) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1990771) (lf 129751499767816) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387271) (lf 954862087988478004) (lf 96216999387271) (lf 96216999387271)) (node (lf 65425170161703) (lf 7527136368864564609070) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 16845668388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 1153012773601722382) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 14228414548) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 9298077847537477845046) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1098969578946330662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 17181229094) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 747682759421771784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1071965573368102982) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 1153055656032239652) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879504) (lf 7527082324569524437036) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 1130538755930636302) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 6789041407241773760524) (lf 8389566549) (lf 8389566549))) (node (node (lf 44533509398543) (lf 963870386754863158) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 16846225512) (lf 6510288969) (lf 6510288969)) (node (lf 210014103650366) (lf 134150351650836) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5973155861) (lf 1135023662652096579) (lf 5973155861) (lf 5973155861)) (node (lf 12953575607) (lf 116561118134336) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 129752774836272) (lf 843843) (lf 843843)) (node (lf 3277107) (lf 127555697705016) (lf 3277107) (lf 3277107))) (node (node (lf 12416508041) (lf 7084324430306089467934) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 1062934733338279944) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 138005084799056) (lf 15638241481) (lf 15638241481)) (node (lf 3260771) (lf 140753998102576) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p30801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa8dcc03109c146de2f283b508420fa28dac6690d65109e0278426a36706cc2ef81e6a36317843254427884e0f5a8d7c4a5019546b612981e4a357093c07851a98f72468c0f245db808e032a25cc3ad0bb612e41ef51a7896e1ada8d2d0bd0f69468e3f58768a343149c22f519f8bd21af4266c5930c95132626684c90a6d46768938802a33709540f251998b261a52270c3ab0b5e123c1e244df89be149427050d980fa43628cbc47f09b9465633485c30b39464e24883c4a323170c251912ea0ef0ecc83b518f85c2461a752c02f00563a92395c7eb0e550bee2f7807107d50be617c833105f5463601f810b22dd446e0d8911aa30f06cc8c3473790461cda8c5c4d107d54626007800b02c9461e2e9806503cd0f961da83e4a30b01dc1f442cd83a604dc164c2cd06520b228c1c6fd1efb418c0cf416d8a7215542b6416982da005c0b44f279faa3d441538f029cc3390473082a71ca13ba67748ef71efa05c47934ee9a3063bc40bc8ee8a30705fc0b98f20a303046c09c469d8a72142c2b646998d3a161c34c517f8a7a1c042b84773903e1dca8bec5c703b945ee04c80c0a2f319a42e1869683ef0e1c1c481f6a2ef0e14179480b8f36202a0e3c1b1006a08e40e351758cd242928b9c09901d545c604c80e6a2df026406246bb8db61c2235bc6b70b1a1aea8b6c1bb22d717c40fb4575870243422b9c5750a3615ca8b4c8490f330c943d38798a2cf0b94422878f90561e3a8b2c245049a087c06151638d6a1acc17884daa2c3155c2b6515f8132030a8aec18f0185456e2408674a2b302640745157837a087c01347b380ba1eca8aad05f0271454e16b81e6a2a30e041cf514f8bbe0f761d683dca29b0eb403483dea2970a341a25149837617b42ce514781de1c924fbc2050485272e4fb89cb0cfe27224fbc6810d0627da3adc0830eb6451641887268efb208c3be51438bee07948a0c0ef10051f2e3f587caa27f20bc3bc513da24e1f123d9c3ad07ba020c3d9882f0e4944ee00b801d01d144e635f8e02a26f10541fd8bf0a26b087413451339b4a0a846554495892a44c641c87d990561f62897c3b3085201141eb512d8d7e3ec2337c59d0dba19bc29b512b86163e1241ac36d07211c6e41a871b22531fbc2b0482990721b5438ec71d10510f0e1d583c29d0b00d401e8e84a24f20bc3d951258a4614d423051238362071a890c06d012119ae36e866aa23f0eac2d2840707854476399875c8cd719ac29b511b8542169c01c81c8a233087404d80e6a22f445c08280f71d9d445e73e80ff1d2d445634986f28197046c09d40c7818e00340655109a2121582889c53f07921182888c375221f05340cf50f586da43d2347c68f0d12167237cc6a50df144361ac86170dc9442e2b19109872a1e8e3f987f50f4506ae0c581aaa20f130c37ad0b70ea50ea62a186f482871b6c37986f50cd216f42ce413d827a003c0a143a787520c9c1d34711809e0f4a387c0090e221c3a1f6c07b07d944162b191038dfe440641f87ec8e7f20ac39f43ed876a135c2f783eca1ff16e41e850fd8b4e071a87dc4a70a1943e617886b8a1ef0a541a24fe58a7e11927f1cfe30d8a3f927f5c6d10d8e3faa87ac34f072943ce08d816aa1e30ecc0dc8051004d43be20e90e488b716fc22d83d8a1db08741214815905e205263bcc7918ee14da875c5c700a20f523d7c7eb0f5d43a6418875a8d7319a435c50e785360c72872c5e521c1047608e8344a1c7046c3b0c04d058204fa38cc7190ec1027e0c7809e87cf0ed41f350e1876a0fa286fc5eb0be609aa86cc3b521b143768568c5ea1a7073c01347218eae158c39087f68e9f434c3a750db8c7e09ba86cc5f307d1435e0dd81f6823f047c0b250d582360592869c8410fd9434610e826ea19f14fc25650cd876a0fb2865c3b50be60fb2864c1bb0be607da863c47f09651cce4118732a18b0d841d2481190462042861c6690d2943063188635157d42fe36d86f4a17b20c43d54007800e00042d5861d0786204441187aca1771d143f74771906e1dc285cd06d0fdd1f863fa87e0a16f1c743ef50b58f5e1fac3af50b386be4262858c78710561d1a857c7ab10622012856c18b031e03a2855c21d04d518e610e863903a20912854c71f1075429e0cb86e50142183484c50a58bd21ad2851c37d1459428641f8832a13f41b4849509d86be0e7a849c353212509ce17e833904e5426e0de81bf0689425e84b8392a13308741245097a0b21bfa84ac6db06ce18ec37b47238e461e2c17250938d021b8a848d07b0725423e3cf8745906e1d12846c31d1ec1422e0e68363048506b607281ac8f0b20dc3c25089876e0ee429b5087850e0aaa842c4e708f61262841c0bf03b2092a840c2ad20f941fe146907d843a0d8c1a2507ba0da1e7a83cc28705c941de2e183d68ff31d64077c82f0ec503b6076801501dd1e9639087a48e1b1c343fc8580a0eb154c37f477590821dd2839c11b004d41c60c581aca0df11fc257506d906e20d2835c1a120d31e74833c8410e9d41960d09063908e1d563fa8754907f210441f50618142092282fc31b20bb0d741cf505b86c6091282cc83f10821e7282bc36d069a09d482ac39501521ce63d181970e3f1c7c3a543998e8a20dc39c439787320c7c1cb5053869a0652828c43b08bd413e305833f0a6d) (ReplayFast.packedGroup 6 0x89c8c64fd9807a0f140e4848d241d11a62e98fd888c7118c28f8468a45b03bc92491b3003a48b23b5c5df00d209543b55233807648ca924c5df00d203bc8e281e4a43b18d432b47b78ba20fec1ee87b7224e1f24401921ca48f0994922c5ed21ad3f767ee8f48a4871744920c8030943449c1ee449d89421272865c067219543e62f890f8a47f0dfc1d047c5806e113c3e251418ac21e5c3f747c588e61f1c3e290bd224e45028ecc06323c2095c8ec523d844a167291dc4a907b148e63ab8f48a46f12ac09f5235889a447a919c4910781473e03291cea4630e041d1522f8bd64332417c061105d3f667ec913ca45b0b3c0b5522b826a048a7a4c0371e9148263349208a45316bc1e24a2d945a292c0a68b52945b05440a78a2ca44f079c8d183dea44b12941eb521d88e617dc221921c8e271c4c06b5223808a16e41ea52218a4e15c290fc383034d48762cf83d49fd70b547f551b595f2055456b4f418bc646d2418c8311e891cde7a183f11e811c4e39b8712a34b46941ef51fd895a14b423047578f921eb228cc7570a31045608a803301261c3a83bc4a920ed477e03883e6a3a310f404f51a99a42348c29b4273870a09ca8cac44f078545061e1857707b93f7685790fc9fb3450487e484190823f742038fd8a3271e741c95163a1fa169401d8805217a0f128a1c5d107b944f603091fca22b174c0f250fd8b4a17da827c5eb07d511de2e883dd227a11da7f5d14f1fc7468c8d94fdb8ec607827a4c44f223d21061fd83f11fb51dae3b5914e906f16fc1ea48319e920fec7a1482fa29e177c129876a90571c1c1d348238aae41c23b5c7bb0ed6079240fc5f307d504868448120903717c48b148018ba6450a3ffc5a10bed1ff62eb91a88feb3fac7f147f38dbe413a3f5c05723f91fa602d91ac8fcf01948e847e5876646523f1c06923bd1f4e0d890fc8fa31b6c88a46f98a9e1be20e2c1b10389072e0d881ca838706c40e141c9836207221dfc3ab077d0f061d583c0878f0eac1e341e1836607821efc3ad07bd07960d981e483c706cc0f141ad871206b21f0c3ad07c11e9e20591928eaf1e9c3ab474d8f4e1d3204bc7f5012d1e6e3fa87f28e831fd43a0428b8f360a2a396c79b0e591c5e3f587168f731fac3dc47c3903e1f0a3c3c82b0f0d1e5e41b87968e5f20dc39747bf90821efa3c5c8410f151e0640d87808e2b206c38a4439904610e210dc82304351f2641187c88e6320c43984793905e1e4a3bfc82f0efd1c2e417870a8b0320042c047cf8ffe16023e6c7fd0b0114663f485188f831f9c28c47bf8fc614623cbc7e50a3111f63e9847c8f2b1f3c23e47938f9a11f23c0c7d108f910e63e084388eff1efc21c43258f2e0c923b6c79506491cbe3c9832485171e0414547158efe0a2a10dc76d0435025e397809680131c5400447138e260022385c70b00111c5e38b8008a3c3018c8f0416d8a0a05b28d9c069236546161da918483ef06ec0fb517d837245f28adc6dd22b5071e2d681c6a29f01a48a74e8580723a121d4c6db07511c461d98710a4370e0484e445b8766116a87fc3b321fd048e0c681228ceb1b7433a4441876e11020eec1b903b90f4e1d983d287b30ecc1ec460b8dbe182a379c6db0de51bc636d86f08ddf1b6c37743eb876a0faa14cc1bf053106a60c581a8835f062c0d741a78316069a37bc6db0ded48661ad86e287ab0ecc1ea43d187660f4240bc5ef102d432603e90c8a1d70ecc87550958a86425276ec06300d23b72126c33906660bd2123c2470656093290bc41f21c1464e01d9192a42b04e400e80c0a42717ac87042fb88460ed426782faa38716fc8e15211870a41fa3a5c74b064a1fd43cb520f853604fa3b5c79b0ed548361738344a41717a426690a4a41317a43595143836609548a15207a28217da882c54b220948168ce85f68faf20dc3eb5193875616948c951ffa11e0e3a865c3ad23fd1ae62f882ed0d71122e03d90ca824319ac29b812109150f161d583c483cf06cc0f351cf8366174c8e7520386ca0d128d4c1b323c209748d4520181ea020a8b5c07903760bc48b551bd8b7a46f28ffc4bb07bd466e0d9919a8fbf14643ef882b0fcd47f62e991aca3f701dc86651f98b4a17342fb51f78202020a8fac5f10d6547ce02780ca90171cb440585f6a3e3202c39651ef8bca0fbc870518b80f6462a24ec49d0a6d205e1da807b09ae0faa3fdc6450b02205c41887faa3db17941f4c3b500e20fa2407c831101d1cd641787349033208c40c51eb846e16ac22991caa3d31d8c13f51e7849e09fa89fc1b3227d2076322876b0f362072213c5b9084d47961118268884f1294213479190821e4419251e386c60b2a8d6c1b3235947862eb83dca3bf0b548d951dd8082024225ac3b50bca10941f444b18962147425a44b980d212e21ebc3b307ad476e1ee91d981ae1cdc3db513f83ca0a043b1d13f0ec5475e1958268a3ab161c35951d386fe0bcc194839ea3a315ec2bb91cf85aa079a8e1c3b30096470a8e6c4d305de05a225cc4b9234617760d985dca397181430e51c9857604f28c5c5e5076a10848c551c78b1e164401351c5849e03aa8d1d1a30f71470e22e83d4a38320c43fd8580a2a706cc02d85dd8bba454a8dfc3ab00620f12213c3b3084d46f633486e90d2946ee3a28750a28b08941a247aba28a)) (q (ReplayFast.packedGroup 6 0x119c6ac8dba9bb70dbc1c94dbb831a063c45188a5004d35666ac8451089a30a26accc3108a636c2639c18d031e229c5ffc8a9004d0f76196833f049206340c783b3114e009a0ebc32d067e09249c28535031a148c0c78c3d07ba009c0dc858b1a5a08cc5ff8dbb03ae11941ea41d7987a0cb419f82490a6a148c0eb84651145075e2cb85910b3606340c780ab109a023c0eb4bff865a0cfc12481b91a5a30f411985350a460eec233938b11450f76196833f04924e146ac8c3d031e062c1d983b51b76376c01b85df00d20f7469682330b66448c639875887bb35641da8ddb00d2177c1d98dbb006e063c0c583dd1c2a08245ff810107ee020c3928c7381de46b40f291ab18e50f766ac83b51bb601a42ef83b31b760fd42d28df50f720f726fac5df101249b46fa53858a6a0634291818f0376009c1d983b508ce4e1461e8dbb1bb600dc9c68d2d03f607f45ff8e150202103c9c8c05d0ba24e3e2d2880aa71b0ecc6dd8233114a4e2e2278df4a70f017404153858a4614d41d98467270e4e129c4d2570fa54e1e29185350766119c11a88a5270e30a42268c30a70f0ecc9c35385876a0ecc9c28237114a4e1e22984511b614e160c68c29185a30742d581f903f607f46128bcd187200c420785d10bee201485e83c5091a05ec09d8c12a70708d460e538181e642b29bfc043009a2f34609817b03f230923e8c54106ca1f42316c0af032d075e30182110372009c0eb859c8c4b1894316859ca6fb16fc2de84aaa0a305640af802687c718c42a1847f0a0e0f241f184ab20a21a3a9bdc54b0f2d4de61608444a6ef088c137537587660edc22f53738d161a442ce53718a964c748808560a6df0e1c2ac816103554db62c685830d354dae1c3815d034d4da63188466a6cf19441355365a6b642ec2b05363a6b642ec2b143e38bf20f8c21753618a5a149c26e535f83424d763a78560a6b70d5c0548196a6b307a4136535783de0be29aac0a126a7033408752ff810a044228bc32b064e07ac97f44458b8a0772138c517088a125a136c271066609b2970d2e122194d46318845ea633154498c534f8d3e0bd2582c30f06122c12126c24d04d54d3682c86fca6971a043418ba0a693121c091534786c242fa9a2c36126871c141d2532fa65e20e283ac37d20e94bae09292eaa6830aec34b51698d4e0a1c8b486fca67f08a4154533d85d601e486a533b86ba4b1a99cc6810d4a20a64149218a66f1b5496486fca1b7033486d47778eaa1dda3e1c5390f854cd60f4826aa6671c0c1d353318aaa15c2997c7d909314cb60f99176a65718bc313859ca5f7153c97d53298cee4862993c6a5264b0dc437e5323907a4b32990c63f0bea1952261c7e109854c7e18c839ea63b152c95d531b8d4e1b5298cc37d25f54b8e1b392e2a62f14ec2b65315817202cc0135313851a0b1a988c52708c94c3e2df83d6a61b1a7c0a282f8a61707bc17953098d0a4bda983c55325754ade36a92b70dc54c161c89303a0f61b9297bc35525ed4b8e29e92e2a603120c09152ff81be09a23edc74d0fb520b63d2882ca5c71c0497152fd8e0215ca97dc6a50df94be64199092a5ef0aac3c388390dc54bd61ad860d0dc94bce3748244a5e3073416252ef86be4b1a976c47f09b54bae33b82c696a71a943538b52a5d30d6c37252e780ea009a972c67f0d022c82971c633217d4b8641d879b0ab94b7e31a92dd817a092296dc2bb0d314afe1c492bea5b30df483286fca5af02843068248a5ab04b40ca52d3a13e210a968c2cb06720912967c67f0dc54b3633f9218a597428437152c98e3a2112963c38107494b1635786fca5871a9c0a882e4a5770ddc35386fc8f87155495d44558f861152960c13303314afe0708822a57b14e42b752bb8a0a15ba95cc0e104dd4ade38e88388f871f0c3a447e18fc2211a1f4c5ef07d14ad641c871d0db14ace1aa9093025a20ec38f8194a563110429b473d8e8a1cf2957c1450d3e0bda956c3111d214aae0f48268a55301ec1f352a78b664992839c07320e54a962ef81e4a4071a6c34a828d24054a8e93281010eb54a8603a92468ec3129c3b0529f805e04043ad928aa53b15640d5529b8ba64a662d385f6a52f01dc9095229892648a2913c4b7059e489a94ac2a1038549fe2e3927e9fb316cc7ec52938ab241c2948c2270222031a947c66d05314a3602583d2a44b106c91244d589aa4332945c5a724c94a262e3805107b14a1e3cf8392a50b1744201802f2507169c40545938b26161434d52818b4e173492b9264a40300ac02b9200903f134420d881ea4ff01441eb480b9016020a902c5cd240941de0279076a33717648cd527d85fa0c7293cc2a324f149ee2d983c2a4f316c40e451958b66465293bc5d70056040c3d9460b8876182a93ac28d05ed49ce2ec805b01fa0974938c08324df451c0f2526d87f617da935c37f20bd481690283dca15f0f0c85785f6a49301ac0858099249149a6035926782160242932c0350466448a931c03b05420722930c06505aa079a92fc4d123bd1f063ec87c0a4bb0d8c84c525b817a118a92cc38120bd495e87488050bed49562f99216a4a701a42ef919a892312441e2525180c2094c2e9913ea49f010c123524d8b66448c85a83c4a497051c385499593c6053c4ca520f807a169c2fb8805217a43a41e191230886) (ReplayFast.packedGroup 6 0x174c66d84ab26fa12b469684e11c5a38c46cf86690dd24d02696c52b0a62379c6a486691035336e0038cdb1bd61386272864f086a38e440b84e099d300c436286cb0b4a1c9c39590bd10120f148fc848d19b634b42e885d31bd60ed43278e391ace38d266dce2d1c6246f47144cd580ba0f7a270c17719b5014e01885a507761e9c1e284e1091a33a49c081010106014c02d8d5f2392322a029d3810202020c02e8177031a063c0dd81f919aa326402991ea99ab062c66a5381982647246224cd5a67a04f415d8cd4a3d70ed40134d678b7a19a48de8e311ace471e30391489bd7379c6f591bd1bc5356617686b4987b06340c584d102cd29c62d285a71ad6014468b4895831a063c8e34007800e3392233c105089e269a003c0071a010a860978aac83af024c07b80b0800f0cb419f824903ae001c5ec82a1008a33b42918535008a119c11b84530112269c0828cf4854300a429a832d0a460cec5e68045008601042338c29187a30741508c391ab2082c61282c3062229fa150c7d30ebe1ebc91a8c30800f30640038101046e01fc0eb832d067e092429a852308ca0a842288d591be201447a281b125161d643ae877d04fe093c5f1810d18d2015c9c042a18a6a148c2328101046e01fc196833f0492044c4d34007846e001c0eb8029065a0cfc12485350a460cec15081c1036216b4932875914e2119444a83ad00ba4a8c1fb83fd1b6237f402782cb193a0a9c53f80a7024e1c2a44ac5350a4611942d692650eba1ccc3ac81b1020208dc03f8029065a0cfc12491eb07de22549c0810d252e19446f553818052269c42784511ab2029c027870b024e327244ac00500ae02c42288894a3d716b4932875f0e561d743998101046e4a8c9008005016211446ac8c691b9e107494b4a718b5a49943ae8733020208dc0148a710162001495183ef020208dc03f832d067e092429a852308ca269c08692970ca238141fe8dea9a37346c6e784131ba5346e1fe84011bd929c62d6802908a235640278a7107de1074951805d1b9d29c6228844321fe128c64e817d1bd9225663492971b9d0a86003823703ae0cb419f82490a6a0634291818f054243c40e9820708ce356453f832d066a19441d08a95061e36a2150c6511a79071e0c7818b04ca03c2003c33f066a0a84137824f03ae0cb4124818f0316001c5388029112a071c5e68045008630a461e8c1d0b5609fc8918cb3a1d21dea0e3c23704fe1dec40790e923d6071c6598051008a2f6a659cbeb0086347a44ac5350a4631046018237008a119c6df84530112269a003c33f066a0a84135824f03ae00a40038c3d112a16b4891875d0efa09fc19f8335270209ba003c33f066a0a84135826f03ae0cb41248535031a148c0c7818b21e2119c0038a7181e603a2003c04d031e0634878824f0052062c0038a711966346c11b827f0ef6203c8f58c9502de05ec9c6ccbd1b1e4d7e17591889a3730a41fb8d1a9967063c0c690f11966020a538cc411b7e08dc22981d303d207e453f8a8b060a367a003c18f031a43c4538800699671c9c39490bd0efa09fc11b8c290b5635641e1400780b201740c7818d21e2062c659800702ce05949af82eb193205ec6c9535f80b2001c0fc935f09a205ec0c08c9e800f181460b800719794d7e3028c251b1e001e11b8453000d32ce653817b03f2367a538c05d07de346c6598a711bbd346e1f78a71185932ce11b827f0ef6203c8f58dad14e317cc8c24895987a3074698810104fe1dec40791eb1a3e013c6438813831a062c0bd816f1a3632cc17581648543204c1508cdc8fe715349af42a18542204c6828c3d038e1d743be937f031e062c0788c54854329c4196833f0492075c4098d05187a148c29585350a621fcc0148c1d179a16b4891875901de0a84610865f80b6466a150c605183a16b401491230eba204430e90e9100a1d649c68c390bce08046ac8c25183a06c40088013065a0cec02785b918260b0c2ce82a10cbe225453486430e194e362e685f7081e100c20b8c29185a30d4027881f270f304c0b78c1694e33064291853503ae0114233832d067e09244098d050c0a30f453885ad038e1d744088d590c394dfe12b80f704fd29c6022818f0316347c2298a7104ae02240738c5898ef03c463b48139a0a148c29a818f031a43c423381d7065a0cfc124804d0086063c0c690f10052074c9bf823710262fac64a8101270e351412a85d900b609fc3b181e4a70f063c0c690f103f205ec6c74bd3882a36c2409c23708a616ac8f58a7114fe204c12a87af07860f1c0998c8b17a607f42078ca2a6ff18140218bcd270e4dfc610538784aa176402d881d03c94e0e40c86449a5b47c487e4c3d9a5a4e0c61e4d2d846608dc6964d7f9afe095c1298d5c9aff14d429585230a62317412a8c7697c7063c0c580f083af0cb419f82490a6a148c0eb8d7f18462f8c2328d17047236ec2288d7297c7308c6bf832d067e092429a818d0a46063c0dc90f1004e119c6b583b508a616ac01b8d6f114a02a442f938d12660f0c04787b117c61cb49c3538d87ea0fdc6bd820917c50f766a2825318c5075e0eb8535031a148c0c783dd046a08dc60e81b921e2009c2338d5912914e2e04793858c0610c270ac18f031603c4856824f01e649c26fad14701050f760eb832d067e092429a852307ba))) (q (q (ReplayFast.packedGroup 6 0x63c878864d1b7e0f0c2bd85af1c5206c40948ca697b742f41198227031a063c69090f11b5a0eac1e1857b0b5e378c0d88c99025302940944b1d99ca014c0a18b1d03b124b6672823300a6050c0ec892d163b017402d8d4903fa3482496cce5005633a404143c18c9a34c20ecc535031a148c0c78c3917f637c46eb802b19d20ff41d6805d17b607641198d29037243c423084311b7224b449980a5004e013465181290e4e020a094d0bd0e1e04a41e041d998722fec6f88dd719d22f6c1fe8535031a148c0c78bdf1a5206e4878846108622a7c4998027009a0764651812d16392f7e5ed805d07fa00ac0c7818b24ee020c9518e190e4e15dc39881d718de385407882651aa92f6e02e83fd005606340c7844f1b7243c469492a3179b15dc3d9414380a6050c67e44218812368a0a1c1430402001c87284210fd2194c6d481811c251fa63f4800695d7327c0c08c908fd3194c6074143828647bc0a180070c9a1fa45ef8bcd0286339419f818d065a0cd40c7826b1806095457590f1083a090c5ed823314dd2bae5f98bcd0a6a148c2308beb089e180c57547e999ca33a40a180070fd2308402d8deb1bce336c041872501de466c6fec64d1881379e6f587e91842016c6728ce9031a063c8788de7109e31040419147233537ae3f48c31028610242098c29186a109c8c593868fd3050c8f787e89bcf050c6e5c64d000d36d60278c9c9b1f32740bd8d968fd333946748143000e1fa4326802b076a06340c78d8f0372009c0268db500b6020c3938725217a03bc8cd8df91b7e329c2279233236e382a6dacd8f031e06341da81b9004e0134645816f02fa32d48c58d509b1f00ac6c78d4d1a8a344c6d1d2a7216a46526c7c02b00b6020c393872521d203bc8cd8d31254e36fa3f4d0ef0287014c672818d031e30e45fd8df11aaa050c6dc90f10421050e02d81010056113c20480830e4e1c9485e80ef078615dc3f481e5028631ba6b3c18d009a0adc09c4d2d84d62f8a66dc02b006230a265ec5d70f652fde2d992a297df44740584bd18ff2466a427c02f005630720d8c04d26f1014e0038cbd0c0e014c1f78ce5067e0634196833b0a62063c5e983b30b7e43c412181b1179a2f6c5f98233006a4a2c1fd8411020a1d745f78bf70e6617ac94b904f17a2043426781d7109a110c2ce83d10c7a1a2433a41b1865a0cfc0c7818d00a62f4c8788243197a0fbc672818b082e10542018ce91bda30c47528f451b9e06c4119928b252e413c3ac810d18d21344427898b0126015c9258cc4997b014c0c6818f197a43c45e9ccdb081e2f4a66dcbf3080e2faa65ec05319ca063c0c58cbd179a300c5ed8bf304664a2c082875d0efa4dfc13f8bd1049e044c0734cbd831a063c20b840f082a100c6748db11bda30c46fc8f451b9e0ecc119928b0eba1df413f82551a9a06ec40f8027198a013c603c16f19391ae670591f91b69050e1278be280a733945ec8053000e33a40a1802b0d72301c60b85f50a6a14ac291853123524a7c940805b00ae01646ef8d4918ca33049238c6d85d60852622cdad189a347a603c02b19d217d429a818d0a46063c87884610862301c6d68c178ba21eca603c02b180e4e446e74c07837206340c7844f1fba24cc2e8802703a6013458e812d19311ae65ec800719ca014c0a185f50a6a06342918531031e0ed435c8ded180e34940dc90f1004e36d42308435009a113c2568c9f025e2e4a603d29f2502016c02b8e0b1aa2071c63646b9800e33940298bd9028633a46038cdd000e33945ec80530286305c1da818d031e06e48788027009a1ae464a8c3d02de32f235cc3b50d72201485e8c451e9205bc61e8cc48d7347e487e85cb0b9e1ae47164c1799d2301c1da802b031a063c303864f0bd6305c393872b217a202469e81b90b8243c4622859d1b963d2487e92290b9e37f43348e00988b06340c781b921e2009c0268c9d1e92325260bc02b2402020c02d8059187a32d40e38c50980f08cc945929f0eba015c02c877d04fe093c61e8be318a1050e6748c3519b60ed46968c1d0b4e00bc60b87270e5642f4874880903924a6c61081bb028617dc61485cd0b9e106c6208c07099e413a0a1c29b183a00bc2d3832d0a460f148fc90fd091a1a0c62085cb0b9e3114303864f180e050c34c4c178106016460b4d2d99b60ed40c6818f0372009c0268c1302de305e61e8c1699b706340c78c2d19b6174402e90f1185200c49c74ce9820e04046184cdb983a30b4626c05d25093126041805d19e1302e04980f723b11ae626790cc89c3133c35c405399ca001c0c6818f00a613845e68beb21e22f6c9408c030c9e303a5f3c04f2301138667284e5000e06340c786d10d961b1427090f1180e2f9c6228da31a6a4a7c940805b00ae38a46af8c7b05da491a603cc491a724a7c940805b00ae38b46b181c718f92f9e0c7818d21e20ecc5f391bd189a34f494f928100b6359a5f3c4a9180e2f9c6d44c07895219a40c7818d21e216fc196833b0dd21a5c1618be7831a062c0bb817d19020bbc0b244e18a4614c46c78dc31b9613846e3405389ca001c1dd86d10d961b1402985230a622f9c6038c0f181613862de91bd0cd21ba49a084ac80a7001c67286d119d2014c85e880521fa339400386d119d2014c85e880523f21b1436583bb09ca17d429185310ba2) (ReplayFast.packedGroup 6 0x104044808d05861cc4233840707823254096899e88cf36e4694823308cd11ce2398db91a52375c2278037046616cc89183f10af742d41e144738a6a14ac2918531079a11cc7a48fdd0f62174438c928b235111ce6d68d1f0ba20f7694585a724ad0f361fd84071b590506029808b03761ca4672818d079a07fc0fd857b07ba307461c8c411852309401e85a7080e47e440290bd21d20f140e4911b091a0a6c609804102810f766728053011606ec39483cd03fe07ec2bd832d067e090c29a852308c216d423983c1080e0f72239cce500a6022c0dd8729079a0cb419f81fb048607fc2bd810508e602244d445b59a5236e4119844f155515ee6188db11bf237c46cb8f452502102c1fa8ded1b9e0bec3638e0088e706340c78bfe884304cc0e443dd820a08cc2278d29247211ca1e6c0530406022a1e0c3cd1851075e227857a8287194c1d2408b83ae0f040eb808b00a6050c67882a1883e4a5a0a1cce500a633d4150832d067e090c0458dcb0a6a148c2308143183233b467e84070b69076629a852b0a4614c461682332351075e045832d067e0a841218cf500a6339400381d9084235fc32687c7006a08cc3e4928b0eba1d7c39987af03ae3d241ee41d7820a16fc0228729109a023c1ea844303ae31940228895242d1f2663782531aa91f1e689825318b1108667281d9066a0cfc134808b065a0a841218053084216444488233015e348446292172249108667a8ce503b2041419a833f04d2022c029818d031e050c2104729831a063c1d98045004d076619a833f04d2022c67a805319ca30b46108c1101fe094c1da818d031e076444a802721c2023c42941d9811226ea045ccf500a6339419f818d066a063c0ec872904d2022c6108c1101fe094c463842193760224013408b866a0cfc39482690a6a076419682a1048633d40298ce5000e148c21087c908c21f1c22787e9109e08cc54f808b08cd213e0828d131dba31642ef809304a6476a3f4c18d031e251401347c9866a0cfc1348421020a06340c78045112a009c2cb87c90c9635fa3e4c853011e2302210c18d031e0fc43e38045004e10843268d7f118d1f1e68f8c631a8a08cc3e2c25314e51ca60ec832d067e0a841218cf500a6339400385350a4630641e08dcb0e5211842da83fb07e236e22dac1050b6a0234044873193ba02bc4d245b5820a06340c785b5004d1ca6082818d031e011401384210b6b16d466e8233011e21322dac89f04663372210c32d06760fbc1fd83f9261e34a470384a3094a08cc70e8ca305960a9c44943c1867e0cd469641d999ea339400383b303b230a461083f10bbe1dac620864d187243f44019127229d07661e0832d067e0a8412185350a460ecc230801319ea014c672818f031603a463981d9079b08cc68f41d9889e0fc40ec43c1867e001c1d98cf519ca0cd413483c1119235fc32683cd1aaa35142e883fb1fb90f362ef825318c60fc47ee8c6e87833084608825311910a8667a818f031a43c429a852308c206e40298043004e050c6728c19031e06340dc8043004e43c46768105089e0fc442f81d9811e24ca0a1c3b519e104a63278e0480a7339419f8335031e062c0948bf319d20f046fc805304d635340788255021a26ea029c12917e6050c6e7805d054233946748c3100a607640c6818f03760f347a282011b2e363c2108027076636c41fb8bf688430174210804f07ee36c2210c23301064a8c39385b321d236c494a8db4879b3394029814303fa0762094c42102520a860c6818f109e43c466d41298842050c0948c2d07fa3394674800700a607643d985d71bf904a6210812919ca014c0a181d9000e113c1e68dad07fa0a821e6c42119ca04a4029814303b2001c19f818d065a063c8788243088619340c7818d21e233a42da85350a56148c29887312352377c11983cd0e521dec3018d1b21d20f4493284a316391cc6329818f031a43c41fe8729046634f2394c603154115ee1f8803708e61f143e3800501631cc4058412982521086672814300a61fa40ec43c199ca001c02981430c9a0762094c00719ca014c0a181d90a6a063429585230a62063c674812907fa102468d8c2d1b5a109c8788c99235208cc1e083cd0c9a377a1e6c18f03164dfc13f91ab18c90f06015877b21d204b40e1412999ca33a40a18129185a01740c6818f078230748788cdb1852020c39390bd179a0f0a1e0c05d005e020c39487c908e504a6672805302860764003802b078210840948dad0543193493b8dbe825304a467283c1065a0cfc0e0824319d2050c49689a71b762a7c086804f079a2ab4150857b193124b61d9832d067e07041218ce519d206340c7892d004e044c4264b1d8b62378a496c32d067e07041218ce519d2050c02783cb079e2694551810d0af604bc64c457b8056063c0c5805d24ee4a8c04185770e4e43a40e180f11c2a04cc6458ca703d2491a1e0cce500a6050c0ec80070a6a14ac29185310af646a493b83c08af704a40158ce519d2001c029814303b224b40fe8d4900b6020c39387250e6203bc0eb919b0af524b602e812900563394674805302860764003808324ee1c9c39881d70af707f43268535067e14ac19a85230a62063c0c5826b18ed04a6496872719ca08cc015800700a6050c0ec8b1d17b649dc1e09277075a42f4113802b031a)) (q (ReplayFast.packedGroup 6 0x16c462475b8e56202439390bd076a34046a287e51916181c2f5922921fa357c2e785bd1ac619a42ce47319a3e344c2edc5a50b6b174c2fb453588e6000c1da80d51a0206340c7857f0a6a110c22e875b0b6a176c04187270e4a42f407787fd223e347c6a281b90fd6009c03b87308bb706340c7805500b6009c0dc8d128b6b035423985350eb6000c1da857f0bb616d23adcd01031e03cc08380c10eb642d43fe45db9a02117422187270e5642f4404911f2536351229ac003076a15fc23980d5031e03248ae822701e614d43e9875f0e5616d6041805b19c114d68ae80f31a02063c0648241076a15fc68b8d1300b6174c04187250e5603bc40487eb222a43f429a447380060ed406a807f1a02063c0148031005e00b42bf84730b7e11748e183d90192106c1208d25134a321a29ac731049e1f1a239cd1f192a170412081dd056e084a001c0d500fe340400184730a6a00a4018802f005a16d422e8cec8b6b063c06482411a3e321c2df91c307b2129421940d781ae1eca29acd01031e16d429a87b501e6030c0608a71044e09043d885db1e891ed629a85b51a02373c02e80830e4e42f43da8a7188862f8c06b47b580ba020c39390e91a02063c064822704821f4c7a245358b6a041c29a8727189114d60838d010a6a14ac2918531031e42f487487b519da447c22180c9044e09043e98c1723511ed6083807f1a0214d429585230a62063c2df845d23860f6406484330946089c12087d3235234d402e85d10b46020c8f8926c8b6b3404005804b008e012453885b5088602ec3da90bd17c636b406b8d1f179b041c6264a718092011c005822701721ed487487d319b91ed6538818d03161c9c3da808301f633c42e883df096e42b40b38c4f02de3142538c18f0316017402d80571a92319413280e68b6b0124023804b0316031c07985b50e4e020c02e805b00b232646a48cc102f64d7c6c945b5988a43a485e85a5078a305c64c84211a4111ce680818f1ade01742e884730b6a020c393872b217a43a4404875b0ffa032453885f68ffb110c22e8d73223e35aa3adcd01044e09043e98d168b6b063c2da447380ba34040c780f308e600a401880c308ba35aa239c0f31a02063c23980c30182110c22e8d73044e09046b5911f1a2e1ec42edc7190fa511ce0258d6b0ba2490c87e400381aa340400180f308e635bc6c1805d0bb61ca60c7875b0185176e538920488e703cc0838dcf1bf21744680847301ae45740638029009601241138d1f0b4e4e22239c5d100ba49048fc400381aa06340c5847303761ca40018c171bbe17343fe91f90b4a201440490bd0e560f14041848d00aa0164660816505d6364c0bd85db19311ff6680818d031e36b41d9804b004e1ff402a92828f6703241208f4481af11746d84003837634040c6818f000200a40018031005e00b43d987fd23b21cc403a80270766311464a824126f2035c6e147fd8a6a14ac2918531031e46a45e68dac8f67063c6df8bcd1a611cc60c78c63179a3162394c0d51a02063c39485b580522f6a239c0d51a02063c239805b0ba616d46b78d830ffa317c39887b317b700c40178d6b1a2e2f3622e873584820322398c05b001600a470a45b588e634142e9805b04aa466c40087670af24e0a239c0d500fe34046a48d5d00ba313468985c10482012410981dd0572357c06bc5a32409035606a85b5000e0cfc19a807504d601fc39840d581aa001c02a8129179a375c6b78c65185a024c23992010e4a1cd406b82570b6a377a5e6c00700aa04a45ed84030ba22f3401587b2979b17442018c11179a12843924be38b4a0f0a5edcd011af631bc61c8bdb181638643278e2297b70ff46f847298e5235bc6bd8d830b9a1eca06ac00700fe01f406a821093bb17648cd81e504ba317a3f2cd551aba47e46a240d580fe001c03e8213066a01dc19f826900f6002c094810d0fca03541f7807f1a02277420a8bd3082e33149878ded094a301a4eecccd1ace277206ac07700f601f402a8bdb187233346378d550f9203525edc07d00ee2f6c5efcd7f13752f6e00c8d010c0e170400d85eb0b3a01dc03d807d00aa2f6c62e8c511822174c01580830e4a1cac0778809231e17dc63e85a30cd231ea5edc07d179a1c94077913d19c12f369008c188fcb001c03b807d00f600646808d3f18be35ec6118cb71ae6174c015841524e648046c187270e4a1cac30385eb217a03bc4048f49231e35ac6c587e51b0e2c762d185f68b6b16d46804aad9a9a094c63449dd82de328a4d2c4a90d9634d2463c18f118e001a4a2c25d236a284a496c00b007e001a463d15d0eb718d406040d58056480404980d50e491c2e19f832d031e030c0638049048915fe0c6818f037601f401341538eb6448a06ac1b30e6a03bc0f281e101aa15fc0a9870a918b10542e99282909f225487047e98aa606823e3c07717c51d5e3ab83c28e6741a41c947318316044c07647299af6100c6b744f189e2053c664447787f611da2dac64f1a1d15ee2a9930720c64442239c4151b9d119e9458cb304fd0f061fe9276828309548f4919a8253001c6728c1901ee040462a806b17b1014e01e85b30af64a9a003c053028204a4003408b8ba243f2029c5350a46014c04581bb0e521184672833f031a0cb419d818f1832041410181ff03f6090c23983b5004e) (q (ReplayFast.packedGroup 6 0x73440982c298df0c4c1c94c6986c607349684c658a5a117a631c3390495076e1b181db18bf08741224c5d8c8e19242ce473187ea1cc223bc0ff08ed31662e987fe98a30fec9024c4f8ba249b2624c4071fb911a620384688e5301f439443358b620cd2622c0df25fd31062a19368987b154c96c4c3986a64b5261bc36325e130d601e924c892300ec2484c3180c246b23cac3b10f291e4e1d887928f030ec43c0447d876211f2145c1b705151c560db8714843706d410d4439875e10e23bfc3af0efd18b61ab862c97ff154c5ff4bdf86ee2f7a616c35b032d30a601e927a984b01a49524c23881a46e2610c03b245113562f584d4983b134c87c4c17809e489240fc07b103d304e1c18822835b062c0d647ad8b821eb2295c5c30a5510ae2159222982301448be4c0f86fa419c41f855317fe067c34f814509b9302e1c9908f0c59301e1a985010ac242ec96a4c03a1d6470c1214bff86fa1bf25fdc35b0e8a41b40ca92eb24312fde0978bf386b606525f5c1e922ed2f7e2a792c497b7153c1b886a5269a278a5e9c55320ce20fc0cf82d90df92e8e2a5856095db2bac2ce86dd052241f2575c1ed0c9242aa556c7ed0ac129c62a4856093c70c4c1cb49dd986e30d429b49bfa20e067a16ec83f0df60b743c849b786660c9c12249a58aa2053c0cf499586ee428a496c7032189231e2ab87070ae123162b08895a2021bf2427c3852555204e19c83290ffb073412247eb84d609bc04c92e68fcb0d3c96747c980ea45b23e3c63b07511ed605581968f67183432c47ad809209040ee475b8b7a471a398c5d10062169427d84f3234a0f12394c5f3219a156438cc1f703551ae602d91148aff42f48748fd88a57013c91d44f1885647b225dc03d0b660f12239c06d21e50f86281850109e62e8a1e6c4cf0d6d0cd615381c8838f0a6c34c4115a40e0792001c00317b2340408a81c7066a02141f7892d000e22548e190e1067733b467c83f319e10cd60e3892d010a023c19d41c79a0224b44638087022a0cfc29583350a620f34003812900e201bc035806d04d2136c0e383e109e235ec6b78cb71aee11cc25d89e289e304541e6800702520cd4037833f00d609a41f081c700e214ac298806d09b6062c3e48473132a32d41298c5088e71c641fd84111ba50f86038852b0a6201b426d818b136e26fc278898c838f0f340038d010c9a11cc19a806f067e01ac13480711ade34fc0e383e088e7001c035833500de0cfc134812917bd035e2d980d6879b34044968728822b15fc08a8071084624b442741d9829a32ba08ac00317b211cc35c8d01125a045400391c303b20cee0c6818f126a24dc01341d9879a373c1fa8db0822b24b423986b91a020cb419d806f00d61d6c08a8d491b9e319489e825301fe1d9c3d6877d079a09fc2df9191225e470c11381d9094a077410282c6822b01ac62a86b908e61d6c037806d00aa24b4680818f022a1eb4042812901fe470c06080c30e6236c411384431e8a169406b4115875a34041fa83fb1b62353466285bf225e470c0d9913d094a30c43b2811519391eb604289de8eb70cd4037833f00d609a40c58d6f1ae6317c1fd8aed148e021406789de88e711cc67e4731831e090406040d7807a035a35cc00317b21ae404380068d731ae46804719955a35ca35cc03f011e1ca22bfc00317b114d601e85b322450f866b780691b06062c035806d18be277465b825d0ed2284c3dc814f07c1138631a80c28007000c239cd010ca6343a0e3c5d70bbe357206bc3c3216a448a06ac5b324c5000e03f8d0101aa000c1f791c317a633f2001ccfd01aa34040c78473000600a4018802f01ad000e239800301aa071c2708535076a15fc0258db089c3015403e84e0838f11cc00181c70d720154270c0771ae613846a646b9838e11cc29acd4d00b635cc2e98e1509c331a407d8df50fd5108607d8082838f11cc00183b501aa01f42bf804709c203cc67280fb038e42b462741c7838e0ed42bf804900fa16946fc85350b9a20148b190e90841071e03e81c71ae603ec63444e180060ed42bf80d5008e01242d287c700fa11cc03f8d0109c21c9c85e90e914e214d40e38f4525221f4a270c3b50afe011c02485a50f8e01f404184e1038e14d68fc8df889c3015c63444738006035423985350016012c02380490e621d6c67287b3038e1ed42d287c723f243f46988ca70b9e05ec7168d9f05da45b412784e10f5a1ec43be8719050207241c690e689c347e491487a71c52138435c47c78016062c4028809217a43a439583c5010601642108c8126be30f457544218842204a3dac18b1a3e32542d38dbf0b9a17dc40290e9223605bc9c647b38016012c3ad8049008e0ed468087b51a3e325463185a700ae020c393872b21d220240e485f7054e173c2e68dc31b8e1ecc6df47b580161d6c0248047076a01fc68087c7223e110c08880c7044e1f94393872b21d220243e991f921fa321c2e792290f691f96041805718a91f1e0c587b1217a1cb4402808321fa015c02c85cf18a231f417891888f6b34c469c8d350f67181c33485bd22911d6e0c580f3020e03f48ac8c5e8e6314d4005873101e6041c07e90dc8e63035429a8047001611cc00187310106016c02c8c8b196a30f40be8d508e63035429a8049008e012c008847300061cac40487310eb6) (ReplayFast.packedGroup 6 0x7341998245186e19dc3fe8c350dce2f0a16ecc351a021c2416e4d018ffa30d40f78d01070e1c247a44d0186c61ff40f78c35039a083c1998245041a2b9c0798a431a02033c7638ec504aa193476b4c35863607bc1bf90a321920e0c199833106c6089c07981cd186e091416186350b7a14ac1d38653042a01bc68090d70b1a330434a8ed31d9a3b0c7678ecb091a0fec61a50a383de0ccc1b181cd048a083c7bec653074d34060358d00937f11ec4df41ef83de1ff45c14e2986fa154c7be907496d71a945b541ef863607ba6ddc37d1c5134b61ad8dba83df486c0f74813851a0bca0f7c7fd03de0c6c40990a31485204e3fe81ef10260c6c18b8b4f0d4e1c247eb8d2d22d9428e18b857b169d3e0e39f81869a5b1ff40f78317169e3d4c2ac86a70d6e3f5a16ec7fd05b9204e8518f830ffa07bc16ec317169e2b9c5e1835b06e607341b18f5f1eea204c128825505ba1d0c4198d2ca1473e0c3844dbf86b636fa7eec0a11b853e0e18d81ee89c313841214f53835601cc8384ec9906620fc5ef4ebf84aa3f3a70ad173034d381e34a82c490270d6c19c88131c2a422a6bdc5fb0b3930f63538c3c98ab1d1461641ef8ffa0d8c079839f124a248c57385e3039a32dc14681ef03e230dc1618d7b042a16dc7038a431a02033c71e8c551d8e315c0808dad068a39f42ce80470cd2455c08d82f69c0f0a3461b81cd042a16dc1b182c30ffa0e7c491892503164dbc6d68b8b21f6167427986690d4a3efa6bdc7fd06c632dc2f181ef073e2b9c07982031af6290c68080cf1da63b243638c3c9af707341b1828d058630dc3fe839f26de2e2c87d84f30e123f0265bc1cd0bc60d8c1cf8ae7196e08542f390d700ea01e40d38a43019e38f47638ce9820e3b3a65bc363073e2d3c0e685e315ce248c49280f300de32dc5218d01019e053475f8e0702c932de67481a722e632dc8454ce99af607341b18e071fba156467490709af707341b18041007e35ea674d05122ae33a22f1c363073e248c49281cd041a083c7a98b4f051a0bd41798c370586178c703806d0cd216dc02080270b3a063c6d64f5386c60e7c57381cd041e0834079830b1ec23d4c12982551d923e0c326860300d637b4840c03f012141f641f86faa0c70d14299809ea09f178c35a439986b606543a69322821330b41cc81089b6b0dec97d46e786b6183431a86e71b6a2dea7eec06d02d53d265a7830b1f0d36c61ad8db09dbb00fc1214e29843a09a485580cd0c7e38a43f44ea587060e7a71cc38320bd38d6037916c9c6301bc9224e2d824a0b2a714d06320e9388e0ae930a9c3b0c4c7b047fd871a1ff2709c38920f9076e31781da9aff05341724d7ba1160ce41614d3d8102140c0c44bb78aa644424c4c4510dc91ff66eb87fd13122bb61c2821d06c6073418b81e9048a42ac326820e93130a3413c83631602073418b834f058a0b0c33b81251a791ff61b18d7b043a1ff44c3898916de2edc1a6836b039a1ed412287430c1a18bc313906700062bb41c48e128ffb35ec10e83630ffa0d3c30686350dca20ec41e871f0f4a35fc70cc36b060e0e4a70ac0a10c1a36fa6bdcdd704f233f45808adb060e0d3c0e6836307261e7c3a2906d1af634b431a88129c27299c2a9910e9a5b065490c81251a59382e0af81a89c0f0a3c08d82c29c0b0d3c3714e018e123e1a6fec6bb1a2137e65048ccd14ed37d610e83650c661bdc310c2b90489187e8ff81908af318842bc861e9be318cc409425984b21bea6f6c1cd048d37ae31a8246833b033c0ce4de79ad61ed26f1c1d305852ede1b18bb70c6a1ff21d4c6310751377e1a687b49baf1c247ba4c7d98fa21226d4cda91521374e5ff92af033d373e9ac826b044603a26e5c1c10591371e83a90db0fd1370e38f8c2c9b7f1b948548c2c9b7741b43a28c2d0dca0284306925c9b73146c9884db590761c7c3da4db1a0da1d141b18bfb185a1b9419c92d69b5b1b7c1108344833b419c3ba819d0f2136a69838a08999b154c6664d1b869e346c1ca4da38f3e0e526cfd35b14110c8e9ad8a7685c74d6c5484259864609641714d9786f206826c9c18d051e41f26c7c35b1a7b361c0ca40e581ca34f26c5c67f09f64ada6c3d0a92431360e3b987489aff1ed45ae4d7b8f6a2bca6bbd071013232d26b9cbfb0ea135be34a82c89ad7423c1ca4d678a7e32726b1d0690729357e1b783130e6626926aec3c908c535561898e909aa305440c24d4d808e04ea6a4c0a11859351619c832b067e349269fc33906560b1269ec0e3004d34e65b5814f146d34d61b1907d21360a442ce4c6589a610ba16dc53f07923194255419d84be0b6c0ce4d318f3e1d149ad4d2d8cee0b2a694c04b0869349684d923d068934861b7836b146d347e13c827b14ed33f61b68cfc9a371e7c83687e49a2f423c1cb4d13a22e3a3c7b380f91d8d340688c9171211533f61b58ada99f3040c7474ce98132422a670c2910689336e1d983b5085d333606781a099931ed45d84c6398c60b2a662c8110eb932661b18c9899832bec0678a5a996f087c0754cb5835641c403980ea995f012c1ec4ca7803a05aa651d0e90389327e10e8363000642041214c9d8792117a64cc245192b0ab41a24c9184f243d2645c3131f0d321e110860a99030dac8484c7d8f4a0e4a63dc36f034131de3a287b498e7))))) (q (q (q (ReplayFast.packedGroup 6 0x8e438e8c369b97436c86281df03de3a4488c8da91ec134960ef8dcb1aa9077e86d80f303de439c063819d03be0e246aa83650db6062c84d8d4d0c621a2c3488b8318ba36a474482af21f23492744d0db218a3d825b5c6a716d5077e0f78e8903bd44765db91bb0c5944660548a9aa22f03f47295115948605345a741dfa1b643140ef910f9a4217f26c1cd830f39077e86d81de9d1302a47445107870224b20efca43169e0dd42a986a703de2a6c0ef86fca1f7180c10a50f98bf6195a6d4c27b156d30de54886a71b51222661b8888a1eb010410650ef84de09ac03a9158a0131adc80450e78042004c06050dd9bc603040c7834497a70ddc5e98742a0f7154c1be819e9baf0d9434985410ded1fa61be87e89aab35546eb87091eea09ec5c14dd7863641ec6aa8dd720f62e0a862c30b2189436e18d907aa19f30dc5214dd784f6375a5cfc50309f62e7a864c0f3018e37c474850c586262d3a834c39320d22eda83dc19d20cb0d748a8506386d60e3a531c151029a298a82ec63f019a09b282ac50708fe3e0e1e490ce9e93009c072822320c53b5e0ae932c9d5b06f40dd826a9b9f07a46e74ea783e64cb4039826c9d4b41d41be855320c93a26504857b1521388e0f6826c9c3b1b7c8a24e1588fe141c29f83c9095537e60ae8157004d338636e8ce09bc70ce411180c10edf011c6f1419d833a0c5c3b74dd3801603aa6e5c36503de0ea46f88ea28edf06746e9836503de1dbc6e58e8f1be2353431882b91eda3cf411c8ab69b9707bc0ce876f0142372c6e9836505fe03cc0638d4d1e9233f42fe4df1815202ac5584dd383de06743b78dd71b970c6c0ce476f86361dba5e2c4fb17891f863f084be9b5319dc34986d509f62aea6cfc34b072935ce3a984e98e7e0612261c54f0d5e2f7c274847b02a2130a68fc55306fa419c41f8dd2996f0e1c17a49bf870e388a3b7cd1f1b3e2b9a171c55109d226fa142c20f042a01bc86b419d996e06741428d7303de367c1b28d4d0ede0b8a6a6c5431a99367e13c8277153535ce65b81ef15ce347c70e4d4d8c621bda3b7c357015208643b78d731a99361e42387551349360e41f8bfe996f0a141b2819d0e061bc43068afb1aaa0d5c0548277043229de9ad8d83047d0a161428a7720ae355253bc1ef14ed31a61b88394850b0a145c1457980e60592142cafb06ba06740f78d87157e31a41ab827704323534142876f0af22afc10c83730f211dbe1ab87430ede064465b823a9a9b0d5c16282c7038204946a64d8795f60d740ce835b1aaa02a413b821926b61d0c3a48773047607041628d73850a0dec3c84d5583de2ada12cc373107e1e2c12c87909a9b35340c84cb7824a372a5b7c559035d0b8e07981ef018e2a6c55880ab1aa906761718693033a07bc65b8b6f20ae2e0a664c0a919830c4c2fe4cb783de2dbc54d8abb069a347c1b68395211e3b2a5b7cae714ef29dc1a68d1f06e24152171c1ef0cee06741718a9b157e29dc1a68d1f06da1dde1ca8775a0f64862310c38320e115e61468b6e864704bc1cc42e3987a2f0a169c55902c206ba168c38320b9097e2f786b4833b0d74752819d05c60c8c1ae81ef0e060ea41d0837f01e6031c1bd821904ee0d5c0548e9105a64d6c3a1877504be188451b82d10f210b4e1bd80cf146e367c35387430f220b441698ea71d5a45ac744432385c64d6c3a19067142a0df42bc42e383de0d743818a7714120de41d0837f199106761ae8ea50339077e9ad871f108d06761ae867706460dec660819d051a0dfc1718277043230f45338c37199a077c3bb4c3d9b0e4d6a171c1ef157e35cc6fc419d864619dc0f7837b05c633046648c3d196e0d6410c8277033a20cc9944c3d987a299a6a6cd83047533266fc8755108e36a2191c67703de0c8a084c0a902110c8e5808d87064532de6c38d9e8eef1ddc12f4c6981522afa171c2e3146e1ce63a1837b0c43419c666457999821fa216ec145030907be0f7863301e60b740f79095039a0d8c6348f831bd90b760f7863306c6073462f857905ba0c5c67e82ff1bda02842fec34d0bc71ce41c942dd83de0d8c0e68c5f05ba03cc348868b0d2607341b18df11bda0b0c12280bf1a9a06f41108025002e4dcc2fe85fb229248722bcc363039a317c16e844303de1a4c31086e1044e0a6c76b85e305763bec77585ad038a1d7440885788bc71884491892506c6073462f81ef048a0ccc1108cb70bc607c49b942dd85ba385418b8cfd05fe07bc349834d1992428e84783929c2b07bc07990a285bb07bc34980f30c4207341b18b871dae2dec27d82dd0e8e1cfc6f690a3048a459417f83170666002c0c28b4f028a053470a8a42a14707341b18df11bda0b0c7c1c04722c91cf639e81889e930aec3498eef1daf04bc5c34ed38bf2195a664c34d1d963322766c34d1d9704bc0ca4ec580d601bc13442b386720acc12245fd841e08342fe809099331b6c1b18c99048a148c15c86f68c43188449681ee9a0304bc84246219a0207bc199839b0c660d8c31086f09d870d8c34886370de1340699981ee986f154c1be828d05ea204c34f814523051ff638186330ca90b76055819283df1ff40f782dd07022e0a61ac35b0f691b9e7c1875285bb07bc3fe8c3505ba1b9c1748b4f03fe1c243538f751cca3f5c07d87c91db51b9e1b181ef0662) (ReplayFast.packedGroup 6 0x152c8da433580720cd2244c297091101ee03d84d4a6170cfc001860d065a0922916c07324591fae75687eaa2d30ddc8b451bb831a46ea881c54b220615821f5c4d107d54c261ac86e2a60f0d5c0cb52ff86d20d1297cc74525814bc619382f6a5d718b454345e3869a0dc42f15239819e48e2854d0a9221949de1b789a4a0c32fec616833920c1365e0678d9687d701ec1f54ec7802a002c0604e3d8be616720d0c54d0e861d1483387ef034203fc2b14caf88ba32ba674cec724ee33a471e405180a20f4a973c52d0a3e12ba44ac8950ac54b662a5932486630cc419382c4a5af152c1b8910aa5ab007400780c497b333d4672810717b14b462298e96a56f06e495b52a586e244128adc09b06890a3e241828e85230a448ad49cfa54a4dc44e74c0b86ae302a967c6331bad4b265fd87eea52b095494a52c581424b061a68196a56f06f412252af8b42186a634c34f18d14aae3068002a54b11ac94dd37113a146662de91990c794a562ec913ea5230c6c3844bc789ee13b45e34c63a1721b8a028c05118c50ace1b182b2a49b0d949b986f6918b152c4624cf9a49a33e28b5c3791929214e429898a8e3317c48b58718a4c706e493148538c5a265a426d29110a609d4426529184f609e444852858c5a27fa915c0bb004d0a3e147922aa507162c2cb863ca4f705a409152779d8e03ec07f8e5aa2b71a348ad52739ed23ea47ac8fb71da211a47c6526d8192043a931c1bb0419495e3a2862ca22f0d8c9684e3b8b7e0f42657c5bf195d040e14782ca81eb040c71d8e9701ea396a71dc0f901fa38ea081cecf1cfa040c71e4ec79d8e445c7b34c958a9a4d740cf42b5856a3252631c3630096013c631524da49a3a5c0808e5aa49b04140838e3a99f33d9c67c8e52a49701cc03a8812a48f01c408849e189ea13f44f052458b1a160c34a4e07837206fc7034777869e1dda703c59b0b16381a921c7e5069e4242920d06d221948f691e89f904f2262a91ec27504f6263291dc54d06de1d3e2b1874f034148e61bc87f2a467140436b4ca7802a329a6aac83f20ce08741c28d54a11f18b48478d9ea453150434786f2a3b70d6c3a2906d185a1b9405091da834b1a0c0d2522589e6053c6b989a4a4471a0497b51e988fe303a69cc2871b0d298e5318d389aff171434b45798af247a45a145798d0235fa14cc31906360a62073c0e70af1485e18883131631374e0068dd2a42b003400580e881cf007400b80e68ce319c414c519786a64b021aac35525f1460e96486d6999b0dec6664fe18ab2465a70ec3851c3935fe33f8b3c84bb09747f0435586aa460a337c5ef0cdd1e3e5db87530f1e35fa6c3c21906a21cba6bfc6a7050e0c0c6bf44cd8b1a133214fc37d1b0e4bea139c0cd04e508f63b8872f053e08f23e3c3670f8d48261b38344a1b70d4c86d5207a13e1e7c1878396924b028449241d183a2083a902c6011af506961a981a51b9d480600f801901cd47be00e801701d547ae18182e488b314fc29b8459096547a63418bc8a3b718341234d5189e635423b6c12d06a61db415450b1a16230e28eccc3906e60a1c3a541ef86a604b40f78c388ce719cc2438298a22b44540968f211de246248c0506986fa41a214ac29505e947260f483851b7546f60f483852155425e1b890968913122433a4f399db603fc7da4e7b9cf63c540b78f38a3771b7414b8344a373007406151b7a0ce20fc6aa51b58a9e2efa8d6c303055146ae1a490cea32b0dfc98f5183850e09628bec2791bcf0d346f346558c06195286ec34d21b945de18690a3187145ce8548c34a2e306e40dd820e834b04cc0d2516d839e02fc1234f4182a23d028b3c29305ed45761c1914986be0e9212cc6a704b1451e0778c24a19f0dc486742dd89ca0b728a2c79d107e4bea139c1450d3e18fc139512fa16206421d0c37f06320e82892c2771d1d447e2f2859c85a70e1c16946698cd24db435a5119870624b23b6c7870ed90a7614e823a849b0e140f4831922321d544238bff20ea1a7c31f824ca2330c641be85530fd2067c066814521f3213c19c8bea89d313a43a350dd86e2436e84f879f219f0c3c1c950c99de242b60239214a14f0c641d34f498e9606427a0c3770d5e459c5ef432584520c9276bc1f304d13a9e14983449d1318fc37c4e1da0ce20fc68f83391aa937c630684629bc71d3441e90929b9f0d4c09981949b9704cc9844dc786d60e4a6d4c35b0e8a41b48534d5586fa371a692c5830d2d249610b824891134b4c98346eb8e8a06520f7c7470f0e0aa20efc5b70d2d069685882aa833b007c00880c28243077c18b8d55033a077c1c2828d06ca1b6c0f780f31b5204846a686310d161a440f4812905ea426c0d2936f1e82482432b41a583d20e14146888918ba3a9c6e7412181e607bc0ce8d5503be34946d49107070a0a341b286db1be2432460c909b1c3a0d145f581e904460bd46e5936f1dae055c2208121058a074c7a483131249048636d86930dd6482409081a526b1372e18990ce9b530e1414683650db6031c6a686930d161a4486e8de30016480c856884e9a4b07bc6aa8365075237c40798c37818e3a8a0efd0db218a077c6aa836503de30dc6a68df11d1e2e0c1a6827b15620dc485187b4986f436c6e58d25218a077c6aa81ef0dd20ae45c18da9072e3a3c7b68f3d0f42)) (q (ReplayFast.packedGroup 6 0x19410985bb03aa1b7c36e8dcd0b3a084c294852f076a138c19e833705e6180c1f484d70d7a30346f483f71b911af624782d705c232ea26bcbe11a960fdc6a3448f8d4a24021f4c5290a5e0ed4271833d066e0bcc478893d0d5e369c6b282d519b10bee17d8bf91baa0fdc6db42fb85f62fb42008dae85f70fcc2068bf083ab1b74827406583f6081403283ef03aa123c26b83e905f5102e2058db7080e37ba17dc2fb067a0cdc17985290a5e136c35b42fb87de0bec3ff927f2322314c35e8d9498a70bec3ff84a523220fec6cc86cd195605c466b47ff867a0cdc17987ff07ea32fc6c886dd0db61b3435a8dc50b061a540b884a7192d1ffe19e833705e61b7436d8d95198605c464d86cd0d6a37942c187f5894e1a5235ec6cd1bc9102e20584111b65135e0ea820519d61b1c686448f80ca0fbc24784d70bbb134495444b9a72e12e226bc20500ca0fbc247881703aa12e4247806507de081440b939703a9123e102806503aa135c2478cf289af0fbc02185db24fe448425284d68bb7176c1fd84071b5d176e6e883f51b65135e1f7804306820cbc19e85c707aa464416392df03b912e69ca8d9a891f0ffc67d41d5841233fa032c20903aa01942478dd880cb07541048d6d01de08146ce81fb1aae35f40328ccf224e01a461291b3229a466c12782cf0bba12dc8cf8e1a891f08240fd820503aa35f41da8d6d01de36746ab8065199e1b7c29983430a5214840dc93a51c36176412a81e3091e0b5c3378e20891f170432b40658dbe019493082d52336172c0f087ff1c3507566b6912701de08140fd86df066e0cf480d85db100a42f40ea82f3191a174c89e87f509ae1b74294852f1976314c665806b097233642478cc309b601a435e919b0bd2334a247c6df0a660d0c294852103720ed42f7866f1b9a17042e28cbf19a2335c2478cc68973332c294852f0d3e0b5c25c84dd03c6330c12a922f19a51fd689e85d30fea32ec629918f19b20b5c8d981e319860954211929719a5463e17d8cc300d230948a6919b049e12dc8cf8cd28feb174c36f84d780ca49848c781e5233636846d3824f272107560fd82051ada406c2ed8805217a135c2e585d303aa4e7226bc1fb040a35b480d80ef0dba1fd464681e7059e177492f85ef09ae1af292fd12701de466c0f382cf03ca093c35b86df096e0f7c9cc45dd9ada03bc8cd9127040a17746d38da1274a365491bc6af229917766b680ef0bba3432646c1fb19c5075619e833703f6081492f82f5076a010c36f86dd0a4214bc0dc8dcd0b3a351c2e281d51ac2308464684730236134491b525f876a1b7c29983430a5214840dc85ef05f619bc6e68d530b8217146a38d4f1ab6123c6b047f58fea0fb492f5399a722378292fc1fb273d1fd60fd82050fea497c9cc80690d8e37a29cfccf300d2338a92fcd9500d2350a3fac1fb040a4e7c92f93a10fe94e9619b820524be0ed410486df0dba0cbc2948521037217ac2ce85c10cba0e7c9d1c56d0d754e8692f93a12736369a9d0d25f05ae1b44708539f83f635b4077939f03c6338a9cfc1fb040a35b480d86df049e4e7c6b282551c5e17ac325539f840a497c9cdc6c70d8a366a80dc0ef2036350292fc42324bd430e6b486c71b19406e6b491cf19721b1c6c686d11af20bec2698d7120361ada6b6c20504121b6c3d4939b1afa35a43668d890b8a1b1c6c686d11af246446b690c30b4a12341e284a70076323a9cdc20903f6081440185db19fd4e4e2c186b2a72317a43254dcd8dbe1b740dc83b30b8e1672247c5a9091e11341df47ff849e192a2edc6df0a660d0c2948521037237341da85db0b8e19bc9c945db8ffe350c2ed8d908fff0ed436f85330dba0d0c294852103721ffc337859d0bd64e443638dc8a72347e43638e2e8fff17042e287ff0ba61b346b047ff8ffe1b347134dcda7224e6c6e6939d8ba2174c6a54dcd8ffe43f46de864f1b994e6e36f86dd03720ecc2e3859d0bd24e4a9ccc6c71ac94e4e9c993978da21b146d35393a726366c6d391910d7e36929c9c6cd27264e563638e10a72746443638e32a7234e446ca8de123f21b343688daf1bca46446ea5391a72236843668e2b272637048c886d11c194e4e2d28c4f1bf54e462e891f90bee168c9c8876b1a8d4e463b58d431ac21b448c88d528eaf16942d18dc488f311342d5875708f11fe62ef8c310ff214d29a0c36126814e3e0348114996714d4659827ca71b08d4891538780c2094c08ac5d302294cb609784e91d95442e1b8932ca06f18d432c502d86de153488550298aae0e0c0d5501b859e46ca809d01b2052404c202902ca04701a412a919b0ec71d8c13e501ba036408c1f89036a0370f6c1fc901aa70701ac04851f7805647da9c0c02f01054dfe02d8082a29b177c8a6501ba0360fcc81441cb807a072a9bec84320da4ba26b5cd6b20a54d361b8854f269a31a29bcc53909554da6296851f095522562a58894a4f349e485ad0b5078d4d7e2808564a6bb05341ba8c94a6831c14379506f8a721414837532fa17248626f8c0a11be13d061438f40a65b0d3c5d188c50fde1fdc83687a51c0a1b0c1c943a986c21c0c1d443e58bca0f92314c5650f46433a305c6290c154ca62a484eb0ac14c8e8498685265d4c461a98194898b1a9426251b586f62312398c05d0e6111de031847689ab) (ReplayFast.packedGroup 6 0x95435c467b8f564dfa337c10100b649c22f8c6bf0d96380c12f8dee8b8f193c68845bb8bda192a26bcc470d7e312a267c44f129112860319142806f00dc26b44378dba17c46ac43e98d8236221efc3fd19ed0f6e89b8bf50806374204bc0ff1375022e71786bf1c550196032809703f207f40dc808b0b8a33fc68486cd19d501960328cf285f700c491a408b8dbe1b741da8e3c80cb022c03283db17da0bec04b81fd17fa17440fc8be90dba1b6c1ef86cd181235fc34a82c1091a458c5ea43df812e07f4032808b17fa07e45f485c518a50f6e04b81fd00ca022c5fe81f917d237342f8893c85f7025c0fe806501162ff41ed84368117025c0fe81f9011636741ed86dd0a5214bc1ef8e1f0d86388417d881b09a605d466743df812e07f40fc8d9d0dba1b6c6bf82c102f63292045c097011637342f883df0d9a1b443638e1107d238ca1efc097011637342f881f91202369a045c4030ba2017404b81f901160f7c6b48d911b4a12840e981cd21fa00c44028809217a1cac5f18083088603cc08080fb184e45bc63043df8116025c1ef8731099e383c0ba8cd70d8e38cc2dac4d305f5133e04b84a105821cc40bd81751942320c60e86c71959128636e86db1afd0f7e0458dc5030205ec0ba8db7192e32fc25390e286870b043d6408b812e07e404586cd1b21022e201808b1006100c2e8805d09410bee36e91f484bf1b741ef4097812e338a0eac6df0c95052636e825e812f052440180ef00ca075404b8be505f62c1460486bf0d9630345fc8343059e0bbc8c38bd686871b741e690a517e2494c602414980ca075404b82fb0ba61b7c29983430a5214840dc814917da0ecc2e38b051812168c35f85f7181a19bc21bd13717e90526032809705f6174c0a48c090d962fe436e86bf181a43f41fa8bf107bf17bc26786b282932c140ea409783aa2c1417d809701de200c0a4840318860bec0a48403012e03bc40185d303aa2c141ef8b1d1b110f7e0ea82fb012e1da439580ef100605242018b050f72453425b805b23ee316417d83df05f6075418b8c7f0d6e168c35f8c4f1c050f7e1ef8c4f0b46311c3d68e2687bf37dc3d68c328293025c077880305f6174c0ea86dd0db6052421b85bb0b8e0ecc36f8533068614a429081b907be168c6f28e0f0cde1b147194437960a174c21b840f21f910de6e286cb1b6d09462d2840f237d052604b80ef10061da439582fb0ba607540dc8b0504a20ecc2e383df00b616842d181491b123794713841523ee106c8e18c4687bf0f7c20a85f687bf1b7c29983430a5214846e88dff0cde44e2128c1d5160a025c077880305f61d5c2da8415081e36ca04bc05b05f6025c1f78415080635d489e919b030b37ec6e8929718d505262d18dfe812f075436e86db0b7634240ea82fb07be339c02d8c4310121cac8fb8805217a200c3ab86b904a2466c89e85d303ce0b3c1b981b305fe1afc3658b45075600c45f191bf184219ec3868437012e211c37d40978e82025c0c281490e1d310e3ab85b4968b1b746e490a51b812c1636e86db0b750f7e1ef8ce68fff01dc07543df80b60bec2e981d523361ffc6fd810707be0ae415b8e2b1952168c01688f18bee47c49bf43df80b6466c89e8c790b8e0ecc2e981e7059e1b7c29983430a5214840dc83df1c5e19bc6f08b0523ee310c3d68e2518b2200c893914d02a2334c03988f0960b1c9489391a722990f7e02d919b0dba1b6c35f83de91e3016c3d680991c4a43c462c811b101232a4395802d01051ffe17d913d1b9a174c02d81e703aa1b7436d85e90ffe23c48fb8b05168a316435f8c7f19361eb46bf8c4699371b7436d8d7f1c4d31fe2e386df0db60ae40e68e27188e117431e4b4585f607542e9805b03ce44f46e685e90ffe23c45828803224e48da588cd7719f12c1602d91f7059e31fc7018c4b020e020c0168cad056e1eb47e58c591006449c8a684b702a2336403990f291e3174c36e86db0e4a1cac8938809229a17dc35485a30b7638ca3ffcdcd0bd217ac36e86db1bd21afc6f285bb857235fa1efcd7f1c550eee2f58dd885f707541038cfe83ab0754032821283ab17ec0ea42d7960a2d141828b1083ab06e42dd8c8d05ae1ffc0ea80650dbe1b746e6859d05f636bc01883bb081237421ddcd710dba0eec35984d3030237521ddcd4b00b637a48a987690e56020c0838dd085f70cdc19e82fb07ee0eec17a83de8d7b1a9c47843df8c060c2c47843bb85f60fdc36e86b30d6a12dc26982cf077606046a943bb9fc6453217dc6dd1a8e177c1dd8dc90d661ad425b84d3059e0bec8d991a319a90eee6a385df22a61da43dc805d0d4a0f7c1fe8db285af1af43ff81d500ca06e45fe85bb0bf637345f683bb191a2fc45f086df0dba167416b8c0d19360bec26986b29937177c03486dd0d66489c35a42d797c20cdc19e869f05ae0bd464d860311e1326e5f883f117e9323636f86dd076a447a1f4c5c70dba1b6c1f44c538d9a302249ec6c71819240636d86bf2736369425192448fff1ffc6c88dcd0d7a17ec6ce47ff80ca084c0328be90ffe36541fb81b90b7617ec6b48d430dbe0d0436e83370b3a24041358da104aa180c46149018ca236aa3ffc6df0dba06e41da86bd1b3a16ec88f46bd80ca17d410944d788a60f0a1f4c4a30d29075603282130bf606e419e833705e6))) (q (q (ReplayFast.packedGroup 6 0x256c05492e31149060e31f8183254a18fc6cd8183085e218c440890f0a9644142b1831f18ed2206952885a90c716542c7864b11020e0c21781831b3616542c4910710c6193c8a4863c90c7008400980c3073236ba217c63f0306366c431842f0b2a163c0098021220a0df4447864b01c2043c0888da50191218e217870303063ed2217c1830a9637942b141839b36218c440863f0b1e1654325838901c237bc28092930a96156c2c483b5004a006c2cc83b3077236dc0d381110a3605140b5807f1c1e24548838d7124d6194434b8561085e1fc4286873f096604940c14e0f86e2440a6f7c94908d624da440c63f0a0222041be910290c7218c6cd846f12911fd63fa82c29bcb18fc3f6883f0dfe0dc448a4dd586ba33526e6c54b180d3726963864a998f331c61c40d7846a035a6e0c5a5007a42ba2b3c0e10acd36de07090709b3732942b4496b911e41d41cc884311661d14983496392d6258c44089150626053c6cd4daf876636bc4ad429985320d126d7cf8b25a23eb2247c6a7091d36ae03282449b4b25ec0ff921a9b430d5c11b819698ef31dc3f74d9d825e3c5a641c06506820cbc12249819302414a604cc09076a0ecc7c58c831f35366e1a6932c9b330d348164ccf8766333c7cc4d959d9604bc39e4d9187de144c2004d7d8f460e4a6b8c013004245249364d6da13e1fba2afc55f217630e26b2c53f0965356617783a6911f0e644474d478d0642126a1c139096534a61a68cfb832a1d1467ac79f18f132962a18ca48933373c3ed849899e31504676c7030c664d1a675c63318bd336638187d099af0c6c1d34cd386e2334a66ac315247d0b1e1ae82c699a70d248a290ce858f0a3418a82c699a30d3c70c4ccf876a3e9c5e883f51f8d332e3168cc7a1761592662c933015e2282661c3670c661bc265fc12f129d26061cc812f130132ee1bd9102995b11bc2b14ca9a2021572652c3b707664d42630cc610c063292630c4010ae61c04630481d8a7a1b6c1db83b903162072652c5730e02336c2008c60994302ac7514c61873225023c7c3750f1d314e1c1929292f70e0489a43c788860f1a200c40118c20fe44bd8bd118a531861d9897b076a3e22629c3b50766314c80784112015314e1ff83f9202d100620083b5076632946308203194232a47f3901318c219443298c53203e175e30285d6995714f42aa856a995332941f88fa8903b155c29b45d78bae2072652c3b51f3932867f983f11fe13186630901507ea40c2630c3fb07e24072629d03307e24082200c401076a0ecc6298e711cea0fc473b4c53876a0ecc62983fd08124032629c3b5076640541fb90248ad30e644bb4567871241c21f9c53b26e90cee1da83b318a6159c1f9833b19e20fc46544567876a33cc1fa83f117a233fa1f9c3f318a60edc1dc897b0ace15a429b497b876a25ec5e88b1c87e7314c1da8fa7081a0fcc6548fc098a7314c1da83b319de3e647c48ced07f232847c6439987661cdc7c583990e6e2f446308c8387ea3eaa630c737076a3e6a5e8c3b51f363ed462983f70ca2194c7d78e5b1ece3eb410482030b563d147ab803d00d22f449c6497b880a0fc47ce47378732302420683b5076619443298c61081230741f88fa11cb23d947d185ab04121cdc01e823512f64e32630cc09076a0ecc7c48f631f263e441fe85d70c0a395c1018f55103b01a412a881d233530261da83b318123e241fd8f8e98130fc42038f9e881b0ed41d98f9907e23e9a200c401076a0ecc206497b998a472a206c40d1cda0fe4737440d880a0fcc7394401881a10024aad0a90c59124e0da81b70e5d0e666048c83194a25ec63089550dc20e644bd85890b32124c34a8fb0994b25546528ca999ea33dc6508fb4994b30240128013126e0ed41d9813b085e31844aa8fa90ae60ed477a8f9b02fe3dec32982011f5a3d5c2d580690bbe13cc8d2849099370e240d54c9786ba0a3418a8bfa981330246418c97126d30266418c0912e1320e4aa935f1906318464d87ef0e8a41b4616845325d1326e4aa935e88ab02ac22a4c6192aa314a62cc3b507664e2a629c3b31f15255649b895518a631841d98c59193625ec6778f9919da32862b485672111326e6308c53192f142c4b84c598dc216242cc848d0d2a316263fc7470fb2125a62cc3b30cfe3e52629cc6109ca316462187ef18a6141c191896298b3318463f87ef064631625f6c35d0749255649b8c61183a0c8c5f6895518b2320e3f78c7fa0da4ba41d98745185a02843068463129131662728c530a0e258a5f6cc610a1631644a7495592f6255429f8bec98a7314c2b04c7986e20e4a630c3b3076a180c2174c598a762fb2629c54912d5312e280856098870d6c610c74520da26246164c1d889e11346df4c0987660ee429c8c09095a303633b81251b1d30261d983b926f12fb61db83b326ea11843068be9814236fa200c3b50766104c200900a97af00fc69442e985d2483207ec05701fa1054041415380ba00bc0a94053889e014a01bc5ab006d2c7658e8fb71f520fec7ce4bd58b5a4e325a2c5ed0cad2c7658e8fab07fe3e6a58ec41107f23e7a582c5a7189d26ee01e83c4927b14f49a04901817a043a478c35b21224ba23d5ce2f0d8e36823abc5290a424e8a3a0c05b020e0502398c501221519ee33d83c28e1f174c08388f08d87) (ReplayFast.packedGroup 6 0xfa45f08bdd1802217612a823511221d021f4c0650826041c1f48d5b1a5e216e12a85d900b649bc9c043e98e82019444f88c1046a095468a41b3841601946bc8d411aea34646c28be51b02176402d84130c0a16b442d88171b1a0fa435381b303ce23bc3b286a123810fa636e86db062e077c1f4485b9af205dc65c485186820cdc12f826b19ce0cf419b918b05fa338c42d88511a19216e8c58cb090a3341c12a82e111721d063008c8c8baf08d43a043df9a22004c67986df0dba082c32886530bf618042ce85d707be24d22ebcbe117ca30142eb8c009083019469982351c491a1601e90bd21d226ec34281c8903b1a9c54447f581ee119a2dbc0650dba0cbc36d833d0b6e1fd40ef476fa6964b9459341a186de0d340cb87450342368a314c47f0a0a12aa2e0c12f032516660098249048a0264869418f80260e1410e828d2422364c0c7930b0ede009c9258ed68ad30ce419582c288cf08cc233440d90823d121dbc013016a48aa1d9c0130b82471a1ccc30f0b290cee1a48628804b0d3470c401b851a347a009c01312e23184272801b004a142c2848569103a258a012c93700260cec4b84013804a004c2808ba30fde1d149ad8399003630e42cc889d259e23521ccc01b0a020e642cc892a804b006c20686bd10b5004e206850100260d345d187ef0e8a26040128ecb10cd00961a68197014206541db83b30f6a310465f40138a02156c01280130276006c206891b10b604bc6428ef70a1a006c1cc892b0db6152c9b88561180e4d9447687ed11aa22749b7921120ce21e466688be909703841c490d08e6f0e2495c471b8ab2159a206cc590036212c4b8840d12161af62808599862616565d187f70f4a163a206c595081a333a2cacc59109625c400d8709194a37bc5e88c088b1f0d3463c45898a4214a42b844cf8a0246d2106c37f041910be2808cc684bb3b8412e8ffa876b0e0485540218a9632b200dc01b004203a61af9194803703a400d83b512e11006654931c876b14049b88399120d03a601080e90c661c0c32c420d862a49d20a1c37d1349008601083a90ad103161ab8eca8043006c4b8842f1bde0ecc26780c520320ed48138143085e163c2cc802104160c6473c86b507ee1af47e540218766133c062901908023d1401e85b3076a409c0a18013004208341018e791fea0fdc02e92a301923aca106c4cf018a0ecc80c84011e8a16cc0749039076a409c7f48069041a3fd412a919b0eca43a49328eb3231a09b4464420d841a100607484cf018a40e41da9027076640640a1842f0b12004c0ee820703fa08247fa835d1fd239e412a83f722a2230a062c5950b1218f4999801b0b2a162431e81430ca610bc38d8401099e000c062802500260edc105831b1b22144409c8541099239ea38dc013004203246628eb6899f1834217801b12e203a432c8703099e1004272871b1166152c2ae87ed0fde20fc83692bb2126226c93588968e37006c4b8860d01d21964381842f099e1004272871b12b6152c2ae87ed0fde20fc83692bb212623d493588da8e371624217860d01d2196430b8703003625c4267840109ca152c2ae87ed107e4c744838013004249ac0ee80c91e8a02bc11a8ea8885f180c0a1c0e90b2a162432d86570e0618f2062c01b12e216542c486db018a050c31e842f0a023822217c42f0287006c4b880c508020cbc19b85210db60edc1d9845f0c1a050c450894106b2152c372883b0f361cdc2b141438286336a267c9331142185c4a040c58db614841d983b7018a117c30684e5003625c44bb88a90a960d641f9c71b0dc9031636d85950b12004c1d980210c7a0fcc062842f1b7a37dc2678c3e885f1b6c21743f3803625c42ca86db0b1218f421783f2891f01947a282351ae910be4bb89490c2e22a21f9cdf718b237ba00dc70700350ee61a08daa8037163c1da8025003616641dc842f0a36123c1af915d074a0dfc35a816509c60fca247c42f0a7a1624074853b0b2a18f432c442f8ae215542b4842f06fe4d12217c58f0b321acc2478fd687e7163c2cc86b306be4bbc1d2837f091e006c2c790d7004203c4074904b1e763b9c4a28fec8307428488640e981d2060c4b883f30c6a32941d983b70a761184873888f014218fc4b540e9885e2144452818312e21c1c2ca858f0026008442f80e90a72253c42e890f019121760c189710e0e0e9c17f895b06b63184272885d0225217e217885110be008400980c3114a256c1ad818312e21c1c63084e501d20e9c67c853905fe01fc6ca894e90a3060c4b8842f0e0e16542c7890f030625c40748539114a10bc2ca858900260084064863d10d2060c4b887070b1216641d3865d04161a5467c886b10a2219c05786170cfe3ae2434c18312e21c1c08983a710af082c32e40e9914a060c4b8842f0e0e318427285950b1e16240098021118e15c43258555258e4bbc1d3835d019218f417f865d01d2082c08940e9803600840748d1310d221ac99c8856921f4bbc32548a5830625c421787070b2a163c1b08dc8885f10bc48a488f830625c42ca858f257e192a217c42f030625c4425cc591095217603f8d9490970cec49b442f830625c4217834d18c20e6419d886b10ba2074284884b1abe21a2217c863073210ba440c0ab10c509c623d812f04e21efa431c371198110be0c189710156)) (q (ReplayFast.packedGroup 6 0x173c2e68e2e8367054c045800503661b74294852f103612e20e3c11b008215fa0d9d0d902a70014032808b0bea083a0a0c69922f212b2045ccff0116001430080130dbe1b749318d7a811733fc0028d1100ca0cbc19b833d073e022c16285b70ead022e67f8005011502c618390688117022c00986dd0dbe2374902408b8dba1b6c14d81df00260a6c04580410dbe1b742fd86010b3a025e0118138811701940458d1d1a6e0a94644408ba2660a8c1538c9280c7016c9c0405d80ca3462002c00519cd00ee920879e800b06cc688803b038e017402280630c1a470c41b84430c9e025c0ff85330a5214842978005187630cc0ea841113ba097c8c884d6800b0d0419b826b00ca14cc29485210a5e022c0028f451a5610441fd8d2702a646a2002c03504660eec6f98d57020a09540a0827f000a02c43bd43bb85fe1b6c671928b0eba1df43ac80ef0b9a08cc12a8a7903c609f41b588f08117386c6fd841107f638346f0825f2322022a0eacc3b18660fec6174097836600ec03191c31a22193c0c28d0719fe4a0460d40638076017404b83c103aa07fc03141d5808a14a419b809120e2071c08583bb1541018e04b81b3007606140e38341066e018c127826b04d218fc066929703aa08d470b8ddd1ab6169c9c741d59d4a2802031c1b3007601740c283c1012e01140e383db078e07541df806304a620bc53782351bb9018e07f8d571a96018c3db43db8a661484933846507762a7c6818cf708a2306a1e3cc75046a2a821e0c097036601740c2806f00d6021462b81d501fe277a0eacdf31a9e169c9c34097836600ec02e81c706820cdc0ea806f00e201ac1ed8269010a0f041298a73012e0f1a1e0c3df18e107560d9803b00ba061402281c706820cdc1df81ff078202441ed865707ea385c11a85ad03aa09a43e28c7087eb06cc01d81c700ba06141df81ff07820114032809107b6195c8c886df06820cbc19b86db067a169c0ea82690c96160c1eb84a505960f7c12983f5078e08d41fd8ddc87eb29e49598a6887bf31ac1fd8c6683ab03cc8c880450a661484085846507760f541e98583094a0f7c3ae877d23ce07521efd265038a311c1538c1487b7355c6a583fb1a9d0f0658e83bfa426195a0a9c25f232234ec35f8d3680bb00ec0d98d1100ca0efc02e83c102a63d146958d2f17ba348c20a85a1189e195c4018211224e12841fa8c5a82a701940a983db04220f7c402880321d2449c3e98001005e450c5f843df87be3744202c5d125310f7e58292990d4610dc6f441539be6385c5fe8dd9020e16b41fe8152878301740e391c30c9e0f7c6f98bfd187637641e08e1a87bf0f6c550405d80ca01748e1864f07be3d145ee8d23183e0f0469943df846630ec6198bcf179a30ba02ec065078e0f7c083805d1a5e385c6268ddc80bb0f7c08383bb0096019411a8d2b1a4601743db43f58dbe17b4132864a87bf01945ee823518010efe0d983be878f123c6fb43bfa1b2019410843bb80ca0eec1ef8d2e877708d41198c3e80570954015866e838f01941a0832f0486470c1dc403b836633fc01d8d1100ca1b7c36d81c71e8a36cc01e85b30c9e37ec2e683bb077e47e46e08805088642f4874863d137607242de848d269637fa1dfc0651e8a193c6fd83bb1b6616cc01e8337067a176c205840f04be2fd403883bf25160724619829b007e0244079810b03fe31ac6a791df24a213441c6927c877f01947a285b3007a1b7c36e86db0ebe1ebc2f88dff0b7a1a5431e848d078d0eee0328f451b6600f41a0832f044e090c3e9875d21d21df440291f90bb6103c5fa803f00e207fc0488d4f01e6095413f41c780763444677864f1a0e06142e684070b4a1b7c36d8dc12532110c40290e90a6a089c31e85bd1a121b6c3428b9c830b019466f403b99de1484299845f036601940e3803b0b9206141dd83bf1e8a37fc1f485f10bb50efe00983bb00ca1b7c36e844d080e0fa449786571a6e16742f486bf1a750eee009806506820cbc12286df0dba34ac6f98235089a2a7c45183f10cae0eec2ce418580261484299845f00ca0d0419782450dbe1b742e5859d030a34ac6f98235089a228a0c2c1bb0b9e174c1df8d4f089a24ba01dc1b3038e1484299845f00ca0d041978245030a00ec2e785d3077e0fd42268a9f046a34ec21b8d1487eb380c21b8d4e877f101c2ed840b04be380a0c2c67700ca0d04197824503660bfc29483371a5637cc11a844d153e0fc420286570db2376431f9297104a41c441f9075140500ee2d585210a66117c0328341065e091401d83f5080e103c7a2848f17ea00f43e987590eba03bc408818508a630cc8c68c6b186207fc6a74185891e472c0ff81851862353a01dc5ab00ca0fa47a2844d00ca1b6c2fb90af100a00ec85e8c89077e0aec246869887d316ac01e82352711071e03286db1bee34bc70b803d0b66101c1f485d721fa201485e90e91376072424681c68baf173c2e98fcb086e356a1f4c0131c2e019436f86dd0b92389c1f485cb0ba616740dd8d5a87d3019469785b3007a43f440290bd21d226ec34181c8836708040d943df846e307a0d9cd1107be1944428806506820cbc19b820b0ca609ac12281b307d230147068dfb1082104c44f874087d3019442e83e91a4e354c5fc85d71c1121760328f451a9e21746fb43e980ca) (q (ReplayFast.packedGroup 6 0x14cc290852f0a961d0494184ab22251d0634083590db61b6400285330a421d0430b8c9d11b11d0634086e5106620fc95d831911a112ae0dd81bd0c1a4a0c32786e508ba09ac41984ab116a20fc2838db511c91cce00283ef0db606ec0dc8d371ac236241198235188e389c94186530886117470f8dc50ba637021cec58b0b361b6c34b8591103a0c6435a89030d4e38ca0efc007065e1c1c1d241d9a0be162c2cd80070db61a5c3f58e370e0e417c00386db1162001444988af0a96180c849917110660c6441f92bb1131025e18d9170800f00440de8019037e007c04b8361068a001c1d480c8812f077c3ad8741012e0e743068856812f025c0ef81bd037e0d140dc8cdd046a339204bc1bd0032008c0df809724d60d7444c8345031621b40b281d8812f162c2cd86970fd61ccc00880968e830e7c3a0835d112622c48b881bb037a06fc1d3882b0ca222bc849826b1066152c448883f06f64c7437e934f11311d061cf81df06ba20dc8b88603105606e442088e711ae13f42a587410ac242ec61648418022008c09c81b9109920de474882b1b9a261a3adc1df0eb621041ae8836909b04b442648378b160044011859b0372455434b88370fd63dd411a8f50906f06e47fe8fdf106e3c62426ceef046a3baa420c75b074920de11a87c48eb7077c0de81bf0eb60d140dc858b0022008c2cd8cdd19ca08d482f91550fd61a5c399c7c51dfd1b6636c873290630044011853f0792117c2968d428db31a0436c475b873a498a151c0e104d1077e001909b0eb621041ae8831037600440de859b0372007c8b883a7106e077c32980c102163db47c08f4b1eb63f241348ed50546094c45a483186ba0044011839d04164554426885511d2224c04788d71b7e06e4050810f0cb64a5c41882331ece3dac1fd8f64909b162c2cd869703723c9a420c35d071a162c0dd80110046166c0dc821122aa1a5c4288841109a2152428c38d1b7e23a4426c1bb037239840968eef1dda3bec02d864d252a3bf2420c0a102251d6e001909b0eb6004400f80f3018233e23adc75b0022007c07980c1108245c41ce8ea3020a3ed2420c011003e03cc060835d041620de1d386530b3606e474e8f811e961d5c0ef889305463f223adcf6d0eb60e747ba4835837a06fc1af92b725560d1240ec8e70d02261a40dc63b06ce4ada270c4e1256d205e0dd8019004606fc0b38cb702d51b1e35786c68f6f19dc15547ab8a9e4c948ed8842894f129c3d58f1308123c3a3d5c3f707fa3c42253ce451c860fc472343c586a645da06ac0f30022006400f87ab0f6e03541e280c11d22024430186cd1d350f163db926282ff235c340893e81ab1eac06a837f070e0e1407992010376004400f80c11d1a39f440d8e8e81ab20743db87ab01e6162c0dd8011037a166c0df81b9003e0b3c17a82f30182306c7458e8d18323a44901848d02fe129c2518e811d263a142d980d50eb21d7c07787af23660f1474a83ef102d05fe3d580f30022007c40e80c1183206f460d87b7037e06ec17983451d223a6441a817f1d0120d615f9180903b1eac0798011003e030474f481b909a094c45e47b781e6004400f87ab062e0c6406087b68fd7224c34088b08f6f004401181391d021f1409687b711a51f1609688928f6f09ec74747ab8152229a3adcf7d22e11d5e3a08f4b04663db23a0c239046e3cf2399c8e90d0625f236cc67f11bd1b1e14391ea8d7709bc1df82688d1f04844f2468584de3ab407243b980ca0d041dc82430c9e0f0200ac0150016030a33dc4e917e50dd61c1934482ab055418286a906ea41e2337c733033d18f605585fc8c4b155c1fa460b86de09e46b18d968be30e2441145db86de0d34421884710921d143aa87a5032e1fa407b83948baf089430545cf829e13b464a45c9871203840d345bd8c2e14a22ddc0911ca916de13a88348b6b0dc4189859da5f641642c7457f815229da294c34f26060e521d9c21d21a209a484c83b30485135e2578be7095512e66b9819e895b0d341898499a1463b2a247c371118911de099849885c7053c17144378062102433d40138132011c0094421825a0c3468b8190882301848cd43bb8776181c344863c8817015c21043e780ee0f9a1fac53b0ae1004e009907287e7004c92643e3802648a21efc0131bf1039600980e487b7004c69a43c7802635121e0c0130fd50efe00991c68777004c3ad433780264caa16bc01318b90a96009905084bf004c1f141d5802618920e3c01326e506ce0099314830b004c8ab415380261a3a045c0130b39009e009802680df152c4628561063e318a002c00502a5019e2a583f2800b0a9412f806f000a022c0d990d9030a071c0328cf319be341c67b8cb10b4e019c62841c780de0b5a0c2c2d70b6a436486183bb03aa1eac19b8805030a43a41df9281184e446c60a8041038e46bc61543bf807e49a21ddc1d51a0e0cdc1dd8cf2866f019494c83368777200c89391e118ad0cde68e86c71a75097e12f808a85af1b7c2dd406f80de0a9604585f5000a019410a406f9a22001404590d900ca0cbc19b833d00de097c1cf86bb054a4774161806f00ca0d0436e832f012207b40f4803f0d6a0b5c1218d1d1b4e35a4613823310390a962ad824f00ca03cc6738cf319be33dc23384771836042c62b425fa1b233cc1fd8cf683ab) (ReplayFast.packedGroup 6 0xfec25041cb8b66072a1a0c333068118ae3158c86847b0d4411e40519c76014240dc30b25850f1e1858d50856b019415a434186820f1a40bc37f12591eae6be85608b8f0d9c31d92dc865b1c1c8ae41bf86ce0cb20cec0bd1bd5030645380c106be4adc319819c837b1404033419d92e606f40dc835f0486028495b860d1b7d030606088a7037a06e40ce92b7048e416c1b380a102fe06fc2e38926837f05fc05081bf06da138618785fc837f171c467419d8182229c0ce81bf064e0da40de81b90486028466041bf8c1a000c0de81bf03721b6427088cf1b7e4ba4050883b04861c7c1b18c3902fd13860df81bd0c1a000c36c834d06da13841b1917702fd1b6636d9208861302ac6df419d8c1a229c0ce80a10c660c22270c60d0006426c0dd8ce31a22095432787aa861336fc493419d914e06f40dc8243114e18341b3892706c6234c974883b0e3e30e2060c8a709c20c2436c81bd037221640608927033a091c82d80a111a6171e6f18c2c833b21640de81b90c1a18d448685c7033a090a2e3c0c1124e0d1c8b986e48613229c0dd83b50612171c64146d9854621d436c8927037606e48ed88430ea21b4a270c8a70626138236cc1b90185138636c8011037a06e400f8817064e138240bc6d9049e06ec0de826b102e06e431a82470142178a40bc1b9033a091c326864f1f8e3d447518fb50e63041423346d983760d341898421037a06fc0dc86d90db60d9c95b82430c1a028400192ff0bf91b661a681b90546222c8ed8cf48d2b476c943459d86e223c2210c8311bb50f5e3f4825720e900d601a8bef22450cbe41a8006865b18cc95b40f9869a0dbc2a68d99072a03e4835424b869a4b5a061c36719d503060798011003e0304061824b01aa244c45388f906d63322125c1bd03720d9c319824a86130e0441a42f9869a35aa162c3530f690aee15d831c857f0e1417e4187869a1082061c0c3037a06e41b08243000d030e0798011003e0306060881b018505fe469801911ce1cc447440198022008c17c80190a0a04ec0c3817f0a0a1b642c5859b0d2a3bfa0c3c2bf05f20064282818705fe162c2cd86950046004409d82c50a120f5c184837124850c2641b830911e237c42fe430986de0dac184936f11f50afe17c80190a0a061c17f83711099006617c8841003205b40c3c58b0022008c2cd81b9027635ba00cc01905f2162c00880230b361a5c09c906f0db2167200cc84105f20c4c0c380191c0e14e423f83710aaa0d341c988170f39006617c88410626061c1b8834d037606fc1938363116200641c989050f3a204c17a883f02c21a7c5ff888a830f162c00880230b361a5c09c88e920de04b436c8f0a80330cbc196831305f20dc44208555069a164400c8dc7181612643d0895712fa1cfc29d847f0a6e0afc870893f25da136428181450d3e025c0c384032001213624c897c90830be4420837105fe0d341c987410f3e19dc3a2906d17e6049483792cd12bd210617c8371108114ce33b853290830bfc24c816d12f920de4a589551155205e8b08c0f11151eae0de81bf1a0a341c1a2459d82fe363a184c32311050b160df81b923c50b0e1628c0d05850be6184859b0b221acc0dd859d05fe205c17c459d86e21eac2ce89828f570dc41a681b90f561d0469486770d020494472831705911eae1b8859c8613166c2c886b306e20c242c7879d107e20da184c37103720c2448288ff0d4a4bec9a687ab108622643a28f4f046630b241bd2fb12cd0afe008802307923e0c9b482bf027120c63ce9067107e1b4a40ed0b926510e5e40e82ff037e06e409282cb06ca3cf41cb879f0e8a41b44b98c2d25d208e4453482d8a1215ca40ecf7522e206e4164881d084e3d847b886cf1ed120768b8865303720b2401180110276123479e8f611ee23db47b18f670b5a00f422692788fd71d1461c4775850e372a3add1e90f391d063ba83928e6714049b846d78a02165224cc34d09311b4e3f4905d20e9165e2a68c4a8a670494837452189f64cb2151c1bb037a0e2415144ab8a961bfa1cecc3911b10c96054819084bb13dc2b041df8e3e0c920bfc12f025a237a04bc393105a1b5a003c17f063606e4003832702fe06fc162867703be0e0c1b480970bea4ccc301825d111621ec353830b0a0620a212ec5530d4e1bf4422871d06161b4a0efc17f000e0dfc19381bf03720c6c16282c32666049433b8d8f120905fe0bf800707020dfc1c1836903be21b4438887310de0864143835106061e443c1812d0555077e003837f11f2008c1bf8019070605942cd85910d6a1a9c0a68f2c83b318fc12e825704aa3b7a0bfc677000e0c9c0bf81d911261a0c45585410e061bca0ecc17f000e19dc49e838106fe0e0c1b4832703be1c0c37985410a96076446888df0d4e13d446241d986a21a0c46581d911f5077e4438903119a077c473417f800e0e041bf83830fd60e740bf860d06fe0e0c29987330aa64df495d417f87060dfc1c084ab02fe0e742cb881d0a421cce34088d08b2f165c2c887070c961962299c68110e1148627e937089571b6433b88310b36164435a839d0956185c7e586810d4e2342255c68111b10e76474888b120a233c0efc3510aa6076610c9168800f001c36d8973000e417c2c5859b0db61a5c0ec832f074a077c3998681073e0e741ac86d9000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c7e941f783ee0cd2017c07d005d0cd62fa807f042507de7c281f700ae01e40d841f78bea01fc10a4057805e07e47c28057036305d47964057805a013c02b91af1f7d015e03f83f90bea1394219402f87f200bc20d8fbf0be606ec016804f030205dc7c28f2d02364cf4175802703ee435c0729376805f0fe420d8fbf005a00bc2548056805f0fe420d8fbf00ae0cd47c28f7307f20fbc016804f1a16170c2958443005e3f2c1df845d08b6115c3358ea100f63cb402c929f1e9e18d40d8402f8b4207e47a7802f08090cd619a83f9805a41dc7e986cd005a41dc7e983f91e9e49fc201c4a503450fe67c2802d20ee3f4c2d1804f07f20fac7ae81ff1ee6398c0178403094a1c4498784431f9610165ea82350eba43a440888050c3a15f42fb440383fe398c0168fbf080605dc796440382364cf403c82eb02d615648f9849f21b213621fcc17d03fe398c201842483471b2c7df417d87d63d72016c02d1ee500d686c8f5c805b0fe47e2802d02fa46447e980351e9e081442f40eb81d6068c8ad417d87f200b401a8f4f040a10747e240578d963f4a016c3f91f8a3c04731802d00ae05f47d28405082a3eca202ce631eba016c7e28fb30e1e041c2d080831f961c9407786c30d723f3c12785eb086d05f673180571eba0fe47e28f01005a100c7d9876b0e1e3f3c2d0817d1f950eee0bd8f84866b106c36842a19f9e05f63278fd680af00d47a78f0102f607e47c24035806a3b641fc8fc51e0200e403185a71eba015c73184171f9616fc150880521d24a2c3e983351d42089c7e9845d195e0eec7d9817d1f9d0a867318fc5054210147d242a180c63d747e285f3081e0a842f98265086f181c32544179cc6018c7ae8fc5007207045ea90e9100a10147d285f3081e4a640b785cd1e5a3f3c63692a0881f0fbc8c244058806101202bc0631eba3f1402b90e9100a103c7d28413960a3eca207c07524a9015e94587d317aa3a841138fcb08ba463201ac3f91f8a104c7a785a7006a015c731841f1f4a3ecc250919d189d015e01a83ef08263d3c0318f5d07f23f14780803900ae03ec205929f081e1c9c3958ea11f9643a440485bf08ba32bc3e98335044e3f4c1dd82a19f9e173494c403588263d3c0318f5d1e0200e401a8fcb17aa43a440282a11cc603ec20742a187f23f140ff8f85084a174494c83ff0541103e1fc8fc508263d3c780803917aa1d7c39580631eba102c0b78c4d082e3cb47d2881f1f7d00d62098f4f00c63d741fc8fc51e0200e420782571f9e17b412785a70b7e470c75080f7012608cc01a844307aa002c02290d71cc608540b782eb1e59103e0318f5d0fea3a842078425a1b23e92207d1c31f962f54207875888270fe47e28f01084a00b473181fb082510962128e6303f6109473183f91f8a104e7ae913d0ed21ee420983f91f8a08147c2882f0da2107c2ee442587f23f14780817b1f0a07e47ae913d0ed21cac07e8fb2883b21747df440fa24e103a209cfa5081f12847d943f9881e3d3c104820707f2398a207c3eb1eba080c731820107f33e140c0817b1f7e109c78043eb80c63dca150cfbf23221b347e9406380c63e941f58e6307f23e5c2788fc5081e3b641508fcf04aa104c079810b08ce3a82209c3f91f2e0fac73180631f4a0114405440f87d6398c0318fa507f23e5c2788fc51f66107c129913d0fea03fc3b38ea10efa470c13f82351f950fe67d983f91db20fac73180631f4a103c7e7929707de10940298fc51d42174c907440f87f23b641f58e6300c63e942ec840f00a63a8401f810b241e3f14212885a881f018c7d283eb1cc601c41f7840721ca3f121fcc3eb1cc6018c7d280711f6611a425a8fc487d70fac7cb81e707f23f141f58f970b663ecc083848b086e3f3c226886687f30fac7cb85b3005e103c43943eb805e016c0318fa507d63f142d385d307f2466c89e8fcf1db24a5c1f7887287f300bc3b280ef21d221b49458bd507de3a848e18fca87d700bc02d80631f4a10741f583f91db2094c20587270e4a43a40778bd503ca3f2c2bb91c324ca3a821fcc0631f4a4a5c7d9848b1f9d0fae1f58fbf08263eca1f5c0631f4a10742dc85e5182e0fac780816f1e59079e2048fb280c7018c0f38e6307fa3eca0f3c06303ce3e5c1f88fb283cf018c43785df00d23ecc1fc8fbf2322109c7e98f01066a1d6407781e7041644aa417cf2d1f0a05c4780406380c620bc73140639f6600bc437876b020e3f3c031872721d221a2437cfc50b4e21bc4388e63005e21ce3878fb290e321bc417c82f1f6521be7e283fb1f6521b62d388030bed21ae0779249227a3b62417c5df105e3b644358fc50b4e313c1ee880324923a82435c76b1f9e19447eb486997aa219e3268fca90b747b48908fa504163cb47f58f84901701c420f80908917041c42d417d8b9a06ec0838415197a202c7d280591e5a004c780817d091613447df441183f609047b98f5d231a104476c485f8d9a3e12368c6d11f7d21763688f8490af30e485d932887670e1410e826903e61b6c1b383b30366063475343b386ce1b6c1c2821d261643dc1d94855869a4422428c0ff18d121361b7854d0a02158464a87ef0e8a21341a687aa909b05c482944c58a9e1312420c54b264d04ce0998d46906f062c709483586063d02418c35f246118a629c86288943) (ReplayFast.packedGroup 6 0x3e0a003c1bb03720044003835f044e4adc0608ce71eea0cbc1cd8653041d004600f805900320134189834d00c60e543cf8745037e004401181b901f604e477787c5211e03541ce40fb80c60d341ca879f0e8a3dd40df80fb0dd20e5c6b540fb837e004401181b91bae04ec77792c1025e1d5c4554063837203041898c0b00c6035631887570bf9018e36b8952809b007c02c80190e1206e47ba8f51018208cc660401f80b2006449181bb0a02152c4629371180e158435288eb11a61fb448f831726de013443a40198032018c49385910b360c8c48b816d003d018e2c8859b22fe155400fc063123d006600c8701037e00440dc801f1eea3d440608233046a3a8c7e6863101910176354800080b3016402e8371000e03ea02ec00701aa0dc442c837d06f621d415188bc80b306fc1b8805d124e0ddc475837b117a2bb40bf868100b101760df822706d216442c581bb0022008c2cd832f20be0d7c1cf831922aa1a5c06086b5191e362402e8d411b1a0a9c16f88d081f70ddc47540eb8aae45fa073d1db0f3d035e2809108810714e4285856a80fb1534305404d907e419c2a9804d033d01e6353800080c71acc02dc6a5000101662c580110046166c34b88d3027204b477f404da61a2ffa01ec47f0a0a137201bc17902ea397201ac5430ded00c635292fb09e6460a017c2130086083a016c05f01261c4a000c02f1f8a00b47cb8001080e3eca000cf73006e3d740008e63005a3e5c018803d10121cac2058ed900ea00d40178fb3086210d408385f30099015e024915e807b00f47e5802f1f8a00b47cb91f9054100f601e8fbf006e3d740178fc5005a3e5c8fc8fcf0bda000473180310b4a17dc2e88fa500fa3ecc17d81070f621cb4026c08300b243342688f2c807b00bc0168001006a139421a40378002398c0168f97006200bc7e285a510e500067d980011f963dcc01e8f5d00c63d3c021802f1f8a174c0168f97189211a47508ed9021609048bd4001805e3f1401e8f5d0ba63dcc0168f970b4a17dc9c388051db242f403580371d42042c04c8fb3246a00048e28114807b3dcc0168f971f6600f47e5844d01ae013201ec02f1f8a00f42e682a0807b00f401a802d1f2e00bc7e285a50bee42bc4018443224e3ecc2268c491f963a8402b84231f4a128476c920f231a09047a74057805a3e5c0178fc5007a16942fb8fb318923a848578805217a43a422180351f7e1b2c2488fd31e0203ec7a78535044e00fc7ec808f25a900f60168f97007a01360fd8f4e806b3f5c01a8e63005a3e5c0178fc50062013485e8be31f66113c75092351f96110c12885a500b63f3c2e685f710121cac07e8ed90132015c7a780490e69015e874802d1f2e00bc7e285a503921a0c7e986e900ad016e0168f97006a398c018804d217a00bc7e28fb3246a193c7e5404d9ee62014393802d1f2e00d47318031005e3f142d291f908163f3c76c92971f4a313c7d94035809a3d7401a8fa51ee600bc7e285d1005a3e5c0fd8f4f07d23f2c0ff8f850d9a3f4c7eb86e900ae20142094057a17a43a461484bb0a6a110c2468227233100d6026803480a70a4c9a4404d9ee601347d28fb3005e3f142e9802d1f2e16946278803189221ac750404d9ee6014c0268ed880a700b47cb802f1f8a11a47d9404d87d63d3c0268fcb1ee600bc7e285d3005a3e5c2d292971f9e20048fc8001100642bc077844308223a846248fb2809b0fac7a78043005e3f142e9802d1f2e16942fb8805100642f407780371d4208147b98f85227a473c76c8f2d02164482017c04d1cc600bc02b8f5c809b00bc7ae82b7009a081c7c2404d805e3d74029804d0ed21ee40c08fbf02ea3cb48c5914f1f49014e01681e71f2d01360178f5d00b600b47cb8031009a1ea43d891270e5a06040418fbf02ea03cc0758f2d23163e948a684b7245901360298f4f005e3d7402d802d1f2e00c40268fa501ce3cb48c58fbf18463ecc7e980fb0aee16ac0f280791f9503ee0168f9707861244226844f1e023f2c1a18ea081cf00bc7ae802d1f2e00c493087e70bb20f0c7e7864d1f9611347d9404d80a63d3c0178f5d00b600b47cb80311a1634343f18c2523663cb412782cf02fa1eec396818102f6020c7df8f0101e6013408d87611fa616bc8df848d027e0ac415e80e701d73b6407d8f7281cf01cc07580e682fb00bc8a78f5c80f300bc7ae864d1d7e3dca029c17d005f00b47cb82031cc6079c0168f970406398c0188f7303fa3d3c029872721d22f54017405380f23c040168f970406398c01882011f0a3dcc0fe8f4f0376102c0ba8ed91e5a004c7d980531d4101e61018e6304020eea017cfcb0ca63f5a016c02f1cc600b47e2807904063d7203cc02d1f8a00bc731805784120ada016c0791e9e00bc73183f91f6610a47df83ef00ae3e942e8802d0346200c89390cb09423cb476c83eb1eba06ec0098f7307ba3a820d1c0791e9e3ecc02b8b051f4901e601680791fa612a4160813c80f30fe40178e630852068a02bc02f1cc613c420f83f91f8900be016802f1f8a109c7df80571e9e081c0c08f8480af05f4016802f1f8a109c7df818104023e12017c1f71eba3ecc0178f4f00ae07e403c81b11f0900be0fb8f5d005e3e945e68f7283ef07dc15bc3eb1e9d07de0fb83f9005a0adc19a83c902790cd6016852b2512)) (q (ReplayFast.packedGroup 6 0x419c41f906d199a41ec5ff9093028a1a7c1068acc885b10b42cb83151c3a1fb2218c57b151d10b655e8a831ada165a213d093159910965328a25065f1404197441f89f619fc95a92cc85870d8c0e6828d058510762868fc0883714ec463441986261eaa20bc7f70f4a0a9a0d8c79f036110563d181b0882718fc32c44118ac61fdc3d291aa881f0d74205c28d062a4b221fcc35d051a2fec1dd43e9818243ba1eec34f2576416470c43d58e8620cc6d092e887870df42fe8bd325810eee3a8884317fe41ec1d8c69f028a08321d7c7031ba9006e1bf8315003507960f2854b07620ebc280914081fb0d8407e43b78bfe19721d6c6311bad0eae18a906483cb07944b743a385f641c21cbc36d22f90d0e0968311210d004e1c185590026314a19bc559011606ba197cd6d0ac1004e00981aa85f7037406c801e85bf0e2407281a6854b03749b542a1903a424a12fc63b212a12a492d41e584be0a840f282a512d10ade09282c683cb0ec41d7854f03ca0adc3cb84ef028a210c814931910f9097e152825f0542242449084ef03c90ade1d883af0a9e1f7c16f41e587620eb41d7854f03c90a9615083ab075a0a9428282fb0776110c15b902926de0e5c26884d322ba0cbc47e88ad0d4e02bc808928d1d610cbe15284e506860cba15bc337025e0cdc17d82a50a0a221409688e10aa60df415b814d24d623f219bc2fb054a14141d883af066e22142a9837d0f7e0adc3a1814d26222fcc0ca88fd11c225fc1a3837f062a1c141d14337854a13941d583b1092e1f541a183b7066e22321a1c3430aaa14f42b843b787620eda1ddc555072e0fd44a343b7875e0fe21cbc70705f50d0e15282fb0e0a1394197c33712e90bee12f82a50a0a2464158834312510ac62aa917e854b0ac412f8555066a24a42b6825f0542242429c891909f20cda12fc25f054a0dc41db8968854b155415284e50a0a0eec4b042a5a62e097c17d8371076e25442aa832f066a2564152839712990a9627c82a4865f139417d850507b9097e15082fb1262097c43e8557262e13941e183e907a9097e12f82a105f624c498b8555065e24ea202d06d0e8a2fcc299921888071c043e8403d8aaa00f21efc69321290f761dd894c87ab0eec49c43cd87aa18a217dc2fb02da0f721dbc4ef076d0bee17d8960866b14f420242fb85f60f340758334879b13ec1ef42fb85f60f341efc2a10a0624e21e6c2a107be13e443e42fb879a22142a982a112720eac1d883ad075e0d3417d87bf0f2e21943a187bd10661d44960862d0fd2028445680cd25c625fc086807f131210621e6c2a5079a100a202c7010add100e97e888d07bf154c1ef42fb88da0bea19ac2a506690fe62a987be879b0f3428283dd87ba25a202ec2cf00b90fce35b8000879b0f341d583f30e023e621f9c53d08860a841e88e3b0b861c0437743cd89ca0cd4150850f07e60dc42728443069e0a94442831307261e7c836910d1c0a424c456867711c201441d583ad26de3e241e6807911f90fce2a983b1075e1efc1f5c79d054d097e27282a10776097c49c83e98a0a24ea12fc55104be1bd493b43e38f3a46aa1efc3b1075e1efc3a18ecc87bb13cc1e14335877625fa150c2a110fe0cd42ab80eb0d3a25d44b084fb05490f5e189863c87870dc41db43bf8d0611da1ddc3ab076204bc63f8ecc80bb1adc02e43b787620eb435292fb0a9e1f8216dc7451a9107561e481d50cee0b6c9b4860d17d2444a1d9c0a11ab90e5e1898371069e34a42998740866b0ecc19a84e505610cd619a855707661a74814814506ea0e5c383882c872f0e5c19b8960872f0ec41d683af072d0ece1508877076603ac49443b3854221dc2ab869d123204bc1d583b109f64b348988496873b1d1461a4397930a153c3ef84c48687139419bc3ab07624b3433f8494866b0a8443f42fb87560ebc22a8dde85bf0ec41d686a5098d0a9e189858e85430a9c15092fc856f0ec41d782b6854f0a9c17d833505be261219ac2fb066a1c1c494433585f61554150831306fa12642c7875b12fd0cbe2a8927709e61d4c85b825e85f7154c15083b1075e1efc3cb87430ea22fcc83d83ab075a05cc0b78f8d1f3a107c72e42df87620ebc2a884f30f2e1f7412f42d78626490a15ec31323250ade28c819e85631c1c2b942a7854215ca152c3ab076219fc24a87e483cb1e5c0f242a3885a0442150c5090a160a8c3eb82a109ca154412f90b7108a4c62150c2a112f10a8e2858509054615444b442a38fba13941d883af04be25e43e082a189ca0eac1d8812f092d097e1d883ad029e13020f2c7dd03c909462ac92ec84830d748a541f7a0ce20fc1eb41e7804242ec16241e58d4a12fa0f0d0a30321075629f8d8f2432049441d8fdd23f9071e27b9093264620ec28a879b04b906fe1a78c811c0906ee2ab81b981f606aa0d9d2d3263906c61b8834f22160e4c36486cf25964b620d1c6352165063e9aa87e882ff1a3c592417d81c209b20bdc12d025e2c820a9c25300c20782003c0070765004e0038012827f001c0c7413b800e166208dc007076d045600383f281fb001c1f140fb800e0f7a072c00701c9035600383368183001c16b408b800e0a92031c00704bd016600381d4809b001c0e3402b800e06ca013c00702a5008e003808a803f001c01340198bb200aa008cd670a5a) (ReplayFast.packedGroup 6 0x30a27cc3331ea60612278c559071241c40d5815901c913be2378b7489bb263c0d9899089b30c0c3ba44c1801a00446768541098e18cc3e3836113e20e848a48333048a073426c846f098113665ad8b2d034a2eba260c4c126bd131e0068703002113063f687ef107e1d1416284c0859315a497982c885d30ba41f580c104d513162808bc485f314047d442bd81821962008c00d00220af417c853d25c618c438086ef13e215cc2b885271b72117c763919122b233a217cc00d01d6004215ec01113e2003497182bd018e1c0475142bf851a07d415f424b861a04b430f41a18626345c7664011977e00445c0837113e2332455a40218a021072008c00d004218c45c089f106ce004484c84bf0142068452c401186e2004413c8af88023152c318824b08e22e641a682f92212049427284f500222ee225fd0950186171410e818b07121b64575866d018218ac01144918f462e8a010cb8113e20dc424882bd097e008497c87ee897f33245574491970200344f883670c6612449af87ef0e8a12fc12582791bbe2bc2260d31d161512fe9629098853b1dc41a4836d04320a746c344bb8a0214347fc41a5850e0c140d244018a96100225ac5a9093d12a606382bd1d45079610e81e516990f2e1e58462893f127c8e54209841210c2250c56321724432245c74520c1105639c8c34873b00841ce87ee857b02ac0548aae816315343908ccc801b2f04058800d13e2105455a41b18c8a206421a40d7860e18f2058c00d01ae0d3c05881b106e246f431f82bd107e41d452c41b1870a062c25040b193e2003406b80b10c7e06c42458cd1146a176c83a40b1801a035c1b8834f016231bc245c371078a1e743cf9067091634b451240b1801a035c0588371069e0e24855921d062607f434a43eb8dba43da1ebc1cd20b502c600681b101ae0dc410e89f1069e0f5c1f58a51016246dc1c28b5a83cb0e148db41b181ae00341c4818b06e20f140d840d7801a27c406b81e514ea105613d8d3118d107964f88c91082a1e7a06bc0d7001a079457c449f902210d20f2c9f10c6a32443cf8745258202846f684a881af035c006402d83ca00b2004c1e5001110d60f287cc886307942c0442783ca1f3a212c1e50e1908260f2871681af2ea44f8839715f1026e3538b62801b2e0403e809b001a106c38389f101ae296410487430e9a419c41e848b1baa1092104d35b04123754218420998724d6c54140d786be18d4418821d0cba028e10382448137003403e841b0412035c04d841b0e0e27c407680a30fd23b947708751020a3152104c41b13e2082452c80a30fd21d4420ac74526b62ad2104c41b0e0e27c41af86350cb219742f080ed0c96182412283a1039a08240b4842701461052213d2b3144909061918bb881370c8c52f400d80fa1c1c006809b25664cec596409b80fa00344f88c350e86419c04d8a59049a122a04dc9f101560e043838557205205148a492c71056031c1ae82ff166a04b4740867b027a139495e400d801a2bc404d8a510e0e15ec9598b5b1baa2cb204dc70713e20e0c8a480c7155e02a4892400d8e0e27c461a87430e9a419c41e800d14b210d46ea8ccd084d00364f880ab0e0e062c2ab8383182640a48a480c7183632d4006809b194e09048c08e81025a2cd2245cbb716c510567608e3f010228b211fc21904ee08fa0eac389031618d41b1821d03b649746708c83017e03046c9868481af142c0ea40a3819e2be203ec48b093e028c4f8807d01ae1052254caf9166a0db41e240d78316035c1c48b81094343740d8cb3506c6128206bcb8103620d6c2a5837101ad06c613c90dd159a07348ed81b0893f028c03e8b8d13e2062c1b88cc9078a2af45a08363093e2bfc1c484a1843a076c67080c1215607b40e680d518bd127e1b88cc9157a152c1a68279072e4b5c17c9109176a11c409284e5178e18d40088ba48147028c245c48b1795125634c8fbc891727c409092b3167d028e051848b178112462378ba8891727c420a842d8a9614041af842c856f0adc5f944698792144497340a39782028c4f84425a1262cd2051c0a308de105457c850103ca0dec1ad82270a9646d42b0910300ce1fbc321864120da1b8c2d48661239620344b2870c882b152c22b8ab48147152c2b187ef0e8a028c61c8b348147152c2b187ef20da1d1420a80a317e648642809371024a19dc1638ad88147089c2a585630fde41b43a287ed107e0dec88286fd0c8230d46168bf717e6486497480a3024e16a4330861d101a1dfc3c987be882b152c9b18ab480fb2efc03e8a59084a152c4f8841508d2165a20ac4150ac511a63f687f720ce1e9442887e8884b10945c0443383ca0d643f687ef107e41b483a8bff26121b9433085d50b5218443fd407d94ca10944f8807d171a10cc55e834d016247245b64433971a0dbc664407d886629644f88b81069e01f457c443393e229945c68aff0a9a0d3430540f9834203e407b8105247510962128bbe885b36a4894442593e210cc216842488cf14042868f68885b0e04216821d0a9a11768db845b8a022ab2216c54d085a115e2809364885b10b421844559b521fba219c9f1084a10cc5e044258a9610921fcc31507f11096212850124d64dc451a444f8a021fca219c433086a419c21bc7ed0b2d10d66668bb715b110ce2cb87ed0fde))) (q (q (ReplayFast.packedGroup 6 0x486c1c0821d049e0d7c1c68227067e485489d83b9068a047c3388001073607e41da864f02763d9c7928f5700aa09f41708fda873708748768c5f0c9e43ba19fc21d06be15d44bd864f03f2091216cc005019e04a41c0905f220e15641c081ab02b2314c07184f1035a486c10e835f071a156c0d4813b039e2bac327862701aa43b41da84410dba004c0258537068a151494784b10a0e15dc12441b3944229740d98a3080af08741af805685ab0e0410e835f068a193c641411f80e6047a094c00302520b26306870a84930874127822703f2317c6018f671e8a32cc7c541d183e625ea0adc1751e6d03de28d91a080eb3b8c07b8eae802b092432b8221272100160028075019e0d7c1cf860306d2089c00a921d0c7e054e2809102802b0e7c1c180ed19d2344c1bf8267002a054a03ac0cf06be00141cf83830666089c076815b00ea073482d86350aee054c674407582b6033c002835f073e0e0c1bf933301da089c0e8807502a70dfc1c68f671ef63b3c79281531eae38c471a8faf0002095c16c8ad682a7094c16a876302a5056e067800506be0e7c19981d102b644820e8c0cf000a0d7c1cf838301da33a20adc1cf1db901d62388b9d148e2c7c4448b5080e3285c8498a0c80c30734164405382b6014a002c0cf00c201d4283839b09fa033c28384e50632314c674820b000a146c29384cb0002074431a921d08be18fc8c8807108e226548814071a25a3eaa002c0cf1a2633a401f85070122005c0389121040a082c002847f07360c641af84e303a218d490e824522aa45d419f845888473d9c7cd8f5720463eba04cc35f0ab2314c7a981ab02b2374c0c2813a80eb0184067839b06be02642ad85130c060d7c272831b0632089c6298ce9010e07fc0468205084610a403a82670c6a48740e38245027a18fc19c9349028a38a488183771461099e2378a4f028315ec5ab40999ba603b48f785591ea635dc0c289f719f101d67b38ecf1eae3d147cd87f91f15018603a847f019e1c0c1cd831b06320d7c0a08603013203b46898bd700c218d490e8e151f06359c8ba918126c10186674820503fe180c1f782670c9e01842378b2925662eb2030cf671d9e3eac7ab8f451f5e01842d38800828301d4067839b09fa11fc381839b0636074467486350a7e45b4048801700da01c48aa84df028212ba03ac0cf0e060e6c03a4267811a08148b24075819e0c6c34c807507de180c04c80ed19d207fc133850109f23da203ac5010b6500568c4801500e913f66e980ed0ab23d4c6bb809119f113e607f8ed081330d7c2ac8c5303560564588808d040a13e404580990485099e7b38fb11f563d5c76785a3270d015e85980570489059600e800f23de0cda03ad1b902c901ae03a806b042504760c6811c83a333a46898015210106a62978673068903e630081d0819f15b427e86bd01f2146431a8d110352099c06741a98a3206a4299856d8d7a276a299c4fd0d7a03e42ad85190c6a14cc0678dfd04cd14ce35e936f169214cc9b8451989fa1af42778fb4819f03b40678eda89fb13f407c855b0a2b146438444fd8d7a276c35e850115c2152c9b8856116921fb49b79067199a28f223bc25d21762fda067c0cf147910462fc865a87b70a6c11381cd0c0609fc7a88fc70ef6169c65141cb83963e621e8c3632105072e87481ca87674624065430f86c631ca028c3d10b860142133cf751a1e076c32c8fb50c8e192407f83db04ce3b6a0d4c55b01f237f431a853f08fe062c2ac81d50a6e10f465a83690ab21734045828f0352007c03b856c858b14045d14251a63a2d8208ac543022903e607c81e79b9a271a07cc0f904a20c3c1d982c5170a079c0318b74858b424c1cc883b058a2dd21d9c30f01f22dfc6e787450fde14cc2b086830a2a11da187cb1501f30944208846f076603e45278a21061e174452e806314ae13d42ca43b3876612fe61c84918e8a1e7c8d543b384a210442378b290c6a12fc3cf84910e8a2ccc1d992c0897f0d3470c936f1611124627a84908823164420880f9144110462a58410858b1c7c16243999c2a303482a425184a2276c1288581138e1fac3cf433b843a213a128c251067611c45b880f9148d0cee19d83990a9a12fc2b187ed0fde419c3a28ccd09fa0d4c0cb80a106ce14ac57044fd86762c5225fc54d0ac61fbc8368b1521262e121ccc33b04a228f219dc0f904a20e6419d8a20873313f452340cf819e2b82128c005031615641cc847f0b2215dc2388b1f0a7e18d42e68b710a6e10f4045830f0ba22e7484a84bf04a213942ca45d1a126481c41d81051b8517361e780bf08c50e662c88471163e2e5c5b884f5073116fe93f82468b234dbc2c845a58ab6144c2d245b3827a3bdc7d4847102f516be0828f748b4b04f44f085a11ded071e0e380b7003d1686097812d1391166e0bd8f028b3315343a745918b160c747bd458b86260c2c2c5416382c6056c00f458b86222c0a2c0d1ab138d15f6849898e891f144c7e042fd851a0bf221fc48f236a26d20e3c57d003d04c609881c684a31b6c2ac847f1fc2094434485370bde1ad401382d3087e1ffa2bec18523a115de238846f172115b623f855904a2138c272869f11890bce14982f2890b121433a4487803a121c9584551a63a2d2229ad31d16cd14ce27a8b7e8a5718cc84c4519839a) (ReplayFast.packedGroup 6 0xed48b591b507622ce203bc5010a96068c2b0405f83b2017c0028077038e152c01685630fda1fbc8369363107e4c7453c8a6b21260dfc5348315051a347c9b789f8838f071c4e0433193424b844eb42f9873a4dc454940b1934225544eb40778162017c00280c726de14041dc8e99015601da058c05f000a0be427285650fde1d141cd854d0162158c19887ee8773001406384e50aca1fbc74b874501560b9a1dad35d16cd0b869ae8a8c83670acc88683b480bf140401681d905c2017c0d98e39080228c20d9c5650fda20fc29a85650fde41b40d983830ab2314c7a981ab02b20ee417d802b07d30224089405f87d20fbc2b287ed20ce41ec3f4805f06fa440c46285d50fde41b43a2935d028e22dc06743efa6ba2b721f4c3790b32034c2b287ed22d61fbc8368745107e46d488185d50a6a4d740a388f7019d0b8628082e0877344348498a8085c315943f7906d005a4dbc1bf81d906320b8493582b3221a42741dac42f13f50b86170802c8687331c56842e18aca0c643f6837f073e0ca468f42559ece3ebc12a8f568567331c51441d98a0200b438182b305c211ac1a191190e06156c2a5837b0ac2440c3f687ef0c7e1d1432c865b0c66188c1da851301fa179c0ec80cd0fe618b450043b59ff207dc52343438a964dc456a8dd5180e2b12170c2b3005a0b84381855b22323f042898cf10aca1fbc3a287ed06860e6e3168a04868707dc7ba42e1805a0acc2b287ef0e8a1c0c1a18cf105c10d0e2ad848e86631d1417342b3805a1c0c159854b0a0215843f7874505c20dec881863f0c06196a159c70306c233c46768cc30c66140429186590cba18fc26685f90bfe440c325869b06d20acc6d642e78c5a26a2170c62d14e50b6627789da85ab0d4c1a141bb870e06ea02ec4b700b90a161bb828485930d9c29542a3800a130214cc31b0d310a5e1a68740852b0dbc337428582a21b1a141c3570afd04fe1b1813e84cb00144d34257899a1a6a09dc501083100b635e802c80df133c508402d827600b40378b75170a28f42cb81a386b630843f7413b96ea00b4237846b00de152c4ed8ae116e228f41be850102a61fcc2b0863f019a095c3f787450c5a2a5c3198f690546195a016c13b04ca068c2a58adf14220df488288950ac617543f687ef20ce1d14836819f0296051c0168ae91176033e35080ad985a4ba405680a70c1e184c104402d84ca068c56f8a110a96158c3f78745117618b42178a6d1586033c96780f3005a2b8a132c13b04ca152c2b187ed03ee3d9a13ec62d152d09960d18a3c8493087c1108440805b15342b187ef0e8a1fb483385c11d9602b418f8599033e051c01642439872286a0e3c99d038e26e2109c5650fda1fbc41f874503f24dc45a341f9a63a4baa0e3c54b094106a61b682751b3d068e037813b8a96105c2b1411fa6de2b4a037d36f00dd040604581aa81ab0d2c2db40918a02100203bd37113a501be3998b488087279c30b89a88033040472a4013841e084c0218090800b033c00c92ef019e006409d80cf0032496406780050032004c037835f043a18d41228c83034602fc381838101aa047c877807704ca36ec26e411f88fe062c2ac80e5068a0a5c08e8d7f08b1035628085a126e2272c6c789d680df0d7c0d180bf070215d408f897a8027033c00c800500264dbc12689988027033c00c9259019e006490d80cf000a00640e38703019a090c07180570c4e110432783b50ab20d7c037821d070206a41c6855b09e22bac0fc800f01aa43b436e801300960d1429b928f0a8a12c42728507139e0922121c07709ba0df422741c78aea18fc280910306ee274a037c00305924c2a00cc0cf000a01bc00c926b0a020a548da86a713a504c683682d480df033c0378cf1000a152c28085610fde41b44fa9093138d02664e09093136101de4cd857b13ad00669b780cf07060d7c1cf8005019e01bc2ac82830706062c1af86210356056428091030c7e02646bb8cb51ba618d410f824300ca08140fc807707de141c7b48f591d32006472e4077871a089c03b89cf084501be03780cf19ae01bc067800506be04c43198cc3038e16942c9827c8263033c037914907060014098428386ee0a62098c6990a02152c098856113961fb43f78ffd20da07dc0c2427d8c961952098c9c1137a04c44d841858afa266a037c0cf0e060d7c037831b039a417c9358333066209149228653050901be00280cf0a021c0c0c2854b0ac21fb441f838d044e156c34c82d913963dc47de806f0506144c351877d07de180c13e88071f8647e494c8f9525123d3216cd10320ea0dec4c64185819e1c0c002838320be1a640c2406fa36a01bc4e042d5a5ea122a14cc37b13650a564c6857b136509f60028e15030b168409e818484cf1ac414a418593963bfa002c0cf000a4bbc0c240a386be18cc05187fc830b033c002835f074a0e0c7ba80ed1e7101de1af8077230a06142c6829883d7180401141c7a17e1bc42a0936c823f087431c81eb018246ec0e34005819e001409d811f019e001431a90b3017e08741af82450702486c27890ef04ce45641328ec504fa2f6415a427da20e0e046dd81b284cf25ec0fd8ce8823f033c002811f02770c6490d41298aea25ec17382d4823f033c0028129070208741af921b05b2099c08f82b519c2076c1f490ec823f)) (q (ReplayFast.packedGroup 6 0x20fc836871d02a60c7c1bd81cb0e122ba45618ae50dca0d8c09886a50df2183417f93212465072e1c3835f263d054e2a585010ac21fb441f8c0725f62e049358b34819f1a948da40ad805a152c0568c4b0fda1fbc41f874520da30e40678db51422285c0e58070819f290453281cb144902b61be85cf019e14040a98c070ac2231464a85d50fde1a7c3508145028e052c3a2906d188602b41068b8c819f0df42e78563112a44143f687ef0d3e1754833874520da41ec61c8145028e052c35080ad041a24740678b8c83970c546d840ad9682238c05641c78f3a0f546cf402d8d7a00b40038b74837b30e458940b1952a2ddc2a581d880bf1ccc5a340438d7a28ea016c02d037a1c6c0588005018e010c003805f0b5e3a8a0dec0b1000e071a058c54b005a001c058871b000a017c22b8aaa81631c0c01680070162068c10d81bd039615ec5af41cb849e15ec12b8596837b15ec54541a38e6628ba058c7030346152c0de845a812330e44e240438a96010c0488005000e017c0588dd503d902c69af87ef0e8a4d8c12e4091805a001c38d8381048607f42a585630fda1fbc833883f0e8a072c0f18091236e44443698225016203145ac41cb800e00b438d80430702152c2b187ef0e8a1fb441f9067048607f46ea81cb236e1b4c11280b104ba30e40628b2a84af23cc21942438e36068c0fec381043a4d7c3f691b7037a078a021c54b008607f4002800700be4dbc0f6d3630123024454541a3849e07b202fc1a300bd07f6016871b008507b65d68a4f12862aac21985968087152c38185630fda1fbc836804283c7024451741cb885e287a0dec54b0756355403bcc07143d010e003802d175a06f452790931c3a0c5459440078d7a078c0e5800700ee11bc00282d92232010a03bc46f00ed072e0fe81e3000a07b40169107039507f60f181ed03f9084e61c899e83fb00142a585630fde1d1431681fd0a020be20fec091134107b69b7800683c7001c2ac85670059072e280821283671924711413b827a3a0207ec385229502c638181ed01f9008e6508ea3015e262a003c2c5000e001401687ef0e8a41b40588853004604762a5846f220e14040d9926b26e205c2058c54d01620dbc1a6813a8163001c05887ed20ce153488887ef0e8a0014016811d25d503d623782e681631fb40038005018e00b41c091b706560e7c833883f0da609842a69111220e001412680b103fe03d20c9c649082105c64fe84a11471037e06d80df003d03e63a28a451a5a090a011d28506260e6a003c257004603e4011800704ae153462587ef0e8a14042bd92eb0626072a011c02d0ab6095c079802304ae001c0b8854b18961fb43f787f7107e1d143d284172356090a0b8c02d04ae001c0f18263059202e405086330a9a07f40ed92cf07b2099c62587ed0fde419c3a2907b02e2064a133cf811eee11347bd41fd805a18cc06186e10a9a089c079824f0b163e047b0827f0ef6203c22d822720ce20fc369907503fa18149578f7e84c700b42ad87091f0e165c3f6821d20ce20fc8db907b0da605d41318e650406196a0f1c02d000e095c18e82ff0ab603cc011839b05fe14040e540238a2a008a0e5c54d26ba15843f787f70e8a1e942c792ea80473dd414d824f044e08740e6836307b609fc1eb8f511806072c3bd4007805a095c22081e30046001c07cc54b0736099c18992848047156c38480230a9603e4133c7450fde312a07ccc8b2509008e1c281e9237a2bac13380f90c8e008a0f1c2ff03c6001c1cdc5010a9615843f787450b2a4a120f1c55b0e12078c280854b0ac21fbc3a2839a83c73dd41c282cf01e6093c11381e906762bac13f8f5f01be1de40778c2503c63e9c2e990e10c063f1a220c501005a15342b0811d8fda02ce41f906703d21b4a003c6db070a08741b382c9000e02e405980df003e047402944378402196a216cc07145110a66c98c990c1a18dc0018c9f19c200ac06f86ba851715346034257805a095c145854b05c2312c3f787450c5a108c50585010e064dc46ea89fc884730e431689fa85c3152c1c0821d18961fb43f7883f0e8a30e4170841720ca106498e8a38883318cc64c4417a63a2862170d107075628a2145c02d04ae086c2a68381086e419c8db828b22220cac62587ef0e8a30e43168a7b15261c0c18d9230851700b410d854d1c3a0c5462587ef0e8a30e43168a80843715341c0821d08b9029e959832306b62554280854d0b2e4d743f687ef0e8a41b4616819524324ba4053844b024e19e430791410f2a11f410d828b06fa1e4212bc02d085a14044aa92b3150249ac1708a04807f043c088803f0191028e3818361198618cc67882450b8a0ae412b80a2881f053418584b88803022410843ef8e964d6a1dcc37b1a710996199892c84bb30e453f41d984ba42ec062405f84ca14044f6854b0ac2301c3f789c50e8a336402f41a38a02152c94d92b30ac2103c4e2405f818a27a2016c1a300be00b40ec911926de1ccc5af41d9975a1c0c0e3c54b149e15ec5ab8dd5180e2ca20d1c05f15de017c0d1936f037b1ccc5ab41a3805a017c527837b0a0215ec2cb91b5192a2d5c3f7869f028a41b410690931651010e4fa804306b206f203bc0051351017e0d1805f03b201dc57e41a380be0764016807703464dbc3998b668347152c52e8501180e) (q (ReplayFast.packedGroup 6 0x485c0c741e18236086a0d3c387054a069c12e810e833307dc0cc418f97060d3413180d586e20d3406a8acf142a46ac096879d03c2419c0c740d5966e0d3455b80d504ea1e743cf90670426028452d93530fd1098e1b883930f3a20fc97d936f177d0986608846284b30c0c12c425d82ae046a12cc3111619095e062862d1761090e7b886e91ed908f61908722847305341858520845f13cc2624225860e0a1c106837106960a9c270879d04561e42106c36b06960e3c3cf812d050e083210dc46308ca0f3c21e801e84271d1414e8190841b1e143a2819105520aac11c822f047907f61898c0a83f31adc5b580008267465c3ed813283ef02bc54d41ed88f6139c1df41b5836a06dc3c841e5860a0d520f1c18325f500ae015924f022506f612c879c8203156408041a3863220aa0c2ce3b21fe19720b8c3710c79054e63e9324827f43848c2924682630dc46f3412984ea0db42de40b1828a00f2053c169025101de03b8c38812313b41bb86af1189017e0b48ee880871af4021405786f646d43cc86ab0d5a01c2021c023008604c4048802d014e0d9436d93290fda1fbc41f874500ae017c97d8db5051a0c7c56f8837032a02c40928693062e4c4a02bc02d0ab613b402b40a78122156c99487ed0fde20fc83680a70e122df437c92e90c7e1eca053d3290fde1fb441f906d0e8a2f7c35292fb1b6a0c7c0ca8125014e2d7c1d58af4814f486433b82c707e5024604893290fde1d1488c81bc81234ca43f687ef107e1d148368c3916622f7c6da86f906b618fc5898c39032e2cc45838ac701424ba430690b304ba4d6c05380908263010c011802d16f200b4011854b0a024dc4603856116b62cb43f7828d062a0d745fd9119176901de096831109d1010e09f813109da00b42a580230ab601dc02180578e06015a09fc1310046010c09f80ad034504fe011854b00ee0d7409f8cd4808702b4021413f851a4ca43f7855b0e120d7418a8bfb015a295203bd3290fda419c0a18076826300b42a5802316f200b40118a5106fa14049b88c07118a32545ad83b1165904763a1811d0e8d04a62c5831d1e4104763ec827081eb0c5c40940218ab6008204cc791024e01c638a842680df1b6c908813f0a4637d2011c6bd0045015e3e8841c8047015c016806f00460044276854b0ac21fb43f7883f0e8a061431689a280af00b403780230022152c276855b0ac21fb441f8bdf0fde1d146fe8057030a062c27689cd18720e1c35289c320fe10fa02bc54b002213b42b087ef0e8a1fb441f80ad030a264a011c06f00ae008c03884ed0a9615843f7874501ea01c401180990a9613b42b087ef0e8a13b42a5855f0c5a267c08e8cd9135504763eb874509da11ec09785c126f6112424b405780de008c03884ed0a9615843f7805708de1d14621862d135d015e03780710a9613b42b087ed107e2f7c01180570133152c27680990ac1015e2b087ef0e8a0cc46658213192e26ba011c023070624b402b807109da152c2b087ef08de310c4fa40998fda20fc3f787450309015e038802d00b6008c1c1835f074a0e7c4968071031649ac04c821d0252015c3178cf705d102662a584ed0aba1fbc83687ed107e02641ce8db5068502666da809880e300b409840238a9600b409884ed015a15843f687ef107e1d148368153018e214c011846f17be152c3818171023a01c20a9c02d02a604c20c2c7b5063e4bea0a9c54b09da15843f6883f17be1fbc3a280ad02a62644055839d0b8228e46788a3282a7152c2b087ef20da0dfc935892d030a11bc1ce82b2826327c426382a30951029e2e4873702fa0cac175915080e30dfc935892d1b6a01c2037c06f005a029c098854b0a0215843f787450c5a30e43f6883f01c20e240c5815303c607e437c863f26b1078e74490d0839733840604153962e2a649b881db06c608748688b4d07d60302098c0a700de03e42e480e1005a04c40a9805b8d6e016a0a9d3290fda20fc35286f9000218fc178826c8263159c2a3802d0a02301c2b087ef0e8a18b40989065150503e6070915d067e486a053c06f005a152c05385010ac21fb43f78745187218b43a2855b1bfa14040a9805d015a28ac50d9285070a087409f841901f1054e5208a9926e20792053c0a726521fbc3a2862d0fda20fc0568bdf02a627f4211828d06ba0c546ea8bfb0e06282a0a9c35f1b520b82053c02d220e029a098cc390c5a14045419371062a2a3a053c54b049e04c428085610fde1d143168a07014e2af2098c3810a96087409885010ac24dc43f691b7146904c61af854b0756312c3f687ef1aaa36a421640ad86fa173a037c0ad005a01bc2a585010ac21fb43f7883f0e8a18b461c9119026236d497d8a6d15860c7c3198dd71d962b8a098d119170101be2a5806f0a02301c2b087ed107e14049b881310ab62d3456c8a3503962c2a037c54b0a0215843f787450c5a152c28085610fda20fc6038153053e1a946da806f075e28320a9c55b02a6281c5418a751532072e66c81f70e0612ea0a9c55b0c66054c5208ae5162e07dc6eb846682a71c0c6788dd50a1a2cec09e8d9c815b00b405686b70a024dc402d8b6282630a7c6da8a0e815b00b405685010a96301c2b087ed0fde20fc3a2862d156a36d453c8a69192e29b2056c02d015a156c2a58501180e15843f687ef0fe2) (ReplayFast.packedGroup 6 0x4e0a07bc0f71709045e54380c51695033e29f874520da2fcc616921925d2049405086770c1a119429680ce81ef0c8c5bf40cf8a7e11a425940cb8236044a030c30b2635015e03086bd00ae152c0219119075a14042b087ed0fde20fc3a28b7f0aa236d406580c526de2ad202bc0430d7a01842ad8e390e1203dc5c28501152e1ccc02b8b4926de2e0203ec7331519018602186bd0a9601841d489db0a024d948da8a970d4a0a8a030c4430ab6018427682a300fa033c08b89f509ee13fc4f7839913bd045e10c835706f6152c9ad80a904ee0fbc3a18749050606dc41f87730dfa12ac11d85d50cce19042d68425101a18643608c3c819f2ae427b84ff022e2aca030c37b0a96440c8da85610c82190c3f7874520da033c151806110c227d44d4835b00ce11dc6168bf30dc6185405281270cc2109c21a878108724502030c54b0ac21fbc836874526ca01841ad86e30cc206562a585610fde41b4881835b00ce1b8c24984b4822f0e64550405786f608641ab8a71220646d403387ed0fde1fdc32086af0c2a1e443a2849300ae045c0ca417389d6033a011c023166104060e6819c81ef0d8c31a903725be197411091b081e3037417d811b079503be0ab828e819718cc05e8dec814f4ca43f6883f1081028e2a5885480c34d6c55c40398ab614042888fc0804f181424f40258d021b5484f8826802b0e1c0dc400380060ea400180a70c7602f46f680a70006171c10f822106660ce405e863b048e01841b390990a86425490b925b1b7211948b6852d01463574013825f094617ec01c8025002a0f8407d831d04b9028e9b6927f0c96180c90e4061814e000c028c36725be087c05e863b2132044c087808501e100e60c586d9004a087c045402582460bec0d74003814e028c0e68003019618cc1eb8ded136e087c05c810103f1000e05180a706ce1b6c0018025043a41941c08428804b000c07b80a6800707c486280a303e2000c05382c9259e028403081fc800707c405190c5004a1f440fe80a7014607c40018ded014243140304003814e028c0f8802503f20e2c3e88ec3218a073414d82270db618340018f751f0e3d4402886ed055e0aec36c8f030072070c3ac875f01de1ebc0b98f2f23120f647cc81c51f8e082c100864d1cca3d7c32f8fd0838b1e9c7e08249099105ce0a6816f02e62d3c5b4834d1b2901463e890c5039a0d9c02882cb0672422c05080618af6084a028c12507663cbc0a68d29169d00960f890c5014e028c0e6829b004a18cc96783d71bda08840508213029a01840e29117009a17ec5a28050838b18cc11386e105760ecc7958f291e3a16c40e2875d1022186c3028e28804b07341b38a43146e348401284990bfa1e7c53080a10e8a1a4c8459053067238b2109d10f169d014605380a3039a0844085808f00a2144c109406186ce01841d98f20819718cc06583d683e3029c051821b0197088419992cf0c6637b40e6831701720c3c69f80cb009a07c407a421b8146029c31983d683fb290c530819986e21262051c199220e029c0cc81fd19e244640518acf161a2cf4513837b061613ec097814d0aa612e2051c703014e330c6788669027a0964053812d16ca1a9c0518f0c83fb029c0cc837f0e0645220d4c00b027106665c184bf166d03de38183a70147099405140a781ee0ea45c180f7014e0dc43188dd7062612645dd40f781ee2ada09fc371095903de05380f719b2095c3a19067027e2edc07b911914b504fe05380f70e0637545b240f7970603dc8628371035103de07b8371033204fc07082d306e20d2c18983930f3a1e7c41f874525f618b45d9419984ea0dc41898bdb26de06620d4cc0b175506666058bb281ef03dc5c1418f86fa1a9417140f781ee4314690826306960e4c2bd879f24ae294a07bc0f706e204fc189821a827f07f457940f7814e0dc41a5829b0dc2086413a80f7091a1f446eb860d0c9e194c0d482431ede3dac3ce879f0c8619042d187910926199421288210d0d03de0d4879f0e8a095a06acd830b1d02ee2488dce814f029c88c80bb1412063c548878f150902ee05d80a707520d84381911901aa1504379867701ee289c88e8b2e81ef0b543c1878920ce1c7c5db862d14a503561d4911901aa289c59e83570471035612b87430e8e419c3c38bb705aa1a0c53040bb831e2d92053c18f014e2a6c548836b078a2a12053cb3701aa04b40c78b4f014e0c7407b8ae70e3602ea07bc6a706ee04b4143830306a208641dc87910f1a1d0c3c1881b05ca066416a8b8b028a2dec33b855903560c9c6a640bb969e1a9c1bb828706061adc5c58fef050a02ec3c640d5831e08945b240bb86a21e1499f872e814f063c862831d222a063c05390c5063a03547b082610a8211fc114822b00c618c47c08237046a3a4479f80bb1822077422280f7096631142c3858321aa1ad409f84e2845734841a88263050e1e441f14229845608b41148e911f021eb479f426398162d72130c13d025a3bc206ac18f218a035212ecb6b200d029e53180a6831f205c0c741f781c20a942e4884f02ae088c00f80890221063e5c1834d031e07a490b81f701c205f4169863f09aa425a0fbc18f03d20d3490b821b03ee18c41b8834d0842282427080a104c21d5a10dc1e906e20d342108a091816294a109cb9f24e507de2108a26831f))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7203ec32925e1016607081a6807300e4276854900fa15843f7906d000a010c25b84430ab6033c23b835b24324ba407e867d00b101f642b8039000a01f408f80ad145101f642b8039000a029c0568a1a8073215c01a80e109da152403e804310ae00d400280e10072047c0d3805d161d00e6053804310ae00d401c800501c22c6c53e863126520d5c3f687ef107e1d1437c81970c7e028405a817c807303841c4821d017a067401c826880db037490f806d0221045e29f81e0822b14045cf402186c20082086c057159d001e14d800682030634243404d8a9a01342b040fd8542288a07accd30021034e05789a081a3001458a40b58cae080c086409f84fa2dd2037c5ef23f5017e9b7801080a3060c95d40218e0648c200dc0e102210016021801b06c60a6c003821d0042156c96f8635054600141e8909920b6320c02f806f0e120142037c1db043a0e0483283ab1b260ad415c82ad0d6e0f0429886750181017e10e863520b60d8c6a683df00de0ae4160850d00bd01460288d0f01f9025688188c50fe609cc64a401b8036010a02cc5610fda419c3f7837d220623143f4907b092618142ea86ab097a10d48a080950871006e280801b01a2165c3f6837d118a1a84351869f192a051c0a287ef2206027c2ad86e10e12442c2bd84430536001c07b829101a60e1417e81f500b23f343028195053602d400340d3a0da1d145438071185a08c497440d1803615ec068884d0035034604f80d1075a2e12068c01b06fa153404f829b000e070c3188561192a440c46287ef028a18fc34f87450bae045c15f81148037006c04f854b0ac21fbc3a286e10042156c885870913fe0d640338da11ee9006e04f802100360eb435e8a448037152c2b087ef0e8a1af400d40b58a9a15843f6883f17fe1a843f7906d26ba0d6498480670cfa1844068409f8a020a6c0038381013e034c05a40718baa01c2069c54d0ac21fb441f8bff20ea1754833907b028e46dc10b837d0fde4d74038c6a120da0d6c974921909261e442d4860500e1034641f906706fa46dc83d907517fe085c0a385d5092601c43c840b58a0249ac2a585610fda20fc010931d1461027e935809f075214041da409f87520084280937101a5016e11180db087a02d404f404d8dd61fba01cc1fb021900b686f91fa804300b425b829b000e013401c80210086014407783c90a7e0e2402d868d09020a44259813705be039407d82f123c9028e1c4818b043a076c1b181cb1095016e0c98059076e0af2026c04d0085014625b805a809b01342ad8051075a1c22026c29b000e03440718389009a07a418b80f501f6028c9b3802e809b00b414d80070a0207542a4804d0ac1034614d80070712156c028870906ca3534348868b018209bc0d983408147074c87a856880fb158408782db0fdd00b6016805185364964003404d8fde1d143f6883f04a2031403e402d80860a6c003802d00a203841c48b6f02be056408d804d021a022419b40518d7a2e02026c22323a100b600885010ab60a6c003802d009a13c42ac838903561c247e084d11f4e014429f8137079e141c8638f990cee152c051932f0ac1028e7da83f1173901469b7854b0ac21fb441f853508ee0942026c29b000e15641c4907101c606b42788501005a0d946a6829b000e1a4434580c10bae01342e5855b075a18c4370800f0886093c0288fb91f7618140518619101a205432240a38b5616b47c690f11e8d01467698512800f001c0b98056803727fc0628a3e800f001c01a805700a2152c08f80a30036010a051c11f14ca028c021401b8886006a051c47714be156c28080cf2251001e0518443000d028e02b805101a200b41d4801b8a020de42a681010ac24d743f687ef20da006c47b80a3243232ec8da86610c82190c0ca41018a9a15849ae87ed00362d9a051c359014503460288057006a0342069d26b14710346280802d07522974068837b236a32ec35186a10c820652068c54b0ac21fbc8368745261219dc9b882b7146101460288042814708641bc854d0ac232549b888c52206019c3f686a30d42190430a8791084e046438a405180a2213405140518146015c01a805100ae0de40ec85010fe60344066890081a30de42a687f30ac2325406880d30fda1fbc0a38b8512222a5c41f874520da30b45f992e917fe4c2401985a90c221a8c350820880a315341d68b7f09ea158408087ef0e8a01440628a9683b31404080d23913b5028e02b803514b228f428081d902020db45028275014507661b68005247a028a0e1ca9d03b22e2208fc3a90085015e564803500ae140402183a9023e15349ae85610fda1fbc833883f0e8a41b400d8add116e1fa483d907517fe30b45f9921925d2024c0a581470c0a1a8435180330cfa082208fc50106ba285c2a587330ac2102c5074057806a2b844268a12806b015c2ad8035223238e456880430a9611dc56585010e66158456087ef26de033a01ac0570d7a2b0c021811f15ca152c99487ef0fae070c57483650c6200d41d686771a022b8a0e1cae526521fbc2ad8477019e2b8a08fc50126e2047a0dccdd50d6e4112045c58d1a49015e02b808b02e62cd2045c1b903860e0c2ac802d18a606ac7a980d902b2022c0e2c11b07d1070e02b86bd162906e60dc8173054506e602b89c70a96115c54041b79ba6) (ReplayFast.packedGroup 6 0x6c206ec0c71d1e02be05580af032d036e2ac80dd1c1503260648703030503260c18cd7016e0324661867702be45740f080d1a1620b52064c15f033a04641ab8003075202bc0638361050e0c0c09681910e8e1e1c15586770de6150409d40c180ce010a05bc57b02bd01fe07d82f3003d016e05590b480970ddc12481df0321007609680a91dde42b4747401380260ca48ca401383d20c6410f838500960bd4039921b24d60e9c8ca832b04d619440b18013041e0fb400e80e3182231940b3404b86322faa024c1fd106a07ca016d035207a0fec815400587020e9419492bf043e0a0c28b804b000a14ec1fa933104c214940b484610246046a002c04b07020e941958005011e20b4088802d270900160258381074a087c28b828306562fb41d392ef257e093c079838d04d2036c02d8113019200a48c4804900fe0804872826b0c9a03443e180b7145a098c7918e49000a3c9205bc4a704c602dc2d6812d0181034611c859a818307243ae877d05023c7c0b78e52816f3d1472883fd1e8501fe089826901b603240248401254209fa02dc381074e0e94195821f04d2012c28b828306524afc079807f040a082c04481ff0216037c135929700b61f0c0b4930080b70e041d2832b04d615cc2728329074e0bfc5f69345049e0e3434c850f269205148e68271016e1034060859f00b604b4097819f1445016e119828100b61dec87480d084673c1c78283fb1e11016e14082330ef23a0c8a38e8680970e041d2821f0a2e0a0c19492ef00b64afc047882d0222044c0b480db0096007c06481230a4a0fd202dc381074a087c28b828306524afc12c828b00b614ec1fa801f2662149493d428b84b2087c1c08283074a0cac19483a7257e0f4c3e181692602037c134425981120962142c14f02a228c2141c381074a0cac1d3828304d309a40ff8110850715cc1c08bed027a1294285838117da04f43e183a5065600b410f92bf0f8605a47978fa71f6a3e641f88a2c84ff10dc135427d827a127495e42738b0e4e4a0e8c1d3221a074210fd0a7063207a410f926b07020e7c90d91d30656213c99a80db02c717a4328820f005e07740b191d4843f0c6410f4271890a12240b3421f870a454419481e905e908560dd81d312aa0742057c0a9015e087a108c3cd009f18a4027906e83d7084410a82ed0f9105de2fd81ea817f1a6409e80be82eb05dc79a900102ea39d20bbc2711e6205dc733427182f20604725426f838607640fd84d903f909b61b8837b0241099e08682790385072e09781ca80770d2c01d8392837b33441a781bc84cb3ccc73481772005098e7948e5f02de3bea056c0ad21d5098628f922080c313ec030425f86224892125c34d0495054e1b88152804b0c44012425d81f6459c00f425ba05e41141ff904881371a9404d42598096044a11ece3b0b7d01861858060836706b400181b2804b1a94279802480c31a9c1bb867f00c2362c11e8824833f154c1be86e7033d0926096912f0491095e38392c684a31434117823509290926143812d2359090e3848699046a3f5211dc313000d08e67d38e6507ee3e62002c4090471000e002800282ff00140bf4239800a11e211ac0050af108b600290c48457001467e4229800a4302112c005160108860028baa843f00144f5421d800a2b6a10dc0051619084e0028b5483fb00145a741fb800a2e1a0fcc005179107d60028bbe83e700145c541f1800a2f2a0f3c005146d07860028a2683b7001452141d9800a2e3a0eac00516e5074e0028a8483a3001459741cb800a2cf20e1c005163106ee0028b42836700144d641b1800a2a420d6c005157d06760028ab6832f00145584195800a2a6a0c9c005157506360028474830700145e1417d800a25b20b9c0051775057e0028b64826f001457d4121800a2b9a08fc00514b504660028b3681fb001453340ed800a2e6a072c005154d02c61be8553080a210c3a88bff033e1a7c05840d19d0a448a05bc17b016d02fe4e580be819f038c0dd40bf8b423c6205bce811dde3bac77a87311df102b62859288812b13ec2074091869a47fc766407185ce279a00ccf6100323a42033c005024101660768d1280a700140fc404d8aa631ea021c00513e500e676486e2804700145b540079706001600280071b9a008c0218039009a1c6c02c8733161501366e68a2106fa0244011804300e202b41cc800706b6373458f84ff0e66019c0268b090c1a0494029809503e6045a056c54b00e211dc6e68b328123008c01c8dcd166901c602180710752373459c40718d7a02fa011c54b03ce115c0118dcd1501008e06780b71b9a033c00391070546008c05680910c6a28a45878c8300e1033e35e8dcd01a102fe6e68b14816f0a8c276800705460d7c22a8a7080e3062c1c2821d06be42cc1a280bf016e0a4c07281d1003d015e18c90f8800f152c0034035862234f2003c007180e00d2003c057000e28840678057000e01c4514811f0d7a286a038c05700e212fc51e407181fa015e038828b00ad01c62a6800700860de408c835b015a11dc09b828b166a0e6458f84ff009a440c2b0935d236a1fcc09387ed0fde096c03841378a9a001c6038b328233153400380430232301c59c4119909a15341d48c07162903f602183a914b9033e2a5832e817b17540d840b586020d2483140a78706)) (q (ReplayFast.packedGroup 6 0xdc40c190db02fe04620bdc12d01c900b6016818282cf4bd432e40df864e475a048c09101e6059a048c0e5025a037c048803482e30884021800701ca0c340b8800682f303a4073416781ba010a0a9c3130065024607980c10dc20434048827703a606c4340828725ed03f60f681fa804306b413b82250042093407e4111a3be0f9c08841159f6a3e640a4811502a63f1a0adc03d0f39055614f800c827b42b46ae813c81471424051415387ca3e9a07ad36f01e9052e2a786a502a5013e236804e8293101c027413b87fa013a091c3fb009d04561f8804e80ff0e1c03f4113870e0972084d28d0479033e06785f0817302e41f440e181c24a42080d17f000503e620180e081d703ac0014017802e06a2076c0ed04c90206040804e81130c4c4ec40858112021400f40ed81da06040ad40ed9cee05e472640e18006030206fc31901ca02bc07980c725590356072812d015e03cc06380670275030e3818ea280f7004c427407584ee0422024c6a513e100fe61c812d0e7900b69598118804701d407f81051cfd006e95f80030e36012410f80230d6e01ec016801b011e143408a831b053208d4820402d81c2044403d82ff257e012410f80350e36038435b802301f20e2483885250b9211cc653802d007e3e0c1e484e501863592016c04f25521444105802c80f74afc024821f0e36038435b8023071241c42e4839f074e0cac39b807b0ca20444047804f0a2200b6281802c8093035438d92bf03ee00d41c480e120e2151c0248371078a0f7410d40498092070a06ac0e102221c6c2e492bf0006023c0fb804f25520354948820b0a22008c35b825a81ab1c241168023201102760c58537013a06ba049c3bd009d01e6281804f81aa2dc4076804f0a72231c049404f81da024c2ab804f01be2fdc03c850f262e040203cc0df009e2fdc076809300f204065c9862d065a2a8a03cc09301da4dbc5a890290aae4c5c269807881bf03b40498375009e2e84062832d155102c6096825e8127013c61c8b1f0126037c058804f0af62d441bf831507f242745d080c51551037e07687051baa0ac40894093809e024c5268bf7149230e450e80b181da1c1c3e181488127013c0768705012628743e88a49018a4b8c50040939872013e076804f012602c41ba8a1d01da024c0588375127a19dc38287470fb21f445248d010562292a058c04f163e1d0c41f874517fe0eec091409381da1c1c07681010f86024c027810101be02c450e81499baa059a058c04f0e86419c3a280ed028602c40c38b228203024c027874501be0c8c52481871641037e049804f0e8a2c9c0c38a4c812703b42ab80df0ae215cc29c809281bf1c1c076409381da40a4287936f09a601e45a8404f9bc6013c14d809302f604f440b86990ede3bfa049c04f01da1c1c06f80ed0a721c1c3a3873f0e86419c09683110126155c81482dd0add024e52680ed0e0e050c3e18ba4809f378c5a8828706a60a6c3a3878701da0c140d2804f02f6024c5d0404f9bc62d44076870705361d1c3c3873f0e861e2c29c8155025a0b541e38677127a2e942aa85050c5211fc837804f042216e426b84db027216140a581490201055638383a908361f0c52681551749061e2bd83bb16a105fe18b82c282df16d400840d5869a061c0bf855302de03b438092e306e20a7c18980d5212e302c31f8b950c6219620c3c16f056203b20bfc16f01da1c0497180eb0a7a28041a5811b2662292a0b7c0ed02de0dc40bf816d095a2e820bfc16f06e20c4c92180ed02da2e5a0b7c5b51731059e5a981690d6e28b479d414b82ce411c0a5904c82cf059c35f86cb2089059e82486c1207d052e3629042828f1c1c3e1403d8aa60df4833883f20f61bf498c81450d3e00f400840d5853e2a92049c7b7127900ce1a7837107261e7441f90750aa6419c63d82950f3e41b43a28bf325d2486461685a90cf200cc06a814b028e024c35186050411058e09681ca82471a9c5a8411b8a9e1a94189815280770dc401d411396a60fca086c10d25660892073c04301c7038c072c0670231038e959803481bf0d841d040c38cee20a2051c7011955026601a80c1045a0264051826d039a001c1ad80e70721026601a80990dc21c24116815f01860ddc003869f07224c143ce860d107e104c37d4099806a030c3708709045a0a6c7ff80c906e20e443ce879f036a41b490c92e90b52198435381b110c618443518d2904620262064c6a703f9030e1a78359032902d61a9834d03850246048827703620c140e940af81e602ba048c21d060a043201ac183006a012e0018042806b012c0c180c900ce030c08c80df006a06c40548186806b037c05a87a10e7e1e7c3a2836b061a000c106824b025a02446ef80a10326065c3188d5d006a038a06fc0670006065400e81c28187037c033811900ce0c34846404b8306032405b804b01be09e408980e503ce030c10e411380ce078413380c38236030a072c36b0c660d9c08981c101c9046e0e784f100a5044e1b58633048e028427040df8c660d9c03381fd03860d4c0968303050e037c090837301ca07041228247042e02847a440e5850e0c0c1a9876d124a092206fc0c3038207ba025c06701be03941438113032a0d44054812d0095044e13d819c81cb070c13d81d281c707540bf8213041a039206fc1fd04f6) (ReplayFast.packedGroup 6 0xa012c701000500862ab8002803f1c1c001401d8ae6000a00cc5710005005e2b58002801714f400140078a76000e001811f016e005c003926b0016012c0164017871a08ec00b834f06e2000c00c8393019a1e74833804d023d00660058043021e028411d85e2802f002c02581828007005c71c80190016010c00d826d05fe005c001803501c202641ad801f040e180c00e8843109220fc8ed87a507aa0e4c0ca401d803e17d40058043000600d41ad80170132006c136801d0c1a196431f8021072617f43cf823723b606c403c86a7012d008606486fa803f002c021801b04da000c01a865b0cba18fc30692e911e220cc064907c803b002c021801b04da000c01a88f1000d006600b82d10016012c02a40178016010c0018035002e0d6c036801b00960434029815f014e314c0ac80d905f6021406580b9042a03448ec8219024d005e00b800b0006010c00d822b006a436c08c40178016010c00180350036012c08681fd03ca070a005c01f01ca002c00b80e3102e03a418c92b30041005e00580f302f2019c072800b01e6037400e83a9256606b2005c06700160094079817b003204e489d802501e605ec00b80670016006418e80e51a260284856833b04da1384003401981e600640408e4127063bbc75e80ff1de900660798ef5005239040438eef020a03fc74091591d79002e0bd80190016023477a8e410053041c777400b81e6017c2468017003200a4005817b01023904102820b210201147758ef91dde3a0477985a700b64a9a00cc041008e33e200bc17b04763bc400b80470082006200bc06701e6009411d817b1de2005c05a91811e42380401780310022053c08d81da806303cc02f806302e100be07980810b75009600180350dc2019c18e8054803f03cc00180e6802b1a0c7fb4013802a010c383835b003e004c01786a70616362c01287c314ad00960128042805f010c3838991004b0e0c3e18bed017d004e02187070026012435b802513220cb406380d31d7500964f8854f0d6e0124021870700a205444d48f3b065a05a200fc0430e0e010c2bd8323053e00bc4ea40158346010a009c013132e00542bd89d0802b00544e2801f24d6276200fc38d0112004c4cb834d071a010c6ed879d0f3e00f43a28ecb13d1005600a89d9003e02ec4f4401f8086004c4cb8015003e276200ac013132e1e3c4e8837f256600544f64013806e27449b789f100262714021803113b20dd401289ec806f004c4e28303050e00c44ec812d00860dd491189ec802700c44ec804324d627441ae837513da0d6c609902900e6051403089e9002614e425b803902d619dc2418135020612bc05684b280630e340b7936f13a200dc01889c4806f0dc401b89ed095a03e44f44037871a1b8404489ed06e20d340218d2909320a5c09289e90cee41bc0a5800c80630dac1e2402f8f8627c2011cd592051007e0ad91aa802b0d849a180428027051c4f84009815602a4555400380120c64001801303d201ec9ac805701be088c0ae81570742007c328802e8007008c00480030086024401180090632005400180c1008602cc1d4810d0062019401b80e480cb180c6b383c9027a195c296843b1aca022c325403782f60f8404080370622062201bc0ed0e7500c629f838708fe058416981651ba604e482a81b700620cf436e86df00ca0bdc0bb81ea80630b4c0b08559070e062c29b809d0876035400f86b102ee01aa00ac00901d2000c021801501ca0d4c01880af256608a2018c0150012000c02180e502f606443a6883d0046424c40b81ac804703a400440158006010c07283110012000c1ab860d008602a400a87490ee608fc0bd80c101ca089c18c80312192002400180430046030c08640238632004c0114031844e007200ac17b06490026001936f002216d40034003a6de006c00a826d00061c240018031001207ca018c23b000616d497d803103b2210c2fa906d02cd005618c800301664dbc935801b021a0e1c84e80f501fa069c06c839f068e0a9403e82730226005407d807f03ba149c394808f07c2144401b810b1fca1834372883301db20fc090403782ea03c4076813b006e39aa089c00f038901f60d380d9054a01f40898157038903f6090884320da03f2090c37b09aa1bf435281f481fb424c0e840f58006060a06ad357022502ce06a80b30dc24dbc12840d5816649ac9b786e10e1208bc20e40b38166010c07580d503b204fc0fc40d58166010c075936f24d60942059c0f300be02cc06a80e903590356079805f075203a406a40b3815203cc02f926b070e4dbc49681f103f204cc0dd405f8086039407a8121016603f402f40f5824203d40594121806a437401a86e1018209ba059c04300ce090c021823b0dc200d405a816319f6070c0fd81db1b9e154c3a190670166365c09041278d0206ca08bc8f108a617f2047c08f21f503c679a8f370276393a077c6b701360002062c0c50aae4c5c1c382a50356143c0ab8116818b155c1c388230356055c07840a5830a3e6202ac23b1c0100260c0834d059e05f40c1819d06e2332402181870536064c00d813704ea08641ca87770a5225540e3879f0c1a08843c887450cca03145f98c2d02e604ac09380a501de045c38a80550011064e1b88cc90086047c0e39067009a033408780a110c5061e86e81188303))) (q (q (ReplayFast.packedGroup 5 0x945c292b301ee2c5401b8b81005201740108b49006a0e1c146817f062e26fc0d58a9712aa2dd401789db0226008a017c387008603340bf8a97062e020403a8c3d15c219dc166805e805300a44b28b811782054c52c402980520a7c51e402986260a7c0a5834f14b9005e5de8037178100560108101003616d457c8bc104ea00540948ba8802b00840808bc106e203bc036860d0a51004e02d8015002600a40178a3d00422dd4027848d0646005c5c2402f805e293c02780ab0b820c8c3a38a5d0fb2012403586771a022962017c04b07060e9c00e8145074a0bfc2728347265900a600a805b002600bc5ba8a4f174e00a402340139332276c88c8012805f016c00a804f015600bc51e8b7f00420152017c015005e0084025838300aa00745f6814509ca01dc599402f94ae00a4020802f14b213cc0388a5d01f201cc5108eab0622041c01f407194b21a9427992b30372288202dc05b00c70dc425685b513de01044f8405b91020dc41c684ad0b6a2e9c0208010807b0dc45d380d716c1005e022806b00b60044272854f0b6a2dd45bf811d013d005601e8015008a002461b4015802a00f400b894316ea054c5d6401786fa02ac00b8b851bbe0e5c31e83c30e862bf417f8e1d16cd005e1be855306b630d420a830918861d0c3a6860f088e184c42181b5107a1efc37f86fd2432198c05e4015807a018c00a804f175a4acc5948dd50281005601e8063053e003400b802d0a3a01041be855300e22eb45de80ab09f604bc2e080950e862d9c8338dd50fd21a6459c80ff002901c60188323181e2e9c3a18c3480c700f40cd800b00b301cc1b0806300b100f601e804d8026002c676836100e21d0c833907b074205344e94013802627d201ec9db06fa0f14026837d13b627d41a783132486376c4f7803d0f3901364e38371062616d425689f113de34a434981250099005e018802d002d01ce1d48ced018d01a60528c1d1f6900ae00e8041005e00ac088802900323ed408a8fa70276048c7328fc704063d7c03485df04063d7c2158f7501e64a5489f8fd104a6193476d810b1b7100ae0888fb51f4e04ec0918e651f8e0c4c1058f86801f003c0154023870e055c1d140038046000a036c0c5000501ae0518002807b00f4001406784fa000a002c00500050196998800280c7095c001406184c2000a02fc0cf0005016e19a800280af4c5c00140558106000a029c625000501462c48002809b41bc001404ba052000a024c93d0005011e4638002808b4b8c00140439046000a020c7c3000500e64158002806f05b400140358d3a000a018c555000500be2858002805b142400140298a72) (ReplayFast.packedGroup 4 0x4b6c78a402786e212b41b88313004a007400b8bbd174e16d44788117007617f45dc8ab308a200b40848f8a804b000400580650047002c00080190a8e005c2728023007224b402482ff06d20dfc33b809b266d008e00e80eb003e0c4c1a6814b03322ee200fca3d16fe063c5c0401d800200aa00dc2851e75005e000801c802b005414f8a56802b0c8c0c78a5c801f03e458a4001804a008c00b80010b6a2f02000c017004a007c014801700460084077838700863d4c0d581570036000435284c706260bec00a8ab50b3a1834007401b80460d3c08d801701de0e1c021806f004206ac17781570046131c18980f305f600547bd8f7904b2178c0eb8f76802f006c01284b7002e04fc011401b80460dc416b802306e200dc0188025004e2bdc0198a5726de006c64d8b61005e1a9c00084d300ae00f2019c037062625740194027804600dc189895d004e00cc52b4027849e008c1a78371006e0c4c1c9879d107e1e7c4ae803126de2d8435381bd00021bec144920b0c8619040df80270cfa27bc21880db0f961c6412a8c43031900be4f782d713e9009e0118279096e009401381a1002d009e13c89e30f3a419c666883f06260dc401b8d1b14ae4dbc5b086a7037a1bec1448643037e14a433e802720ae2aca013c95d044e04c40134023803e)) (q (ReplayFast.packedGroup 3 0x27d4191829f13de0104006400f8006001c0aa800706fa000c00b80110b6a02c4007801e802f002c0018058802b1adc04d8eb4800f00c40018005800200647da80070025000e000801d0006014c0028023002a09045e040058002000c00380648007009400e80170002009c0018b7f177a2e9c0028af706f600a45dc81e325f62acc423915d0eaa050c52b4029805a01a2001c027004a007400b8003005a00a417f803901ed000e0978027004a0c8c0008b8517821a940c784c300c2014452e8b67031600840018dd500ce3c6a014c01709ca00040148bad01260292014c12f0cfe4b3420f88390fb2126c0a490052076) (q (ReplayFast.packedGroup 1 0x4acc5108dd502d21adc00d4009801a001c52c85b5147a000c4cc8001001601141d4807306c2004c00483a1002900360018001001e018c4ed804d0752) (ReplayFast.packedGroup 0 0x3000200840024001800200340038a590d4a16d451e800914ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30801 : (runProg 6 (evenMask 217) (s30801,get4 s30801 0) p30801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h39 h46 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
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
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z7698,(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),Z5212,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,Z6012,Z1827,Z1827⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z6622 u104 104),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z4224 u39 39) u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5435 u39 39) u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z2115 109),Z6170,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z365,Z4492,Z365,Z365⟩,⟨Z1414,Z5579,Z1414,Z1414⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z6330 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u120 Z3304 120),(R (R Z7200 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4668,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1581 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z6476 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,(R (R Z7439 u16 16) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,Z7750,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨(R Z2760 u56 56),Z6668,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1321,(R (R Z5465 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2175,Z6208,Z2175,Z2175⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z5610,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R (R Z7296 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4801,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),Z5772,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),Z6520,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R (R Z7456 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7830,(R u65 Z63 65)⟩,⟨Z1140,Z5262,Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6086,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2802 63),(R (R Z6749 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4382,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,Z5509,Z1353,Z1353⟩,⟨Z2211,Z6258,Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R Z7067 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4584,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),Z5641,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z6404 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3437,(R (R Z7401 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z883,Z4824,Z883,Z883⟩,⟨Z1734,(R (R Z5826 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3665,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4017 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z5293,Z1186,Z1186⟩,⟨(R Z1972 u104 104),Z6128,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨Z1380,(R (R Z5534 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2240,(R (R Z6298 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3158,(R (R Z7117 u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z557,(R (R Z4623 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1530 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6440,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3496,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z957 u20 20),Z4861,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),Z5980,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,(R (R Z7577 u64 64) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7732 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z5217,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6636,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4236,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1267 29),Z5444,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2128 109),Z6180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z6920 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z374 u16 16),Z4515,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 Z1420 60),(R (R Z5590 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,(R (R Z6340 u16 16) u80 80),Z2273,Z2273⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7232 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4704,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5736,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),(R Z6484 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3569,(R (R Z7444 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R (R Z7775 u64 64) u104 104),Z35⟩,⟨Z1096,Z5245,Z1096,Z1096⟩,⟨Z1859,Z6062,Z1859,Z1859⟩,⟨Z2768,Z6690,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4340 u39 39) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1328,Z5471,Z1328,Z1328⟩,⟨Z2182,Z6220,Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R (R Z6974 u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4547,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3353,(R (R Z7302 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4805 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5790 u39 39) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R Z6530 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7842 u64 64),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),Z5270,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,Z6094,Z1931,Z1931⟩,⟨(R u120 Z2820 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4392 u39 39) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1357,(R (R Z5513 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2219,Z6266,Z2219,Z2219⟩,⟨(R u60 Z3062 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4592 u39 39) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1501 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6414,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3455,(R (R Z7405 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z907 u20 20),Z4831,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨Z2574,Z6564,Z2574,Z2574⟩,⟨Z3691,(R (R Z7480 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z5418,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6138 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2921 113),(R Z6831 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4462,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨(R u12 Z2246 12),(R (R Z6306 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3195,(R (R Z7173 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4627 u39 39) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨Z2473,(R Z6452 u88 88),Z2473,Z2473⟩,⟨Z3505,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z967 84),Z4869,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),Z5988,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3741,(R Z7607 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7739,(R u65 Z22 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5224,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨Z2743,Z6648,Z2743,Z2743⟩⟩,⟨⟨(R Z189 u76 76),Z4314,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1287 93),Z5449,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨Z2990,(R (R Z6935 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4521 u39 39) u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5598,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3320,(R Z7249 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4772,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1628 u64 64),(R (R Z5753 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R (R Z7448 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7797 u104 104),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5250 u39 39) u103 103),Z1105,Z1105⟩,⟨(R Z1867 u104 104),(R Z6070 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2774 120),(R Z6698 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z270,Z4362,Z270,Z270⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2186,(R (R Z6236 u16 16) u80 80),Z2186,Z2186⟩,⟨Z3041,Z7007,Z3041,Z3041⟩⟩,⟨⟨(R u12 Z475 12),Z4555,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5623,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3373,Z7344,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5797,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6538 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,Z5279,Z1149,Z1149⟩,⟨Z1940,Z6106,Z1940,Z1940⟩,⟨(R u120 Z2871 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z314,Z4422,Z314,Z314⟩,⟨Z1362,Z5519,Z1362,Z1362⟩,⟨Z2224,Z6276,Z2224,Z2224⟩,⟨(R u60 Z3072 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4599,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6422,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z922 84),Z4840,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z6572 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3703,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z5422,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,Z6148,Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z6841,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4476,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,Z5553,Z1406,Z1406⟩,⟨(R u12 Z2251 12),(R (R Z6314 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3206,(R (R Z7191 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4632 u39 39) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5709 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6460 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3528,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4877 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6606 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3760,(R Z7645 u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5235,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,(R (R Z6042 u16 16) u80 80),Z1840,Z1840⟩,⟨(R Z2755 u56 56),Z6658,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5458,Z1304,Z1304⟩,⟨(R Z2159 u46 46),Z6198,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2995 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4527,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1444 84),Z5603,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6356 u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3328,(R Z7291 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4776 u39 39) u103 103),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5762 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6504 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R Z7808 u104 104),(R u1 Z43 1)⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R Z1894 u39 39),Z6078,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2779,(R Z6710 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z285,Z4374,Z285,Z285⟩,⟨Z1348,(R (R Z5486 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2197,(R Z6248 u88 88),Z2197,Z2197⟩,⟨(R Z3049 u124 124),Z7028,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4563,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6394,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R (R Z7376 u64 64) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4817,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5817 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R (R Z7469 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,(R (R Z5286 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z328,Z4434,Z328,Z328⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨Z2236,Z6288,Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5673,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R (R Z7416 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z926,Z4850,Z926,Z926⟩,⟨Z1763,(R (R Z5970 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,Z7522,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,Z5429,Z1209,Z1209⟩,⟨(R Z2056 u56 56),Z6156,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z2947 60),(R Z6858 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z357,(R (R Z4482 u39 39) u103 103),Z357,Z357⟩,⟨Z1410,(R (R Z5560 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u60 Z2256 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4651,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1567 29),Z5719,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R Z6468 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,(R (R Z7435 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1017 84),Z5208,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z6004,Z1823,Z1823⟩,⟨(R u120 Z2660 120),(R Z6614 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3765,(R (R Z7672 u64 64) u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R Z7705 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z1025 84),Z5213,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z6624 u104 104),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4226,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5437,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),Z6172,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),Z6904,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z366,Z4494,Z366,Z366⟩,⟨(R u12 Z1416 12),Z5587,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z6332 u16 16) u80 80),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u120 Z3305 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4686,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z6478 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,(R (R Z7440 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7753 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z5240,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z6054 u88 88),Z1853,Z1853⟩,⟨(R u120 Z2762 120),(R Z6670 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z249 14),Z4334,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨(R u29 Z1477 29),Z5611,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3341,(R (R Z7297 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z767,Z4802,Z767,Z767⟩,⟨(R Z1655 u80 80),Z5774,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6522,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R Z7457 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7831 u64 64),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),Z5263,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z6088,Z1924,Z1924⟩,⟨(R u63 Z2805 63),Z6754,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z295 u78 78),Z4384,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,Z5510,Z1354,Z1354⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨(R u60 Z3056 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4589 u39 39) u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),Z5645,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6408,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3451,(R (R Z7402 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z904 u20 20),Z4827,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1735,(R (R Z5830 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6558,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,(R (R Z7476 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4020 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,Z5298,Z1192,Z1192⟩,⟨(R Z1973 u104 104),Z6130,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2901 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z340,Z4445,Z340,Z340⟩,⟨Z1382,Z5535,Z1382,Z1382⟩,⟨Z2241,(R (R Z6300 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7120 u104 104),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4624 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1531 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6442,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3498,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z958 u20 20),Z4862,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,(R Z5982 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6590,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3733,Z7581,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7733 u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),Z5220,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,⟨Z2731,Z6638,Z2731,Z2731⟩⟩,⟨⟨Z180,Z4246,Z180,Z180⟩,⟨Z1278,Z5445,Z1278,Z1278⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨Z2979,(R (R Z6932 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z380,Z4516,Z380,Z380⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5592,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2279,(R (R Z6342 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4769,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1604 u127 127),Z5738,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2510 113),(R Z6486 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7780,(R u1 Z36 1)⟩,⟨Z1098,Z5247,Z1098,Z1098⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨(R u14 Z262 14),Z4342,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1330,(R (R Z5473 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2183,Z6224,Z2183,Z2183⟩,⟨(R u63 Z3011 63),(R Z6975 u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4548,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1486 93),Z5618,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6380,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R (R Z7304 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z773 u80 80),Z4806,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5791 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6532 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R Z7851 u64 64),(R u65 Z68 65)⟩,⟨Z1146,Z5271,Z1146,Z1146⟩,⟨Z1934,Z6096,Z1934,Z1934⟩,⟨(R (R Z2839 u103 103) u127 127),Z6770,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z299 u78 78),Z4394,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1358,Z5514,Z1358,Z1358⟩,⟨Z2221,Z6268,Z2221,Z2221⟩,⟨(R u60 Z3066 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z517 12),Z4594,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1502 29),Z5656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6416,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3456,(R (R Z7406 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z908,Z4836,Z908,Z908⟩,⟨Z1751,Z5855,Z1751,Z1751⟩,⟨Z2575,(R Z6566 u64 64),Z2575,Z2575⟩,⟨Z3694,(R (R Z7481 u16 16) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z5419,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,(R Z6140 u104 104),Z2041,Z2041⟩,⟨(R u113 Z2927 113),Z6832,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4470,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,Z5542,Z1394,Z1394⟩,⟨(R u60 Z2248 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,(R (R Z7188 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4628 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5693,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u104 104),(R Z6454 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3506,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z968 84),Z4871,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,Z5990,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6598 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,Z7616,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7740 u64 64),(R u65 Z23 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5227 u39 39) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1836,Z6034,Z1836,Z1836⟩,⟨Z2751,(R Z6650 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z195 1),Z4318,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z5452,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨Z2991,(R (R Z6936 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4522 u39 39) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5599,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6350,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3321,(R Z7257 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4773,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5754,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6498,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7449 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R Z7799 u104 104),(R u1 Z40 1)⟩,⟨Z1107,Z5251,Z1107,Z1107⟩,⟨(R Z1869 u104 104),(R Z6072 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2775 120),Z6704,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z276,Z4364,Z276,Z276⟩,⟨Z1342,(R (R Z5481 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2187,Z6238,Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7011 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),Z4556,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1490 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6388,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3375,(R Z7345 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4814,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6540 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,⟨Z1154,Z5280,Z1154,Z1154⟩,⟨Z1943,Z6108,Z1943,Z1943⟩,⟨(R u120 Z2877 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z317,Z4426,Z317,Z317⟩,⟨Z1363,Z5521,Z1363,Z1363⟩,⟨Z2225,Z6280,Z2225,Z2225⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z524,Z4602,Z524,Z524⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5666,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6424,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3463,(R (R Z7412 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4841 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1760,Z5962,Z1760,Z1760⟩,⟨(R u49 Z2579 49),Z6574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3706,(R (R Z7486 u16 16) u80 80),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z5423 u39 39) u103 103),Z1200,Z1200⟩,⟨(R (R Z2053 u39 39) u56 56),Z6150,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6848 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z353,Z4477,Z353,Z353⟩,⟨Z1407,Z5554,Z1407,Z1407⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6316 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3207,(R (R Z7192 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4642 u39 39) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1564 29),Z5712,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6462 u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3531,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z979,(R (R Z4878 u39 39) u103 103),Z979,Z979⟩,⟨Z1820,(R Z5998 u104 104),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6608 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3762,(R (R Z7660 u88 88) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7747 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z1065,Z5236,Z1065,Z1065⟩,⟨Z1846,(R (R Z6044 u16 16) u80 80),Z1846,Z1846⟩,⟨(R Z2756 u56 56),Z6660,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4324,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R Z2162 u46 46),Z6200,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2996 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4528,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1450 84),Z5606,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,(R Z7292 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4782,Z724,Z724⟩,⟨Z1639,(R (R Z5763 u39 39) u103 103),Z1639,Z1639⟩,⟨(R u113 Z2519 113),Z6508,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7816 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1116,Z5259,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z6080,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R (R Z6716 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z286,Z4377,Z286,Z286⟩,⟨Z1349,Z5489,Z1349,Z1349⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7036 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4567,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),Z5632,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3432,(R Z7397 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4818 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5818 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,(R (R Z7470 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,(R (R Z5287 u39 39) u103 103),Z1164,Z1164⟩,⟨Z1967,Z6116,Z1967,Z1967⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z329,Z4436,Z329,Z329⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨Z2237,(R Z6290 u64 64),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z554,Z4616,Z554,Z554⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5674,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,Z6432,Z2435,Z2435⟩,⟨Z3489,(R (R Z7418 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z927,(R (R Z4851 u39 39) u103 103),Z927,Z927⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6582,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3715,Z7525,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4214,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,Z5431,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6158,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),(R (R Z6862 u64 64) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z359,Z4486,Z359,Z359⟩,⟨Z1411,(R (R Z5561 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6324 u16 16) u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7197 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4656,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5720,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2494 49),(R Z6470 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3546,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1018 84),Z5209,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,Z6006,Z1824,Z1824⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6616 u104 104),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,⟨Z3767,(R (R Z7684 u64 64) u88 88),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R Z7711 u64 64) u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z1029 84),(R (R Z5214 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨(R u49 Z2682 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4227,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,Z6907,Z2965,Z2965⟩⟩,⟨⟨Z369,Z4506,Z369,Z369⟩,⟨(R u60 Z1417 60),Z5588,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2269,(R (R Z6334 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3306,(R Z7229 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4687,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z6480 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,(R (R Z7442 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7769 u104 104),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5241,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6058,Z1854,Z1854⟩,⟨(R u120 Z2763 120),Z6676,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4336,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1323,Z5467,Z1323,Z1323⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6951 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5612,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6374,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z768,Z4803,Z768,Z768⟩,⟨(R (R Z1656 u80 80) u88 88),Z5777,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6524,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R (R Z7459 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7832 u64 64),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),Z5266,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1925,Z6090,Z1925,Z1925⟩,⟨(R (R Z2810 u39 39) u56 56),Z6755,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z296,Z4386,Z296,Z296⟩,⟨Z1355,Z5511,Z1355,Z1355⟩,⟨Z2214,(R Z6262 u104 104),Z2214,Z2214⟩,⟨(R u60 Z3060 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z512,(R (R Z4590 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1499 93),Z5653,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2381 u78 78),Z6410,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3452,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z905 u20 20),Z4829,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,Z5838,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3689,(R (R Z7477 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z6134,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2902 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨Z1383,Z5536,Z1383,Z1383⟩,⟨Z2242,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2242,Z2242⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7151 u64 64) u104 104),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4625 u39 39) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6444,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3500,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z959 u20 20),Z4863,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1812 u103 103),(R Z5984 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3735,Z7586,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7734,(R u65 Z20 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5222,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨Z2734,Z6640,Z2734,Z2734⟩⟩,⟨⟨(R u84 Z183 84),Z4247,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1281 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z2982,(R (R Z6933 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4518,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u12 Z1425 12),Z5593,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6344 u16 16) u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4770,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6488 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,(R (R Z7446 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨Z1099,Z5248,Z1099,Z1099⟩,⟨Z1864,Z6066,Z1864,Z1864⟩,⟨(R u120 Z2772 120),Z6694,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4343,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨Z2184,Z6228,Z2184,Z2184⟩,⟨(R u63 Z3016 63),(R Z6980 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4553,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1487 93),Z5619,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R (R Z7305 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z774 u80 80),Z4808,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5794 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R Z7852 u64 64),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z5275,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z6098 u64 64),Z1936,Z1936⟩,⟨(R u120 Z2867 120),(R Z6771 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨Z1359,Z5515,Z1359,Z1359⟩,⟨Z2222,Z6270,Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4595,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5657,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6418 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,(R (R Z7408 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z920 84),Z4838,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,Z5954,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R Z6568 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3697,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z5420,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2043,Z6142,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4472,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1395,(R (R Z5543 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u12 Z2249 12),(R (R Z6310 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3201,(R (R Z7189 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4629 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),Z5696,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6456 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3521,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z969 84),Z4874,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1817 u103 103),Z5992,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6602 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,(R Z7632 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R Z7741 u104 104),(R u65 Z24 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5230,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨Z2752,Z6654,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z207 1),Z4319,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u46 46),Z6194,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2993 u124 124),(R (R Z6937 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4524 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R (R Z5600 u39 39) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6352,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,(R (R Z7271 u64 64) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4774,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5755,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6500,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3593,(R (R Z7450 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7801 u104 104),(R u1 Z41 1)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨(R Z1870 u104 104),Z6074,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2776 120),(R Z6706 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z277,Z4370,Z277,Z277⟩,⟨Z1344,(R (R Z5482 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2188,Z6242,Z2188,Z2188⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7014 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4558 u39 39) u103 103),Z495,Z495⟩,⟨(R u93 Z1491 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6390,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,Z7363,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4815,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5805,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6542,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3644,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,⟨Z1155,Z5283,Z1155,Z1155⟩,⟨(R Z1946 u46 46),(R (R Z6110 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z321,Z4428,Z321,Z321⟩,⟨Z1368,Z5522,Z1368,Z1368⟩,⟨Z2233,Z6282,Z2233,Z2233⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z531,Z4604,Z531,Z531⟩,⟨(R u29 Z1507 29),Z5667,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R Z7413 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z924 84),Z4842,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1761,Z5964,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z6576,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5425,Z1203,Z1203⟩,⟨(R (R Z2054 u39 39) u56 56),Z6152,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2942,Z6849,Z2942,Z2942⟩⟩,⟨⟨Z354,Z4480,Z354,Z354⟩,⟨Z1408,Z5557,Z1408,Z1408⟩,⟨(R u60 Z2254 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3208,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4643 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1565 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6464 u88 88) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3536,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z980,(R (R Z4881 u39 39) u103 103),Z980,Z980⟩,⟨Z1821,(R Z6000 u104 104),Z1821,Z1821⟩,⟨Z2628,(R Z6610 u104 104),Z2628,Z2628⟩,⟨Z3763,(R (R Z7662 u88 88) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,Z7748,(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5237,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,⟨(R Z2757 u56 56),Z6662,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4328,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨Z2166,(R Z6202 u104 104),Z2166,Z2166⟩,⟨(R Z2998 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4529,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5608,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R (R Z7293 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4799,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1645,(R (R Z5766 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z6512,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R Z7454 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,Z7821,(R u1 Z45 1)⟩,⟨Z1117,(R (R Z5260 u39 39) u103 103),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z6082,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R (R Z6733 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z289,Z4378,Z289,Z289⟩,⟨Z1350,Z5497,Z1350,Z1350⟩,⟨Z2205,Z6254,Z2205,Z2205⟩,⟨(R Z3051 u127 127),(R (R Z7038 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4568,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),Z5633,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R Z6398 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3433,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4819,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R Z5821 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3652,(R (R Z7471 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5290 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6786 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z331,(R (R Z4438 u39 39) u103 103),Z331,Z331⟩,⟨Z1375,Z5530,Z1375,Z1375⟩,⟨Z2238,(R (R Z6294 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7082,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R (R Z4621 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1527 93),Z5675,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6434,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3491,(R (R Z7421 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z934,Z4859,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5976,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z6584,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3718,Z7533,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4215,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5432,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2107,Z6162,Z2107,Z2107⟩,⟨(R u60 Z2957 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z360,Z4487,Z360,Z360⟩,⟨Z1412,(R (R Z5564 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7198 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4666,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5723,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2495 49),(R Z6472 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,(R (R Z7437 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z1019 84),Z5210,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u84 Z2664 84),(R Z6618 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3769,(R (R Z7686 u64 64) u88 88),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3795,Z7716,(R u1 Z11 1)⟩,⟨(R u84 Z1030 84),Z5216,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1830,Z6018,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z6630,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4234,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1255 29),Z5443,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2971,Z6908,Z2971,Z2971⟩⟩,⟨⟨Z372,Z4508,Z372,Z372⟩,⟨(R u12 Z1419 12),Z5589,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2270,(R (R Z6336 u16 16) u80 80),Z2270,Z2270⟩,⟨(R u120 Z3310 120),(R (R Z7230 u88 88) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4702,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5733,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),(R Z6482 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7771 u104 104),(R u65 Z34 65)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1858,Z6060,Z1858,Z1858⟩,⟨(R u120 Z2764 120),Z6680,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4338 u39 39) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6959 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4546,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1484 93),Z5615,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6376,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R (R Z7300 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z771 u80 80),Z4804,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5789 u39 39) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6528,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7841 u64 64),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R (R Z5269 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1927,Z6092,Z1927,Z1927⟩,⟨(R u120 Z2817 120),(R Z6756 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4390 u39 39) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1356,Z5512,Z1356,Z1356⟩,⟨Z2215,(R Z6264 u104 104),Z2215,Z2215⟩,⟨(R u60 Z3061 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4591 u39 39) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨Z3454,(R (R Z7404 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4830 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1737,Z5841,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6562,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3690,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1194,Z5305,Z1194,Z1194⟩,⟨Z1975,Z6136,Z1975,Z1975⟩,⟨(R u49 Z2908 49),Z6830,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z347,Z4450,Z347,Z347⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨(R u60 Z2245 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7172 u64 64),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4626 u39 39) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2467,(R Z6446 u64 64),Z2467,Z2467⟩,⟨Z3501,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4868 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1813 u103 103),Z5986,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6594,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3737,Z7590,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7735,(R u65 Z21 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5223,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1834,(R Z6026 u64 64),Z1834,Z1834⟩,⟨Z2742,Z6644,Z2742,Z2742⟩⟩,⟨⟨(R u84 Z186 84),Z4248,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1286 93),Z5448,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R Z6188 u88 88),Z2150,Z2150⟩,⟨Z2989,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4520,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z5596,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3319,Z7248,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4771,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),Z5745,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6494,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R (R Z7447 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7796 u64 64),(R u1 Z38 1)⟩,⟨Z1101,Z5249,Z1101,Z1101⟩,⟨(R Z1865 u104 104),Z6068,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2773 120),Z6696,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4350,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1337,Z5475,Z1337,Z1337⟩,⟨Z2185,(R (R Z6234 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u63 Z3018 63),(R Z6984 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4554,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1488 93),Z5620,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6384,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3368,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3368,Z3368⟩⟩,⟨⟨Z776,Z4811,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5796,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6536,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R Z5277 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u120 Z2868 120),Z6772,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z308,Z4414,Z308,Z308⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨(R u60 Z3068 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4596,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6420 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3460,(R (R Z7409 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z921 84),Z4839,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R Z6570 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3701,(R (R Z7484 u16 16) u80 80),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4198,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5421,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2045,Z6146,Z2045,Z2045⟩,⟨(R u113 Z2933 113),(R Z6840 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4475,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1396,(R (R Z5551 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u60 Z2250 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3205,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4631 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1556 29),Z5700,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6458 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3527,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4876 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6604 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,(R Z7641 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R Z7742 u104 104),(R u65 Z25 65)⟩,⟨Z1042,Z5233,Z1042,Z1042⟩,⟨Z1838,Z6038,Z1838,Z1838⟩,⟨Z2754,Z6656,Z2754,Z2754⟩⟩,⟨⟨(R Z218 u13 13),Z4320,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1299 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2158 u46 46),Z6196,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2994 u124 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4526,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1441 84),Z5602,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2306 45),(R Z6354 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7277 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4775,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5761 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6502 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R (R Z7451 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7802 u64 64) u104 104),(R u1 Z42 1)⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨(R u45 Z1879 45),Z6076,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,(R Z6708 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z283,Z4373,Z283,Z283⟩,⟨Z1347,(R (R Z5483 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2189,(R Z6246 u88 88),Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7015 u64 64) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z505,(R (R Z4560 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1492 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6392,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,(R Z7370 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5809,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6544,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3645,(R (R Z7468 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R (R Z5285 u39 39) u103 103),Z1158,Z1158⟩,⟨Z1956,(R (R Z6112 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6783 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4430,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1369,(R (R Z5524 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2235,Z6284,Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z550,Z4614,Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5672 u39 39) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2412 109),Z6428,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z925 84),Z4847,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1762,Z5968,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,Z5426,Z1204,Z1204⟩,⟨(R (R Z2055 u39 39) u56 56),Z6154,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2946,(R Z6856 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z356,(R (R Z4481 u39 39) u103 103),Z356,Z356⟩,⟨Z1409,(R (R Z5559 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u12 Z2255 12),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3209,(R (R Z7195 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4644 u39 39) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5718,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),(R Z6466 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3542,(R (R Z7434 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z988,Z4887,Z988,Z988⟩,⟨Z1822,Z6002,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6612 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3764,(R Z7670 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,Z7749,(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5238,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨(R Z2758 u56 56),Z6664,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z244,Z4330,Z244,Z244⟩,⟨Z1316,Z5464,Z1316,Z1316⟩,⟨Z2171,Z6206,Z2171,Z2171⟩,⟨Z2999,(R (R Z6943 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4800,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5769,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,Z6518,Z2522,Z2522⟩,⟨Z3615,(R (R Z7455 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7822 u64 64),(R u65 Z62 65)⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u109 Z1917 109),Z6084,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z6747 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z292,Z4380,Z292,Z292⟩,⟨Z1352,Z5501,Z1352,Z1352⟩,⟨Z2210,Z6256,Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R (R Z7053 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4582,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),Z5638,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z6402 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3434,(R (R Z7400 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4820,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5823 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3661,(R (R Z7472 u16 16) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4016,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,Z5292,Z1169,Z1169⟩,⟨(R Z1971 u104 104),(R Z6122 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2893,(R (R Z6788 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z332,Z4442,Z332,Z332⟩,⟨Z1378,Z5533,Z1378,Z1378⟩,⟨Z2239,(R (R Z6296 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R (R Z4622 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1528 93),Z5678,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6438,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3495,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z936,(R (R Z4860 u39 39) u103 103),Z936,Z936⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6586,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3719,(R Z7565 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4223 u39 39) u103 103),Z141,Z141⟩,⟨(R (R Z1224 u20 20) u56 56),Z5434,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2110 109),Z6164,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),Z6890,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z363,Z4490,Z363,Z363⟩,⟨Z1413,Z5575,Z1413,Z1413⟩,⟨(R u12 Z2260 12),(R (R Z6328 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7199 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4667,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1580 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z6474 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3559,(R (R Z7438 u16 16) u80 80),Z3559,Z3559⟩⟩,⟨⟨(R u84 Z1023 84),Z5211,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,Z6010,Z1826,Z1826⟩,⟨(R u120 Z2666 120),(R Z6620 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3771,(R (R Z7687 u64 64) u88 88),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30801 ok30801)
