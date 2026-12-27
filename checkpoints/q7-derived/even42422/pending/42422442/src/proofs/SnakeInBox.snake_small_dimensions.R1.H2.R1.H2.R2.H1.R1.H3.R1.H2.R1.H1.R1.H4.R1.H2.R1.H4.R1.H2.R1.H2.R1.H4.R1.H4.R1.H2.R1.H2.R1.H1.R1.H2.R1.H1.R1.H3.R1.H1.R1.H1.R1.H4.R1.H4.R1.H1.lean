import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s26050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564793733166) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 891803996086911014) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 8560172056890246201400) (lf 14430134419) (lf 14430134419)) (lf 974963)) (node (node (lf 1122439) (lf 95669054717996) (lf 1122439) (lf 1122439)) (node (lf 101716973740197) (lf 1130537661385048152) (lf 101716973740197) (lf 101716973740197)) (lf 680011) (lf 3211529)) (node (node (lf 2214731789) (lf 698134917183275016) (lf 2214731789) (lf 2214731789)) (node (lf 1564827) (lf 8707908114877520871436) (lf 1564827) (lf 1564827)) (lf 6778560549) (lf 3375445)) (node (node (lf 12416360585) (lf 1044920335231418382) (lf 12416360585) (lf 12416360585)) (node (lf 1468229559387742214) (lf 1098969576328445984) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9298240007368016167116) (lf 9297870661063897497616))) (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 1130511270958104632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 9076861034940148318264) (lf 134704470204565) (lf 134704470204565)) (lf 7986913337)) (node (node (lf 42334217707533) (lf 112162400469046) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 1099008061853302892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224371956932425629850) (lf 3440927)) (node (node (lf 82814444134824463330082835) (lf 1044920334828765192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953559221) (lf 8707601871202370748430) (lf 12953559221) (lf 12953559221)) (lf 7047274535) (lf 3514795)) (node (node (lf 1302559) (lf 891797948303196180) (lf 1302559) (lf 1302559)) (node (lf 127556637982856) (lf 1062968266563715104) (lf 127556637982856) (lf 127556637982856)) (lf 131957436235950) (lf 8855220860888101011472))) (node (node (node (lf 7231862348606289805445) (lf 123159530176596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260774) (lf 1130522266879852612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104419007622332438) (lf 9076861042636729712710) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436585663037500)) (node (node (lf 2080514063) (lf 131956428636256) (lf 2080514063) (lf 2080514063)) (node (lf 105015777091751) (lf 6789032397843495747592) (lf 105015777091751) (lf 105015777091751)) (lf 14967038111) (lf 3244337)) (node (node (lf 14295670933) (lf 738675560435449868) (lf 14295670933) (lf 14295670933)) (node (lf 12953575607) (lf 8707908115977032499214) (lf 12953575607) (lf 12953575607)) (lf 9076870068535266164902) (lf 3539321)) (node (node (lf 53330676293649) (lf 1062934734277804054) (lf 53330676293649) (lf 53330676293649)) (node (lf 7315496973) (lf 7305739405685070168100) (lf 7315496973) (lf 7315496973)) (lf 141303419347177) (lf 98966650126366))) (node (node (node (lf 10134610055) (lf 6420241643651337650206) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667130384) (lf 1062958374113345606) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 5973401685) (lf 9076897092324469669996) (lf 5973401685) (lf 5973401685)) (lf 141304224555201)) (node (node (lf 783713206245908614) (lf 7527091336166825705524) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362543157) (lf 639588115048153100) (lf 4362543157) (lf 4362543157)) (lf 1925349) (lf 3178821)) (node (node (lf 12282224791) (lf 1098963530625744908) (lf 12282224791) (lf 12282224791)) (node (lf 140750441906360) (lf 9076843000750429503508) (lf 140750441906360) (lf 140750441906360)) (lf 68727060930605) (lf 94567664025616)) (node (node (lf 1324087980348203014) (lf 138005219033120) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 7449665551) (lf 9076770951952484466724) (lf 7449665551) (lf 7449665551)) (lf 8389566517) (lf 1753174)))) (node (node (node (node (lf 1161938600137375748) (lf 131953073193006) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3020251173) (lf 1044926383417786406) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 9076680890955053170744) (lf 48933972254741) (lf 48933972254741)) (lf 7986896951)) (node (node (lf 1187977) (lf 131952938975276) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 1062977065811017832) (lf 103916265447589) (lf 103916265447589)) (lf 1810635) (lf 3326217)) (node (node (lf 139273) (lf 698140414741495816) (lf 139273) (lf 139273)) (node (lf 2056371) (lf 6051207674188580175886) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 3424599)) (node (node (lf 101165137297544) (lf 1071941932995690510) (lf 101165137297544) (lf 101165137297544)) (node (lf 14564253893) (lf 1044936275599491104) (lf 14564253893) (lf 14564253893)) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1044936279022436408) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 9002902928456405270596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852597337)) (node (node (lf 95117487743115) (lf 123158187999296) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772796967) (lf 1130538762238869612) (lf 31339772796967) (lf 31339772796967)) (lf 8389402717) (lf 3244321)) (node (node (lf 14161207443) (lf 1071941932593037320) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 7231952417295469838350) (lf 16980091061) (lf 16980091061)) (lf 7986798631) (lf 3211625)) (node (node (lf 10551816850933027127310) (lf 1130531059751780372) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1663051) (lf 1099005860212703264) (lf 1663051) (lf 1663051)) (lf 7584211053) (lf 9297969740255699828752))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 1130533261996294212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164759) (lf 9076843038133824847960) (lf 135804116164759) (lf 135804116164759)) (lf 141304224719037)) (node (node (lf 81604190059559036492267526) (lf 7896017206044386557996) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669463) (lf 9002650693891923230728) (lf 135802102669463) (lf 135802102669463)) (lf 6510288929) (lf 3522871)) (node (node (lf 47832446984211) (lf 1130504670935449612) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819292319) (lf 9076870019049658892302) (lf 12819292319) (lf 12819292319)) (lf 16175145189) (lf 3391869)) (node (node (lf 1351717) (lf 137999849668640) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 8560172045895129923620) (lf 130306960629957) (lf 130306960629957)) (lf 140753663541480) (lf 116558836432926))) (node (node (node (lf 13355901063) (lf 9297942726354516951070) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 1098987171132375110) (lf 12148170899) (lf 12148170899)) (lf 123709622509781) (lf 141304157438144)) (node (node (lf 18143082831885) (lf 7896125296833490157620) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953526453) (lf 1098955282677235724) (lf 12953526453) (lf 12953526453)) (lf 1990891) (lf 3293509)) (node (node (lf 14429905047) (lf 140747891376140) (lf 14429905047) (lf 14429905047)) (node (lf 1459212463857246212) (lf 1098960780235374614) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 132507057873069) (lf 105562780467216)) (node (node (lf 127005875364007) (lf 891802896575283236) (lf 127005875364007) (lf 127005875364007)) (node (lf 630801) (lf 9076861023945032040484) (lf 630801) (lf 630801)) (lf 139104664576181) (lf 95669054717996)))) (node (node (node (node (lf 1138823) (lf 112162266251316) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1071947981182058534) (lf 7315234829) (lf 7315234829)) (node (lf 102762089264516544363790356) (lf 8560262128882793775160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928259798)) (node (node (lf 9597722763) (lf 112161863598126) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 1099005862830047336) (lf 134702591025301) (lf 134702591025301)) (lf 1827019) (lf 3244301)) (node (node (lf 79724123619464) (lf 1130494775062216712) (lf 79724123619464) (lf 79724123619464)) (node (lf 9224227824150015983770) (lf 1098956382188863502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547845) (lf 3391835)) (node (node (lf 118759605059720) (lf 1130538755930636302) (lf 118759605059720) (lf 118759605059720)) (node (lf 14564253833) (lf 972885277557686304) (lf 14564253833) (lf 14564253833)) (lf 7584210991) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1071957876786708536) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 8707908145663846449220) (lf 48934106587207) (lf 48934106587207)) (lf 1693418338862825560)) (node (node (lf 112711552868493) (lf 117661435084876) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 1108016358136594459) (lf 30239992635415) (lf 30239992635415)) (lf 15101305045) (lf 3309861)) (node (node (lf 46732801122309) (lf 1107960283042897928) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362592287) (lf 9002839848374808018958) (lf 4362592287) (lf 4362592287)) (lf 15638257863) (lf 3195245)) (node (node (lf 855771350710796430) (lf 1130534358286712852) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758980235) (lf 1108016358136594464) (lf 13758980235) (lf 13758980235)) (lf 925807) (lf 9298077826646756917264))) (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (node (lf 4362461201) (lf 1130537660042870852) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571270) (lf 1153055659521900632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9335178535360133824700)) (node (node (lf 96216999387271) (lf 7822230230848925761582) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 1107960283042938888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709958095064) (lf 3506491)) (node (node (lf 10256777044239291965458) (lf 1130512367516958732) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362543137) (lf 1098959680723746836) (lf 4362543137) (lf 4362543137)) (lf 15906726091) (lf 3383707)) (node (node (lf 1315106070263537668) (lf 138003205521440) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1062962225558880396) (lf 8707755005684329529380) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662547) (lf 138549069316126))) (node (node (node (lf 1188959098322862084) (lf 7084369466302363254814) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16308920467) (lf 140750777180230) (lf 16308920467) (lf 16308920467)) (lf 15101272279) (lf 3195139)) (node (node (lf 1140973577) (lf 7896161332227578953792) (lf 1140973577) (lf 1140973577)) (node (lf 11584834534455200006170) (lf 8560117989505461846028) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7852597349) (lf 3260743)) (node (node (lf 118209782210711) (lf 747682759824424974) (lf 118209782210711) (lf 118209782210711)) (node (lf 13758931077) (lf 7231952421693516349462) (lf 13758931077) (lf 13758931077)) (lf 132507057823949) (lf 131951059927056)) (node (node (lf 126456052375686) (lf 1062939682415673380) (lf 126456052375686) (lf 126456052375686)) (node (lf 7584096333) (lf 8560172046994641551398) (lf 7584096333) (lf 7584096333)) (lf 139104664330421) (lf 112161729380396)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 1107976778201088038) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 8781695115361749106744) (lf 117112149942421) (lf 117112149942421)) (lf 135805122822326)) (node (node (lf 13624270987) (lf 112162266251316) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 140753058881640) (lf 134702322458773) (lf 134702322458773)) (lf 2056403) (lf 3162391)) (node (node (lf 9731932296) (lf 891797947497889800) (lf 9731932296) (lf 9731932296)) (node (lf 8389140541) (lf 7231862345302922264590) (lf 8389140541) (lf 8389140541)) (lf 1892455) (lf 3318163)) (node (node (lf 221203) (lf 828747553519894548) (lf 221203) (lf 221203)) (node (lf 15637979273) (lf 972886377069330464) (lf 15637979273) (lf 15637979273)) (lf 131957436268774) (lf 8855211853688846254096))) (node (node (node (lf 13221601413) (lf 123158993305676) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 1130538758749208632) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 9076861041537218084932) (lf 47834326425623) (lf 47834326425623)) (lf 2056435)) (node (node (lf 918828891648401546) (lf 131955623329876) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 1130538762775740532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980353237) (lf 3309863)) (node (node (lf 14295408787) (lf 698136016963354636) (lf 14295408787) (lf 14295408787)) (node (lf 516151) (lf 8560262105793049591822) (lf 516151) (lf 516151)) (lf 16040911015) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 738675561106538518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5167996997) (lf 7231871364596804927524) (lf 5167996997) (lf 5167996997)) (lf 925801) (lf 9298239956233342550032))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (node (lf 7583834157) (lf 140754334285892) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061472918) (lf 9076870068527682142312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25636487230)) (node (node (lf 6420178585566483398790) (lf 8855256906177794457646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 8707836055084459556872) (lf 1515577) (lf 1515577)) (lf 140752589652184) (lf 3408193)) (node (node (lf 10671546515) (lf 1062934733606715404) (lf 10671546515) (lf 10671546515)) (node (lf 106115624304824) (lf 8560117993903508357140) (lf 106115624304824) (lf 106115624304824)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 125355869642884) (lf 134150821412896) (lf 125355869642884) (lf 125355869642884)) (node (lf 614471) (lf 1153030367264423972) (lf 614471) (lf 614471)) (lf 16309182643) (lf 1490998))) (node (node (node (lf 145136608681990) (lf 7822338308443889827870) (lf 145136608681990) (lf 145136608681990)) (node (lf 31339638464533) (lf 1062968269717995608) (lf 31339638464533) (lf 31339638464533)) (lf 1777877) (lf 3449251)) (node (node (lf 139279) (lf 8265096220299510841420) (lf 139279) (lf 139279)) (node (lf 1548443) (lf 8560172032700990390284) (lf 1548443) (lf 1548443)) (lf 7315693637) (lf 3457359)) (node (node (lf 14563860629) (lf 891797947900542990) (lf 14563860629) (lf 14563860629)) (node (lf 117111747289221) (lf 891802890870751264) (lf 117111747289221) (lf 117111747289221)) (lf 132507057627309) (lf 6420178585559972954128)) (node (node (lf 11745468587) (lf 140748495478820) (lf 11745468587) (lf 11745468587)) (node (lf 5704933395) (lf 9003074048749571244070) (lf 5704933395) (lf 5704933395)) (lf 1103514964915290292) (lf 131952938975276))))) (node (node (node (node (node (lf 90119) (lf 112161863598126) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 1130512369261789222) (lf 15771984011) (lf 15771984011)) (node (lf 1744981) (lf 8707746009480191049784) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 9731907717) (lf 98967589650476) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025331) (lf 1108004263508508699) (lf 134702591025331) (lf 134702591025331)) (lf 1558296054108602394) (lf 3227913)) (node (node (lf 139277) (lf 1130480481410842632) (lf 139277) (lf 139277)) (node (lf 2056383) (lf 9003056020057410568204) (lf 2056383) (lf 2056383)) (lf 15906709733) (lf 3391829)) (node (node (lf 14563844233) (lf 1130531059349127182) (lf 14563844233) (lf 14563844233)) (node (lf 15503909063) (lf 1107976775717404704) (lf 15503909063) (lf 15503909063)) (lf 9298240007368016167084) (lf 94567664025616))) (node (node (node (lf 2483134469) (lf 117659958689846) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1130512370469748792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 9076870042139403075640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986815065)) (node (node (lf 9887652990688889487364) (lf 123157516910646) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857884217955877012) (lf 1130537662727225452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810525) (lf 3490079)) (node (node (lf 10134659219) (lf 1130531058946473992) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 8781388847497343172622) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3539297)) (node (node (lf 18144022421519) (lf 1130512368053829652) (lf 18144022421519) (lf 18144022421519)) (node (lf 1044953874094915720) (lf 1098997064119549984) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 131407344877742) (lf 9297942718657935556624))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (node (lf 1071952929991475342) (lf 1044942876092203076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 9076870049835984470086) (lf 135804250415303) (lf 135804250415303)) (lf 1711436585662906428)) (node (node (lf 3154255887) (lf 138554572243056) (lf 3154255887) (lf 3154255887)) (node (lf 135802505339063) (lf 9076428662987640897544) (lf 135802505339063) (lf 135802505339063)) (lf 1843297) (lf 3309873)) (node (node (lf 954862087049461892) (lf 747682759690207244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 9003056021156922195982) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 3187075)) (node (node (lf 1297071879269629968) (lf 1071941933532561430) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 59928551661581) (lf 7969822192339821985828) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731837160) (lf 100066161770526))) (node (node (node (lf 11208351879) (lf 7084324430306089467934) (lf 11208351879) (lf 11208351879)) (node (lf 1369155863667114000) (lf 1130533262130511942) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 6510288983) (lf 1153056760375722092) (lf 6510288983) (lf 6510288983)) (lf 141303419248833)) (node (node (lf 783713206178758790) (lf 7822284277342989189172) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288719541) (lf 738667307118886924) (lf 106115288719541) (lf 106115288719541)) (lf 1990885) (lf 3195205)) (node (node (lf 14429708439) (lf 1130537656284774412) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 9076861015148939018260) (lf 1613893) (lf 1613893)) (lf 62129722466349) (lf 95667175669776)) (node (node (lf 1324114368627269638) (lf 747687708499165220) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1504262753647902734) (lf 8707908128071660404772) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 7852433461) (lf 1835104)))) (node (node (node (node (lf 1106053) (lf 138550143057966) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 1130531060959739942) (lf 4094009381) (lf 4094009381)) (node (lf 64327403610133) (lf 7969885253729721565240) (lf 64327403610133) (lf 64327403610133)) (lf 7986667575)) (node (node (lf 1138699) (lf 138550008840236) (lf 1138699) (lf 1138699)) (node (lf 103916265447573) (lf 1130533264412213352) (lf 103916265447573) (lf 103916265447573)) (lf 2056413) (lf 3490059)) (node (node (lf 270353) (lf 85221278220296) (lf 270353) (lf 270353)) (node (lf 1400987) (lf 738668406630514702) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 3490135)) (node (node (lf 118757323341960) (lf 1130534357884059662) (lf 118757323341960) (lf 118757323341960)) (node (lf 15637995717) (lf 1062950674377408544) (lf 15637995717) (lf 15637995717)) (lf 9298240007367613317292) (lf 112159850332176))) (node (node (node (lf 4630814725) (lf 112163071557696) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1130531062167699512) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 8560262135479863541828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597305)) (node (node (lf 112709673787531) (lf 131954281152576) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 140754334613612) (lf 31339772698647) (lf 31339772698647)) (lf 6241820749) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 1130534357481406472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 7969822180245194080270) (lf 16980091053) (lf 16980091053)) (lf 6912794663) (lf 3228009)) (node (node (lf 10551816850382935736334) (lf 1062934734143586324) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 630859) (lf 1108013059601661984) (lf 630859) (lf 630859)) (lf 7584211053) (lf 9298023783451228373008))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (node (lf 4362461229) (lf 1071964473856475204) (lf 4362461229) (lf 4362461229)) (node (lf 135804653068487) (lf 9076861052532334362712) (lf 135804653068487) (lf 135804653068487)) (lf 141304224653533)) (node (node (lf 87420906365067) (lf 9297969755648862617644) (lf 87420906365067) (lf 87420906365067)) (node (lf 135801968320663) (lf 9076437670186895654920) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401323098144) (lf 3359035)) (node (node (lf 47832447049751) (lf 882790748511567884) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 9076897040647423164430) (lf 12819226783) (lf 12819226783)) (lf 131957033582820) (lf 3416479)) (node (node (lf 1315079681447600132) (lf 107762541953056) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130305886822541) (lf 8781532974780047196196) (lf 130305886822541) (lf 130305886822541)) (lf 140753663525096) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 7527082316872943042590) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 1130537660177088582) (lf 16308936883) (lf 16308936883)) (lf 14564384981) (lf 141303352131776)) (node (node (lf 1140973581) (lf 7896071254737473241142) (lf 1140973581) (lf 1140973581)) (node (lf 105565532897460) (lf 1107962482066194444) (lf 105565532897460) (lf 105565532897460)) (lf 133056612319460) (lf 3342661)) (node (node (lf 118208171532435) (lf 85221680873486) (lf 118208171532435) (lf 118208171532435)) (node (lf 1459221259950268420) (lf 1107967979624333334) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 139104127639757) (lf 112159850332176)) (node (node (lf 100067236438150) (lf 1130512369127571492) (lf 100067236438150) (lf 100067236438150)) (node (lf 925793) (lf 9076870031144286797860) (lf 925793) (lf 925793)) (lf 134706483601589) (lf 98967589650476)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1130534359494672422) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 9002983986652628320312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928259766)) (node (node (lf 11476770955) (lf 117659421818926) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 1130537662458789992) (lf 103915996881045) (lf 103915996881045)) (lf 2056415) (lf 3162383)) (node (node (lf 79724123619464) (lf 1130504670667014152) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548349) (lf 1107963581577822222) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 3440987)) (node (node (lf 118759605043336) (lf 85222083526676) (lf 118759605043336) (lf 118759605043336)) (node (lf 15637995657) (lf 1044942872669356064) (lf 15637995657) (lf 15637995657)) (lf 909359) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 1130534360702631992) (lf 7449468943) (lf 7449468943)) (node (lf 65426915254343) (lf 9003056050843736145988) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825528)) (node (node (lf 774698310208405636) (lf 123158993305676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1108016360619688046) (lf 34638307581975) (lf 34638307581975)) (lf 15101305037) (lf 3326245)) (node (node (lf 1243022085866012676) (lf 1107970729612066824) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 532543) (lf 9076626824669780443150) (lf 532543) (lf 532543)) (lf 15638257831) (lf 3244397)) (node (node (lf 999886538786652302) (lf 1130537656821645332) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15772246155) (lf 1108019656671526944) (lf 15772246155) (lf 15772246155)) (lf 7584194665) (lf 8855391997673941401616))) (node (node (node (lf 2617434119) (lf 94568603549726) (lf 2617434119) (lf 2617434119)) (node (lf 7583834159) (lf 1107993270875504708) (lf 7583834159) (lf 7583834159)) (node (lf 8191327264458147414166) (lf 1153056759033544792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 25636552814)) (node (node (lf 96217938927759) (lf 8855247898978539700270) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076626847213796245654) (lf 7231862342004387381256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214564942040) (lf 3522875)) (node (node (lf 10256777044238822162438) (lf 972862741059141644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11806208975238779568160) (lf 1107966880112705556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15906726059) (lf 3408255)) (node (node (lf 99517413499013) (lf 138004279394336) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464460) (lf 8781541981979301953572) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443662515) (lf 1409068))) (node (node (node (lf 1188959098322862084) (lf 9297978755151535980574) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1089971177462849682) (lf 140754334302278) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777879) (lf 3219847)) (node (node (lf 1140973577) (lf 8855392024062220468288) (lf 1140973577) (lf 1140973577)) (node (lf 1564861) (lf 8707691942095406694412) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3293511)) (node (node (lf 7896026205551422750854) (lf 1130494775464869902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369674949) (lf 8560172038198548529174) (lf 15369674949) (lf 15369674949)) (lf 132507057823917) (lf 138548129792016)) (node (node (lf 1035927981531652230) (lf 1071946881670430756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510190609) (lf 8707745999584586399782) (lf 6510190609) (lf 6510190609)) (lf 1135041812513980628) (lf 116559775957036)))) (node (node (node (node (lf 872488965) (lf 138550545711156) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1130538757541249062) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 9003056044246666379320) (lf 134704738771141) (lf 134704738771141)) (lf 1112522164304265398)) (node (node (lf 13624500363) (lf 116560312827956) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 140754334580840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728667) (lf 3277079)) (node (node (lf 1204243) (lf 1130512367248523272) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 7305649321597894688782) (lf 4094074925) (lf 4094074925)) (lf 7449944167) (lf 3375457)) (node (node (lf 1302683) (lf 1130504671472320532) (lf 1302683) (lf 1302683)) (node (lf 15638143113) (lf 1098987168514752544) (lf 15638143113) (lf 15638143113)) (lf 1080995317913796782) (lf 9297933711458680799248))) (node (node (node (lf 11074183301) (lf 131955086458956) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 891820488761327684) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 8560262136579375169606) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 918828891447050372) (lf 138552693194836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 140754334695542) (lf 101717107957927) (lf 101717107957927)) (lf 16980353229) (lf 3326247)) (node (node (lf 117110136283283) (lf 698139315498287116) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 8781623034677966864398) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3375481)) (node (node (lf 35736342749201) (lf 1130512368188047382) (lf 35736342749201) (lf 35736342749201)) (node (lf 6241755205) (lf 7305658340891777351716) (lf 6241755205) (lf 6241755205)) (lf 132507192107241) (lf 1294366))) (node (node (node (lf 10134560903) (lf 116558836432926) (lf 10134560903) (lf 10134560903)) (node (lf 7583670289) (lf 1130522267014070342) (lf 7583670289) (lf 7583670289)) (node (lf 9076798001593970114710) (lf 9076897090125446414440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640652350)) (node (node (lf 711647915559436422) (lf 8855355985369596788782) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953558581) (lf 9003074032256896827400) (lf 35737953558581) (lf 35737953558581)) (lf 843877) (lf 3506497)) (node (node (lf 12282159251) (lf 1130533258238197772) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 8560181044298291658772) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941613) (lf 3539327)) (node (node (lf 125356406513796) (lf 138005084799008) (lf 125356406513796) (lf 125356406513796)) (node (lf 909383) (lf 8560262117887677497380) (lf 909383) (lf 909383)) (lf 9224480056519836713138) (lf 1572928))) (node (node (node (lf 145136608681988) (lf 9298077834343338311710) (lf 145136608681988) (lf 145136608681988)) (node (lf 64325255864357) (lf 1130533263338471512) (lf 64325255864357) (lf 64325255864357)) (lf 1843417) (lf 3482023)) (node (node (lf 1140957193) (lf 8855392030659290234956) (lf 1140957193) (lf 1140957193)) (node (lf 2056381) (lf 8560262104693537964044) (lf 2056381) (lf 2056381)) (lf 7315693605) (lf 3178833)) (node (node (lf 12416376969) (lf 1130512367651176462) (lf 12416376969) (lf 12416376969)) (node (lf 1026937276964839556) (lf 1062939679260966944) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139104127590605) (lf 7084261372214724771856)) (node (node (lf 11611234443) (lf 1130504672680280102) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 9076861025044543668262) (lf 14430150867) (lf 14430150867)) (lf 9298262528114529304756) (lf 138550008840236))))) (node (node (node (node (node (lf 155655) (lf 116559910174766) (lf 155655) (lf 155655)) (node (lf 1053937981860438154) (lf 972868789379727398) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972369477) (lf 8781532985775163473976) (lf 48933972369477) (lf 48933972369477)) (lf 974903)) (node (node (lf 9731907717) (lf 105564659515436) (lf 9731907717) (lf 9731907717)) (node (lf 99517816152213) (lf 1130538760896692312) (lf 99517816152213) (lf 99517816152213)) (lf 1827037) (lf 3260681)) (node (node (lf 2214731785) (lf 698136016694919176) (lf 2214731785) (lf 2214731785)) (node (lf 1466539) (lf 9076861010750892507148) (lf 1466539) (lf 1466539)) (lf 16443580645) (lf 3424597)) (node (node (lf 14564139157) (lf 1062934733740933134) (lf 14564139157) (lf 14564139157)) (node (lf 14430036103) (lf 882806686598234144) (lf 14430036103) (lf 14430036103)) (lf 8855504637150434525356) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 123157516910646) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 972878684984377400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117540287063797563540) (lf 9076897063737167347768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815033)) (node (node (lf 9887797105876965343236) (lf 131953610063926) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857885867424645268) (lf 1108015258624950299) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321749) (lf 3178785)) (node (node (lf 12013707411) (lf 1062934733338279944) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 9002749776382260445198) (lf 16980123837) (lf 16980123837)) (lf 7449927719) (lf 3162467)) (node (node (lf 34636696838159) (lf 1130522263658627092) (lf 34636696838159) (lf 34636696838159)) (node (lf 127557845958792) (lf 1108004263508508704) (lf 127557845958792) (lf 127557845958792)) (lf 1974385) (lf 7084360451406527102992))) (node (node (node (lf 1006706695) (lf 138552693194836) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 1130531062973005892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 8707908156658962727000) (lf 119311441649815) (lf 119311441649815)) (lf 1711436585126035516)) (node (node (lf 3154239499) (lf 7527055302971760164908) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 639585916024897544) (lf 101717107859607) (lf 101717107859607)) (lf 6510321753) (lf 3375413)) (node (node (lf 1237015) (lf 1130494775330652172) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 9076861011850404134926) (lf 12953575583) (lf 12953575583)) (lf 1621357445551800420) (lf 3219847)) (node (node (lf 10625756967207516225552) (lf 90170355646496) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 100344827939107644646129676) (lf 7305793448880598712356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507124990184) (lf 105563719991326))) (node (node (node (lf 13355835527) (lf 6715398556030482104350) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 1071965573368102982) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 9076897093423981297774) (lf 6510288981) (lf 6510288981)) (lf 141304157569248)) (node (node (lf 1187857) (lf 9298023803242437673012) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 828739301008474124) (lf 12416639157) (lf 12416639157)) (lf 1925351) (lf 3227973)) (node (node (lf 12282159239) (lf 1107970729880502284) (lf 12282159239) (lf 12282159239)) (node (lf 55531042086981) (lf 891795194289324054) (lf 55531042086981) (lf 55531042086981)) (lf 68726792233005) (lf 98965710602256)) (node (node (lf 1324114369164140550) (lf 828752501791981604) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 794701) (lf 8781695104366632828964) (lf 794701) (lf 794701)) (lf 68727329169461) (lf 1966192)))) (node (node (node (node (lf 1138821) (lf 100067638165556) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 1062940781927301158) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 8560181064089500958776) (lf 64327135043605) (lf 64327135043605)) (lf 135805995245751)) (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 1071984265065775208) (lf 101716973625493) (lf 101716973625493)) (lf 1810587) (lf 3522827)) (node (node (lf 79724190736521) (lf 738675560167014408) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 828740400520101902) (lf 2056363) (lf 2056363)) (lf 15906676933) (lf 3211609)) (node (node (lf 118759605059732) (lf 1098963530759962638) (lf 118759605059732) (lf 118759605059732)) (node (lf 13356277897) (lf 1098979471933243424) (lf 13356277897) (lf 13356277897)) (lf 1957999) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 116561118134336) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1062950677531951160) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 8707836088069808390212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852466233)) (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 1099009161364930670) (lf 65424767508519) (lf 65424767508519)) (lf 8389369941) (lf 3195173)) (node (node (lf 1220629) (lf 1098963530357309448) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8560117990604973473806) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3309929)) (node (node (lf 105014031999119) (lf 1130533258775068692) (lf 105014031999119) (lf 105014031999119)) (node (lf 614411) (lf 1099008059235991584) (lf 614411) (lf 614411)) (lf 7584211049) (lf 8265060158517142978576))) (node (node (node (lf 1543626759) (lf 131956428636256) (lf 1543626759) (lf 1543626759)) (node (lf 3154485265) (lf 1130534361507938372) (lf 3154485265) (lf 3154485265)) (node (lf 122609976533143) (lf 9076870059731589120088) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345000124)) (node (node (lf 96216999387275) (lf 7822338316140471222316) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010591510958326464662) (lf 8707529810309797806088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 141302345490649) (lf 3391803)) (node (node (lf 10256632915856606773254) (lf 1130511268005314572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 882786895388737556) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3441021)) (node (node (lf 1315106070263595045) (lf 138001863180320) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1062970472097464516) (lf 7969885242734605287460) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7986913395) (lf 123155906297886))) (node (node (node (lf 7305658333200028598407) (lf 7822230222052832739358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1107994370387132486) (lf 12282388627) (lf 12282388627)) (lf 14564384981) (lf 3162371)) (node (node (lf 1140973581) (lf 8855301946572114755638) (lf 1140973581) (lf 1140973581)) (node (lf 516157) (lf 7231952416195958210572) (lf 516157) (lf 516157)) (lf 1876069) (lf 3162439)) (node (node (lf 118209782145171) (lf 137998239006734) (lf 118209782145171) (lf 118209782145171)) (node (lf 1459221260487139332) (lf 7305649325995941199894) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 139104127639725) (lf 116557896908816)) (node (node (lf 126456052433063) (lf 972867689868099620) (lf 126456052433063) (lf 126456052433063)) (node (lf 794641) (lf 7231952430489609371686) (lf 794641) (lf 794641)) (lf 139104664461525) (lf 100067101294636)))) (node (node (node (node (lf 1204363) (lf 117659824472116) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1098969578946330662) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 9076770962947600744504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 135805928128694)) (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 1108013062084804712) (lf 134702859460773) (lf 134702859460773)) (lf 1826971) (lf 3522835)) (node (node (lf 9731948684) (lf 882790748243132424) (lf 9731948684) (lf 9731948684)) (node (lf 4362575925) (lf 6125057700878335901710) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 3490139)) (node (node (lf 1269787) (lf 738675560972320788) (lf 1269787) (lf 1269787)) (node (lf 15638143173) (lf 1098986069003108384) (lf 15638143173) (lf 15638143173)) (lf 132507192090799) (lf 7527046280379342618640))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1098979474550980664) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 9076843027138708570180) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456)) (node (node (lf 918813498284261508) (lf 131955086458956) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 1130538762373087342) (lf 65424633159703) (lf 65424633159703)) (lf 16980386013) (lf 3162407)) (node (node (lf 10182981059645083369476) (lf 1130538755527983112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309039) (lf 7969876223440722624526) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3309933)) (node (node (lf 999903581552459926) (lf 1130538756333289492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128656552321162) (lf 140753863868448) (lf 128656552321162) (lf 128656552321162)) (lf 7584194665) (lf 9298113855443775946768))) (node (node (node (lf 4764917767) (lf 95668115193886) (lf 4764917767) (lf 4764917767)) (node (lf 7583686673) (lf 1130538759554515012) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571222) (lf 8781713156148537688168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640652350)) (node (node (lf 96217938911371) (lf 9297969756748374245422) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 8707601867903835865096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140752589668572) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 1044920335097200652) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197744825) (lf 7305649324896429572116) (lf 141300197744825) (lf 141300197744825)) (lf 16040943819) (lf 3441023)) (node (node (lf 98967590576260) (lf 129752774836256) (lf 98967590576260) (lf 98967590576260)) (node (lf 8707854107422429315212) (lf 9002902910864219226148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275) (lf 1425454))) (node (node (node (lf 1188959098322862084) (lf 7822284265248361283614) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 1044953871208480856) (lf 1482805) (lf 1482805)) (lf 15101272277) (lf 3350935)) (node (node (lf 2214731791) (lf 9298113881832055013440) (lf 2214731791) (lf 2214731791)) (node (lf 1548467) (lf 9002839847275296391180) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 3342663)) (node (node (lf 10134659209) (lf 882790748645785614) (lf 10134659209) (lf 10134659209)) (node (lf 14295801989) (lf 8707908120375079010326) (lf 14295801989) (lf 14295801989)) (lf 139104396091597) (lf 86871082516496)) (node (node (lf 1400875) (lf 1098968479434702884) (lf 1400875) (lf 1400875)) (node (lf 1513271053890715664) (lf 8560262118987189125158) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 1135041812513980596) (lf 117659287601196)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 140748629696550) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 9076843020541638803512) (lf 119311307415701) (lf 119311307415701)) (lf 7986913385)) (node (node (lf 7453250302387237781643) (lf 138550545711156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1071986464089030764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056395) (lf 3359007)) (node (node (lf 1543675923) (lf 972862740790706184) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 7969732108252646506510) (lf 8389107765) (lf 8389107765)) (lf 7986815079) (lf 3408225)) (node (node (lf 1269907) (lf 882790749048438804) (lf 1269907) (lf 1269907)) (node (lf 127557845958852) (lf 1107994367903711264) (lf 127557845958852) (lf 127557845958852)) (lf 1080995317913796782) (lf 7084333429808762830864))) (node (node (node (lf 13221666949) (lf 138552156323916) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1130512371275055172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788998) (lf 9002983994349209714758) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072701)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107957911) (lf 5239505895649074839560) (lf 101717107957911) (lf 101717107957911)) (lf 15101321431) (lf 3178801)) (node (node (lf 12147925125) (lf 1130484879725854732) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 9002983963562884136974) (lf 516143) (lf 516143)) (lf 16577781927) (lf 3424633)) (node (node (lf 53328528793617) (lf 1044920335768289302) (lf 53328528793617) (lf 53328528793617)) (node (lf 7315497029) (lf 7969741127546529169444) (lf 7315497029) (lf 7315497029)) (lf 141303419363565) (lf 94568603549726))) (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (node (lf 7583834129) (lf 1044943975603830854) (lf 7583834129) (lf 7583834129)) (node (lf 1777753) (lf 9003083094431732973676) (lf 1777753) (lf 1777753)) (lf 141304224686305)) (node (node (lf 783705509597364358) (lf 8855392014166615818286) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655861) (lf 9076861008551869251592) (lf 3825655861) (lf 3825655861)) (lf 1594336947366314084) (lf 3522881)) (node (node (lf 14429642899) (lf 1071941932861472780) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922748) (lf 9002902902068126203924) (lf 140750441922748) (lf 140750441922748)) (lf 68727060930667) (lf 86871082516496)) (node (node (lf 1026919682631049348) (lf 135247849324571) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 581647) (lf 8781623046772594769956) (lf 581647) (lf 581647)) (lf 2007157) (lf 1671244))) (node (node (node (lf 9731907719) (lf 9298113863140357341214) (lf 9731907719) (lf 9731907719)) (node (lf 64324987297813) (lf 1071975468972752984) (lf 64324987297813) (lf 64324987297813)) (lf 761939) (lf 3547567)) (node (node (lf 1140957193) (lf 8855401042256591503444) (lf 1140957193) (lf 1140957193)) (node (lf 1564851) (lf 8707836057283482812428) (lf 1564851) (lf 1564851)) (lf 7852564549) (lf 3211601)) (node (node (lf 14563860617) (lf 972862741193359374) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 1098968476816801824) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 7822131135164449013776)) (node (node (lf 15772000427) (lf 882796796832153638) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 7305793459875714990136) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428) (lf 98967723868206))))) (node (node (node (node (node (lf 155659) (lf 117659421818926) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 1130522264866586662) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 9002893914660080746552) (lf 64327403610181) (lf 64327403610181)) (lf 7986667575)) (node (node (lf 1122437) (lf 112161729380396) (lf 1122437) (lf 1122437)) (node (lf 134702322573477) (lf 140751985139800) (lf 134702322573477) (lf 134702322573477)) (lf 1810643) (lf 3293449)) (node (node (lf 2214731785) (lf 698139315229851656) (lf 2214731785) (lf 2214731785)) (node (lf 1466523) (lf 6051198666989325418510) (lf 1466523) (lf 1466523)) (lf 15638241477) (lf 3359063)) (node (node (lf 14564139145) (lf 1130533258372415502) (lf 14564139145) (lf 14564139145)) (node (lf 126458200121478) (lf 972878680487821344) (lf 126458200121478) (lf 126458200121478)) (lf 9298240007368015970476) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 131953610063926) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763625100) (lf 1130522266074546232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406036) (lf 8560181070686570725444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986683961)) (node (node (lf 81000834017446539126980612) (lf 112163071557696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1108015261108060268) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3211553)) (node (node (lf 14161191059) (lf 1130533257969762312) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 9076536752677232869390) (lf 12685058221) (lf 12685058221)) (lf 7986798663) (lf 3178857)) (node (node (lf 10551816850933027127318) (lf 1044920335634071572) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 127557845942408) (lf 1062977062656868384) (lf 127557845942408) (lf 127557845942408)) (lf 62129856946281) (lf 7822230214356251344912))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 1062957274601717828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 9003056061838852423768) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719085)) (node (node (lf 3154370575) (lf 7084360466799689891884) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 7969633025762309292040) (lf 135802102669479) (lf 135802102669479)) (lf 6510321697) (lf 3424567)) (node (node (lf 30238650327059) (lf 828747552983023628) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 9003083042754686468110) (lf 12819292335) (lf 12819292335)) (lf 16175145191) (lf 3375485)) (node (node (lf 1297089473536073744) (lf 91269867290656) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 130305886871749) (lf 7969876235535350530084) (lf 130305886871749) (lf 130305886871749)) (lf 140753663541484) (lf 112160789856286))) (node (node (node (lf 11208417415) (lf 7084333437505344225310) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 1130534361642156102) (lf 12282405043) (lf 12282405043)) (node (lf 1549291054346977364) (lf 1153056760509939822) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 141304157569216)) (node (node (lf 9346855575561) (lf 7822338320538517733428) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 1062926485121400844) (lf 12953526455) (lf 12953526455)) (lf 1990887) (lf 3260741)) (node (node (lf 14429642887) (lf 1130538755796418572) (lf 14429642887) (lf 14429642887)) (node (lf 1459221260487196741) (lf 972859988789952534) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 110016382146554406048989228) (lf 100065222246416)) (node (node (lf 100617059360903) (lf 882795697320525860) (lf 100617059360903) (lf 100617059360903)) (node (lf 925773) (lf 8781713118765142343716) (lf 925773) (lf 925773)) (lf 139104664576213) (lf 2064508)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 1130533259983028262) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632900) (lf 9002902921859335503928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805189939383)) (node (node (lf 80396297311661228071944203) (lf 105564793733166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702591025317) (lf 1130534363923857512) (lf 134702591025317) (lf 134702591025317)) (lf 1827027) (lf 3195149)) (node (node (lf 79724123619464) (lf 747682759421771784) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056347) (lf 1044913185855111182) (lf 2056347) (lf 2056347)) (lf 15906676901) (lf 3277145)) (node (node (lf 972878684649324680) (lf 1107970730014720014) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15638143175) (lf 1107986671322202144) (lf 15638143175) (lf 15638143175)) (lf 925807) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 117660629778496) (lf 10000343173) (lf 10000343173)) (node (lf 3154436111) (lf 1130533261190987832) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 9002983993249698086980) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 112709673787525) (lf 116561923440716) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 1130537662861443182) (lf 65424767508503) (lf 65424767508503)) (lf 8389369933) (lf 3227941)) (node (node (lf 46732801122323) (lf 1130537656016338952) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362592311) (lf 8781478919489890746382) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 3342697)) (node (node (lf 122606218043535) (lf 1071941933398343700) (lf 122606218043535) (lf 122606218043535)) (node (lf 15772262603) (lf 1108015258624950304) (lf 15772262603) (lf 15772262603)) (lf 7584211049) (lf 8855355968876922372112))) (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (node (lf 7583686701) (lf 1098986071620747332) (lf 7583686701) (lf 7583686701)) (node (lf 135804116066455) (lf 9076897081329353392216) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 87420906365063) (lf 8855355984270085161004) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925158) (lf 1098953083653980168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1153045214564942040) (lf 3440955)) (node (node (lf 10256777031044682629126) (lf 891797947766325260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575905) (lf 972858889278324756) (lf 4362575905) (lf 4362575905)) (lf 16040960235) (lf 3359103)) (node (node (lf 1315106069726666756) (lf 138001997414432) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 990904631520952460) (lf 8560181053094384680996) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577896691) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 9297969747952281223198) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1130538759688732742) (lf 16308953267) (lf 16308953267)) (lf 15101272279) (lf 3187075)) (node (node (lf 18143082831881) (lf 8855401025763917086774) (lf 18143082831881) (lf 18143082831881)) (node (lf 499763) (lf 7969822179145682452492) (lf 499763) (lf 499763)) (lf 7315726437) (lf 3211591)) (node (node (lf 100615985488007) (lf 738675560569667598) (lf 100615985488007) (lf 100615985488007)) (node (lf 14295867589) (lf 7969732112650693017622) (lf 14295867589) (lf 14295867589)) (lf 130307900154029) (lf 117657408552976)) (node (node (lf 126455515504774) (lf 1044925283906158628) (lf 126455515504774) (lf 126455515504774)) (node (lf 925713) (lf 7969876236634862157862) (lf 925713) (lf 925713)) (lf 139104664461493) (lf 105564659515436)))) (node (node (node (node (lf 80273610948740) (lf 123157382692916) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739125901) (lf 1130537658029604902) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 8707908139066776682552) (lf 119311307530437) (lf 119311307530437)) (lf 1112522164304265398)) (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 1130538761970434152) (lf 134702859460757) (lf 134702859460757)) (lf 1728715) (lf 3195157)) (node (node (lf 9731948680) (lf 1130511267736879112) (lf 9731948680) (lf 9731948680)) (node (lf 4362575917) (lf 6789140487533087719438) (lf 4362575917) (lf 4362575917)) (lf 9003074085041038983332) (lf 3539291)) (node (node (lf 253979) (lf 747682760227078164) (lf 253979) (lf 253979)) (node (lf 14564237449) (lf 1107993268392067104) (lf 14564237449) (lf 14564237449)) (lf 132507192058031) (lf 8264916043329066860560))) (node (node (node (lf 11074117765) (lf 117661435084876) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 1130537659237564472) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254295) (lf 8781713136357328388164) (lf 65426915254295) (lf 65426915254295)) (lf 2072827)) (node (node (lf 7527046280383705464964) (lf 138552156323916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 140753461534830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14832804045) (lf 3211559)) (node (node (lf 12147925139) (lf 140747891343368) (lf 12147925139) (lf 12147925139)) (node (lf 4228309023) (lf 8560172033800502018062) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3285391)) (node (node (lf 999903581552459918) (lf 140747891441684) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1679437) (lf 140753998102560) (lf 1679437) (lf 1679437)) (lf 925805) (lf 8855446040869469945872))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (node (lf 4362444817) (lf 140750642962500) (lf 4362444817) (lf 4362444817)) (node (lf 9076770979996205891734) (lf 9076861061328427384936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636552766)) (node (node (lf 96217938911367) (lf 7896026214343152943150) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8707745983091911983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140752589668568) (lf 3375425)) (node (node (lf 84023517546408279781031942) (lf 1130531059214909452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197728441) (lf 8560036929110215540756) (lf 141300197728441) (lf 141300197728441)) (lf 15772246187) (lf 3473791)) (node (node (lf 125356406571173) (lf 130852286480416) (lf 125356406571173) (lf 125356406571173)) (node (lf 1062970472097415308) (lf 9076689887159191650340) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577880243) (lf 1474612))) (node (node (node (lf 145136138895364) (lf 8855301933377975222302) (lf 145136138895364) (lf 145136138895364)) (node (lf 31339638579237) (lf 1130531064315183192) (lf 31339638579237) (lf 31339638579237)) (lf 15101272277) (lf 3416479)) (node (node (lf 2214731791) (lf 8855401031261475225664) (lf 2214731791) (lf 2214731791)) (node (lf 1548459) (lf 7969876222341210996748) (lf 1548459) (lf 1548459)) (lf 7852630117) (lf 3391821)) (node (node (lf 12416376981) (lf 1130511268139532302) (lf 12416376981) (lf 12416376981)) (node (lf 15369543813) (lf 9076861016248450646038) (lf 15369543813) (lf 15369543813)) (lf 139104396091565) (lf 6346391609265000529936)) (node (node (lf 3154485291) (lf 1107975678689460260) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 8707908129171172032550) (lf 5839167571) (lf 5839167571)) (lf 1135041812513849524) (lf 123156845821996)))) (node (node (node (node (lf 2483101701) (lf 112162400469046) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 882806692436803640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 8781713129760258621496) (lf 121510330671253) (lf 121510330671253)) (lf 7986913369)) (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1130534364192292972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1663131) (lf 3408159)) (node (node (lf 3422740499) (lf 1130522262853320712) (lf 3422740499) (lf 3422740499)) (node (lf 8389107757) (lf 8560027918612425900046) (lf 8389107757) (lf 8389107757)) (lf 7047274567) (lf 3490145)) (node (node (lf 1269899) (lf 1130511268542185492) (lf 1269899) (lf 1269899)) (node (lf 118760544960648) (lf 1044953867785797664) (lf 118760544960648) (lf 118760544960648)) (lf 131957436268718) (lf 7527055287578597376016))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 972885282054144068) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104419557713788950) (lf 9003056051943247773766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1711436585663037532)) (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 630578716770140168) (lf 135802102669491) (lf 135802102669491)) (lf 15101321375) (lf 3211569)) (node (node (lf 14295408773) (lf 85221546655756) (lf 14295408773) (lf 14295408773)) (node (lf 516127) (lf 9076770939857856561166) (lf 516127) (lf 516127)) (lf 15503777959) (lf 3449251)) (node (node (lf 53330676293663) (lf 1130531059885998102) (lf 53330676293663) (lf 53330676293663)) (node (lf 5167947789) (lf 8707610890496253411364) (lf 5167947789) (lf 5167947789)) (lf 141303419363561) (lf 95668115193886))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (node (lf 1369155862459154448) (lf 1130531063107223622) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 53332287348821) (lf 9076870070726705397868) (lf 53332287348821) (lf 53332287348821)) (lf 141304224686273)) (node (node (lf 783713206245908618) (lf 8855401021365870575662) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362543159) (lf 9076870015751124008968) (lf 4362543159) (lf 4362543159)) (lf 1892581) (lf 3547567)) (node (node (lf 10671546503) (lf 1130534357749841932) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922744) (lf 8707908119275567382548) (lf 140750441922744) (lf 140750441922744)) (lf 68727060930637) (lf 1179664)) (node (node (lf 1368103) (lf 135250333057056) (lf 1368103) (lf 1368103)) (node (lf 909327) (lf 9002983975657512042532) (lf 909327) (lf 909327)) (lf 8389566549) (lf 1736788))) (node (node (node (lf 9731907719) (lf 9298122870339612098590) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337364) (lf 1130534362850115672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761931) (lf 3178761)) (node (node (lf 2214731789) (lf 9298239993616737894484) (lf 2214731789) (lf 2214731789)) (node (lf 1564843) (lf 9002983962463372509196) (lf 1564843) (lf 1564843)) (lf 7852564517) (lf 3244369)) (node (node (lf 14564139159) (lf 1130522263255973902) (lf 14564139159) (lf 14564139159)) (node (lf 5839052807) (lf 1107975676205760544) (lf 5839052807) (lf 5839052807)) (lf 139104127393965) (lf 8264852992934283558928)) (node (node (lf 11745452171) (lf 1130511269750145062) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 7969876246530466807864) (lf 16309215443) (lf 16309215443)) (lf 2023543) (lf 100067235512366))))))
set_option maxRecDepth 524288 in
private def p26050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x368e1a082cd05ea0d626d0c029081204741b681530dc21a663a186989b3f0aac0f24c4f8a4e1bcc62745678a9a159a6cec507073d366e08e81529b3300d46404d97845203726bdc2b51ad6360c379cd7b0de5365602585269aab16ec6aa4d938dc601ca6c8c049189f14a4627407b99060c4203cc079000201ea6c7c2c703e13636010836c9b1716ec296859c9b1316ec6724d719ae2160268ec5cf0c8e17ca371cd1d0dc5361e01084589b0b173c3084d838a56079267ac53319e934a61558d2900f1360611781e29aff08a407145278a4e10cc1c04d7d885e18526bdc7190d7135e624883cc8c3714d430d8d7789d2168a6bac23103c535ce2c18d7189d217ca22cc4fd080e0db222bc457091e11626b7c3fb08a935b62e7851109d5358e204836c8de30ad46b142a58702053c15286f09ad7149c21d838085ab1c6434342d385a60bf416a4d69805a043405b4d6783c6359669380769ac7148402981e4854b1cdc34d42a1854a0bd41504d618962357e25e84d08e0f01ac38348cb82c6130422a48c79196239418f88c691970c6418a8317119517f601b81d48bef12c423a84d08b1717f427185f68b0f162c27085869abb12d432e84d49ab712cc1eb48f58bc2178c47a4d598cce135a6abc51503b9106620c84a09aab153c2cd4d53812202ca6a8c5cf0be9353e2e785110be9353625a86669a970d241a581f296730d1c1664b2d96722cb26a2cd4715de35145784b4389c2166a596cb2b165a18a45984b39967218bc3158b3c96732ce43168b429a9314341e5858a8e5f1b543974cb58a1a32d26a3cd4715fe18ac57d4d478c5e18b45814d458c522bd2109c0230426073a652c5cf1949350e04880d8816f024405b46198c6e19a230ac61509ce18626a0c53d03e5136625884b306f5135e26c848509ad1b4e3ad82f10dbe1b4a39fc2b90eaa1b1e39f86c69a7f12fc2684d3d812202d269dc19f016934e604880da9a6f07ec00b4c4f855a07923cec22f0f3930961a18358982b3094315862918293096612862f189d348e00f8d229a6b14dc2cc4d3380ae0e02698c267062134be310861f182134b617c830b043d34ae29c84ea9a530794693c5a10cfd349629c8ac380ba07ba3dac2290b3d1ea6081810915851e9e3da87a90bbe1e9a3dac5e10bc61ed2691c0491a43073c68fc0750d5b1ab468ec7450d011b0639c86c09a2f15140f185a10e4d1af63a186bc8e9f345c3a780748ddb1bb43a7c7430cfd1c063a787510e01346e009801501b534662ef89b28e0b1cfc38245d589d618e42ea84a09a2f1ad437681e50c0e0e023a4c52d0a9519de3a486770e3a132a39ec74d0c6a19e633c873c9a2b0c643204d138e861bb2688c48d093e0f3a687c1a30ee9342e18e864085070a0c2de850b0c8e19946548d0a8ba318e42e84d0b88ea17ca141c5bd0a16191c2c185810cce199419184b31a16134410b8493092a167c6548c83193e17d414183109a1b13cc1b54d0b8cce0c8c2cf8ca91906327c0fc85f5051e087a2e8c5d10941342608180f915c106e62f8864c817b058c26081b8817302e400680bc8dbb0d2436e4d07832e0cec06381a89a0b17b42f384ea9a070c7c2b286448db71c7c39086da836b066c0da4d01887e33fe38486a08c9f12ec3274cfd8c6e193432785cf0a1613aa339c0310a260d8614781da86bf0d84179835e8ce30024339867099ef01a467b4cfb8cb233e663a871a99ef113c29d838699eb0b140f84cf389ea073a678c2d108aa099c1fd814299df14142a546178b9e0b2430b426f84de0c42676c03f002d0a561fd84a0850f0a1c14a8310879314341e4837a8d2f1d1434b49899316262425046e98e321ba2675c7450d5933a62e786168d67110c30b46758cea1aca04ec19f01391c3e39b870e99c314dc29f82408bf70a1c28985d30bf51a76670869c99cf16341224ce58a9e1662671c53d03e133863a8871a99bf04e409f801699bb13a42fa4cdb83f2091266cc4b70849335e29f838699ab14fc0f94cd38dca1a4639c869099a30c941ae47338e721cca667c4b5107933362e785f2999712cc1e74cc98c6e193a663c7450dc51c1e29f81f08df31d44383467b8cf61be2662cc7d0e39330e38387510e8d1c2e390870a8e1319e43844cc18dd21c643584cbf89760f5265ec163032132ee37187450e5132e60cd819f01b532de2f0831d0c8532d62a78582996714d42cc4cb183f20902657c4df0c2532b665686290c562e1a656cb890c5a2e7a655cb8d174618bc5d44ca989ce13a42cc4ca789be13842cc4ca58a6a184a651cc750e8d32862c78652993f0c8c1ac4c7185d231c264ec2d7060a092264ccc9906a5326e0fc8224993331b432c4c978c42187c5c34c958c6e0cac2bf86509927187c30e8b9e99230cbc63c4c87990e0d4a647c3f7087d32361bc80169917099c644c1f9064e0c42643cc7d0db131e613282b88e4b05040c946dd833605840da467d8d5616863a186b48b3f167c27285a081c3030463c40df81be0044070466f8cfa1b7226ec66f0e4a1372642c58f0cb1320e1a186669903048c00b41b7833606da63fc3fb084d31f63a5874898f71d4434e4c79832e163c19f8659035231de3ac86a38e421a8a63ac7510e9d31ce17a82ce98e30c841ac4c6f864e0882636c74f0ea21b5a635c1970662069a634c3af0799) (q (ReplayFast.packedGroup 6 0x2c56133829a961714f40f74b07840213aa30dc3dd0c351bf6324858a8df710841bd46f189ca160230dc0510de22f1430d83630a861bec1ce8187178218943158bd71b8e2f52102c09304091bee028805d07223882378c0510de208d45e7845d01121bec316862717aa380c5eb46fb978233d45b646f180a2150c11a8bdd0c4637945eb461b8c362f3c1cd8bcc8c370e441c98bda846b014402e8cd680a308d470d8235162a1bc458d80510df62c743788b1b07362c7c2dc8397163214ac6d587271a2616840f1822903ca0a9c1c084f30e8a2c8c303861b164d1bee11a8b150de22c6c583852b00a22c2c2648cab164a2c7c1cc8b1917862c841de84f907ea1bf437d8cc71a260d9c2308380964b188c3148b24960f16e42db85b1163e2c845e18b228de30e441c9805f071a2c7458f8b190a4216e46d587290e4e331c2d08de9160e0e1c29d8b270de205d45844b7989f202340128211014e334c1b54b6f896217dc247842496ab329c3a44235846a2d541c983dd17752d561ee823517762ef41c68e2d177108d60448235030e05ec5aa839307ba2db607c8b6d1bea2dbc5bc4bc38a5a36225b7cdeb1bf21e425aac3dd046a061c5ef8235030e2f4c7154235846a0e6c1c98bd8846b0f740278be5178a08d45b783630722060c7038bc1179e2d546c04b6f97862dba5f2cbe517b92f86312862b164b2c945934bdf979a017c7104bdd9bee2f3a5e3c3bd1a192f0e5ed8bc30556384a5decbbb07222ef25e2cbc707222f125e3cbcd071a2f1a11ac17d02f62f6c5de8bc30c561484027862517be2f847068bdd07c208d42d68bcd03c60e342d08e17178d38b622e83631c570e745f2c05f07be2f941c386230a7614dc5f54bd3871a2f3c311862917ae2f547068bd29c5310241b44e278a06152a712c50d06f5388e0298d9e9c430f7c1c3853717b9387e1a1835a9c3b14dc1c34bd997b20f745e64bd987ba2f04316862717aa380c5ec4e1b82162c2a70cc4b108492f161cb8bc49c2f1c9c6d54bd987ba2f5a5e8c4f30b72151439385a11b712c967068b2496ab1adc2d08cc70e4e0f745e28b5509e636ac01486250b660db45eb862b17b22f442018dd517a9385625983cc9c2718945f0852103ca18ac2d08bdf0e4e173c6d58de10b5a2f72708c54f1ad92f961ef83870a6e2f92707c13b0255359e0128d669c1b173c6f04e0b89fa0db2704ccbb06cd381e290852b179d38160d88349069607aa701c52f1b093806136812a9bff136c1b54dfd892213426fdc6d10dc937e625f81b29bef18bc5e04df5979a13245bc4bd387be0f745e949eb93d227ac2504c9d868e32726eec3bf06d5373665d8daa9b7f36ac27980290e52331c1b64db9809e37326d7c52103c536ae27985449af716e42d88be48de71bcc6c14d67877e3432697cca91bc13476331835e995b12fc0db4cab87ba0f6c5914c918a7207ba3a7c5290e9d0a9602a82a48e9701246b347458a4237723a1c4ef1b7d1ce60cd8d1c8e43015c6d542838a9e0a0a38fccad19551c5e0228dcc8e2b16ac6dc471380923602388c0571af51bfe02b8dae8dbf187469741b98c6e06e20d4c19703510b6e16d8c908357065c0d541a7832e069a090c6df0241023e36f808e8d931b7c36446cd8e421b32336c7210cd91b56390871e8d131b5434446958e961a52345c74b0d151bde3a586f68da31ce437f46a98e721aa2347c7450d1d00263a1800889071c5c24146cf8e26120a366c71509051a56388848285e31b44178468d8d9e0bc2345c6cd05e1048634a8120811f1a34047466d8d16023a004c66d001135ce323850b1ae537ce27485829ac311a46b04d8380ae360a109c4fb042502f60cd80bc8c9f18dc3274c9f8686327a667c4b3199d04ae0ce812a8bb718e42ed4c6b837e31aa2acc63b0ab1193631b864c8367066c0d941b1833606c2328c6370ca10b2e03382ca99eb019c67a4cd580d6335264ac4bb192901460288057162937c618282ff059d37be1fd8450844f056400b422384460bdc1134ded80be0e1a6f1c48305e2378c38a4deb81ea343a6f4c0291bb5379e00a80b299170d1c6454de38e421b42692c05d1a4a14e411c823b1bc5379602e8d8e8d771b5435d4de383e20aec1884de18a6a18426efc2a71af9377611885af1a2d338e00a80dc85970b2c6714d1d9a9606c20f6c2c70a7a07b2381c74b0e0504d62888d1d0c8e100c6a782750269376e2798d629bb314f41638ce8883f01ac66b4419883e10626ebc40d06d9367e2908d9e81cf039c03a4d4180ce0b2c6a04dd58a16347234dc0471ba61a6c6cd4dd3803a01da6e8c4350701373e16287069b9b14846c04dcb80ca0e1a6e4c4f30a3616bc2a24d8f8a7a363a6e3c5cf1b8b14f43084dc38aa21282397c6890e5e15126e0c72f0d1136fe2da85449b7b1b8c03b47199a4e01c2343c68704be1c643614dbb896e109a398c7450e611a4e3a186929b73084427c83c30acd1ad635a825e9b6f038c6dac22904bd1d4600a80e28e6f08441e180a6800f001c0a646cb8ea21b2c178469b8d361cdc3424db381e208bc03c8d2703c136ae21a8daa9b63140c2a785bb0b0936ae2958dab1b5f0aac6c14dad8b9e184a216c3b71a7910a621484870859313e02b8c4e9b571bcc1c04da98a0a369e297854a8d7b078c13086b58d7a1ad26d2c2f7047d) (ReplayFast.packedGroup 6 0x11c725807505aa1cb40ab85ad1b56151461c84f11c7e31820abc2a515ba00dc71a8c411c9a2d140328091002e048c5bb80471c8a392c03a867f0d32168408d8d9918ae34e406e8e3b034208a42178daf02ae2fec727c2a70e0d38ee03280dd070e08a429f8e3a9c9b00dc72282a515ba011462f8d9918ae146c2d7823301e201d434182d50d821cb412f8dab0a8a081c61c84f11aae0a646304e4b854a384c56e4e45854a2b747228e499c263922722c2a515ba00745b180211872007c5f48e351882145462f83df168a02440328ced024a391406e8d390696366462b85ad0032146c5548aa70a8a13c463084210532162c0ee832b042a0c42724c2a51c822b72723c3891895391662f8d9918ae0a9456e80211872007c5f485ad003a2d8c00c851b01ca38fc63084f11c871514720c72d05aa01e271fc51508420a641bd80b103b938f66cc8c570b5e317a71dcdaf17f538e63148c4a9c6b0f6c62f4d99854a2b747098d989bef14046b140b78a020dac0e783b7040e02da6fac03f17b9366662f8d9907b631026ccce2b18be0a9456e8aa9154e019471a8001008e01245bb8bfb00f21a041c58cc7187236645f48bdd006e00ec5828df516c536660328ddd1bee2c145b180911b3138de106825e9c6b317c1528add1c6a2d8c00e80710cfe16842928bfb0d02331c715806515522a9c1c58c391bea2c146fb8be9006e2f726fbc2a515ba00742808d631bed38d61528add1c6a00841c58c389c6b317c7158065054a2b7403a86810cfe1a0c66385a10d821b442928bfb1c6e38d45824e379c6e00ec01e8be91bba30e271bcaa9154e0e2c61c8ddd17ba2fa271acc5f0a4a2fec71580650a6238d40f74d7582a610bc1c345258a4a35d271ac03518be38ac2d8822904be081c04880bb076e0fd45d784c91bed38ae7158b449c6708340534e318a1238be14681da9c5b0e2c6204e1b84f6386a715c3df18bd38a6152807515b9388e1db8e218a020daa70dc4ff03a137762808ddc875f0ebc2ac4e1784ce0b42709c107175d381e03a8e059a4e078a6fac3db1bea31026fbc38f189537d61c783bf162e312a6ebcdd718c137ae0338bdc9b9b14fc0f740ef81de2eba10cc2890431334e2dc8544854b334c1524be586d632ec2a242a598ae0a941cb8c391b9a16e46d582350e4e2c141c88c4117ca2fec58d8b451b9f01640868091161137361528cd318ae147c1c88c4099a70e6c1524cab804608340e74c91805209e40e84be580ba0f6c1ee8c5f0aa62d125f0c51303b52f7e133834705a12f062428454977b14dc2e24b23864e326a58fc14118fd2c760ae812a8f6700c402e8bdc8f3b14240ec478b99d61ca42a24007809a1a4c34c800701910a9604482a48ddf123c26846bd805614046b182790d771bac33a81d0838f0d440e342a598960a9435d86bd18ae2fa437785010f391bbe35e8c5717d20e6461c802b0f161bac33a81d102ea05ec377479d873230e23c5c02b06da10240ba8b628ddf308413c8b628d770a9462586bb18ae1af6317817b18411aee15286bb1882312c284817b175e30841a883db0992042c62f87910f1214b426b86630a951aee62586bb003200cc018802f005a30e45f48b63160a1024106878e8d770a9462586bb168a016c35e8bfb071a0e4c61c8c5709e614842dc8545046a1ca45828cc7012237a46408b628d7b373c610839317791aee1528c4b017e0e4c62b8b1f17f6373c58e442d809e08bc29086bc854b10b462082a50726315a10cc21903a90a962168c4100be0a9435d842f163e2f0235dc42d18820a9435d8b1f17f51aee2168c4116ee0a945a2804d18960e3461c84f301f21c1c1538da116c61e745ef442d854a0f745a242a58f162c145bb8c4b00b210b45fd80530dde310421a852b07021bd435d86ff184206045b1811d054a06846a1822903c51bbe02c838d072630e45918c56885b01643c58b05005a0244625855318be10b4620838d072614fc38380171872315c2e281ef068e09b42d782d103022ebc5b1812b021610241fe87b2885b01642a98c5f0f162c140168b7718962aa4553837d00aa10d4291838108ae1bbc6638be118ae0e645ee8c3917d21404015842d06d52f8662f85430b5e171445f478f8a02073c660836c8f17027c5f0878f18820e3461c83d1077e1e2a3c7cc4b16ee2f841be843508ae1e3a5f0c0ff175d1e7605f808103022ebc70281b118420d445fd834b068a1e725efcdeb175d2f76299850917b307c40f781db191607625ebc51503b52f4e28a81d8963f0e3458f4bd1806207525e2cceb05ba07425e0ccd717f52ef63178c56977718ac6304b6d805613d42a28729198e33ac1b581cf076e081c6b44b258c5e312a591c521164602440868b25164f16e46d54b258e521c9c66385a1161231041c88c4b1bd22d8c0c081751842388c5bb4b23960a2c862dc8234963f30e458d8b44963b18bc6104b1b8a422f4258cc389187216b46d543d78092374a1e8c3d109120f5a58bc0291c512c2629580570b42365c0f1461b8af217120f9c23d0a7207ca2a9c23d192108d66e68d6680a3014430d8e1a842f01546e840518c3608d458d8051163a0e6c0c38b1f162e2f8465540518c3601445848089046a2c6c21a878e82fb0b9c1ac40518c3601440be817b05962c7458b8627164d081610b85530409))) (q (ReplayFast.packedGroup 6 0xcd40fb843109920bc406f87910d9a128c69f41c782362fa427a8c5706c213b40e3411b84fe0d8408d8c410a6e0e1c239828716c6113463082a515ba0d8400380ef17f6012408d8c41056638e462b42b3854a2b741c5838f1872312c0108dbd08b10a1e13f811b18820d8429b8387050e30e41598c5718c616fc284854a85670a9456e8361000e03bc5fd8049056611cc62542b3803a374c3718dda850f046c620803f0a2a0e2c1c481db18ae312c3148c61051e391c610411b86c2046c62b8509038d04ce2068e0a8237046c0998b63089a31843148185189504ce08d8361000e03bc5fd852b054a2b74024801d00ee1a0433f82d50b421cb40f1822902660a3c63084f10d9504ce1528add003a331c34581db007e00dc61c8d671609046e1b0800701de2fec295827f054a2b740248aa9154e308415986c516c6007403b86810cfe331c34b85a11a261a2c6c18381054e10bc3158c610e4213cc61c803f03b609d408d8015050e06b40b9411b854a2b7400e8ced023604ca390c361000e03bc5fd852b18420a9456e80490d8a2d8c00e807705aa1cb43a582290d9715142d2859e850f003404b828703b51b162268bba84ff001c0308065188209fc62b82b306c203bc5fd86c5054a001c032827f0016076c28a83a08d8b0a9456e852b00920a341478b6318c2007427880770aa70b543968cd285670d8400380ef17f614ac5bb82a515ba012461082d305561c846948c4b08f60fb4451427f8a120d840e3c11f0e9103be0318552800f071c1528add168a01140778c390042393403a867f0b4239240038bfb04fe2fa401d8e311cb109fe1528add01de30e40108b45008a393403a8681198e071c72481851896116472e817716ee0b64675812d000e2fec55281cf03a20c6c1048db305620acc36586c504fd071e61082a515ba2d1402280ef1872008472680750cfe16840038bfb038e2ddc37f8d9f1882315c1c78190838f30841528add168a01140778c390042393403a86830d5239240bc8baf189613240e34e5d854a2b745a2804501de30e40108e4d00ea19fc2d0800717f6136c6c04e5b8cfe168438b4e2d8d1201e2077c2a515ba2d140778e2d054a01e456e4e2d800e2fec1528add168a19fc2d08e2d1cb31c5c62b4e2d9c5a2d1272bc01d1ac538b61ee8e2c9c8f18bc7234e5384f2072a724cb631c92394c62b4e4d9c9a2d1272ac445070d394e0038bfb054a2b7400e8b451ca3011407887191b71393615280ef15b939265a2800717f60a9456e80f1003a011403886810cfe331c2d08d8109b614ac620838f18960e2c6b18c389c8b13fc13e80711c531ab40e84dd7807638c2003cdd718ae001c7148c390a0e1d241b04e299bae315c00382a515ba2d14078804506c200847228c6109fa38a46108e4917d201c43408cc719d6074413e8b63030a11646254e29854a2b7401083611c521a046758e1b1c9939166eb8c57000e39141b04e4d97d2392628487489c8b14143a44e3d86c2178c3a4850518c138ee01a81429baf2d1400382a515ba03c408b8d9b8b721e4a6ccc515007e2f62592c1ef191607c2345c4ed0a2a144c6eb8c38889b00ec289829903b50b062268386857713d4655423b8a2a00fc1bd4239868231c2003cb4506c2001c62b811f8b7e318a003c5a5054a2b7407883610a7201140038e3b03de08a408f8be9003e13d403a86810d0633ac36081d105c2098208fc2a515ba047c01b803f160a30e403c868102a7331c6b3411f86c214e40f7823b045207c416c85a502a60bd416882a515ba047c6208387088a2c920a9c5a506c22aa45538229047608e418882a515ba047c620870704ce07547228078823f147c03c868305aa1b04396825f0a8a081c27681d8800f001c3838d98800f30841528add0b4a03c41b08539008a2aa455382a7058a0b0415d8b771c7a08a411c81e70622001c00c811f17d200dc01d8b0516c6023408e80750ce21a0208fc019054a2b7427a8c5f18820e1c21780750d0219fc675869919562c1401a8d9b16c5001e1898c21054a2b740788045154a0f746208387085e39245f4801f09ea01d4340867f0d0633ac34c86c1039e0984104800702a606940d1811f0d161b641a94e49854a2b74078821905122c140ea80e71c8b081c3434e3f8d82097a62fc51f18bd38f61b0853903de38ee0358d9987ba310262fc01f0e5f13d4397436198be366462b814f160a0d845f48b1989ea146c2d7878b1955039e00d804501cd0d861b08c4b1c760b543968c5f1b32315c28d83db163231021b0ce3d1c760b543968c5f1b32315c28d8dab0a8a30e427684f10c5e00fc6308361184138ee0a78b05054a2b7471ac0fd00f138ae00d851b01fa16b4397c72f00e9053e62f8d9918ae146c1528add029e2fa427a85af1c9215120abc3b706d5053e71580371c8a38d46208d9918ae0a9456e809100ca005c08d81571a72068471f80770cfe168434c8e3b085e05ac0a78b769c7f0a9456e804700922ddc5fd816b19ad055e01b8e3518820194048801702ae0a9456e80e51c7e011c0248b7717f614fc72683869c7f317c6cc8c570b5a146c1528add00f20b543968dab187219fc2d0852517f614fc1c38e3f1c9b05b43834e3f854a0e240c54157806e391471a8c4118be366462b851b054a2b747268b450122019400b812316ee) (q (ReplayFast.packedGroup 6 0x6740cf8ced1dc13ba600c8ee49dcf3b0c0e789409dcb012c0cf819b01c608f44a18ee38a563b2a76bc3c11dc51abe35786c104be08a47668ed69dc7127c24683d301f6084403782f9061608947604edf809214847654ecf9dba1ac2760c1190f292de66c9836a918b067c0cd823d01c51cde1e18b788e6b1cd4374836a8e630c2c18088c5048a08a476382f9044a067c0cd87371d9e006476085ab0e622404019803112963b0c4a084f904be073c768cceb0d7d1cc62d5821104be1afc3988ceb0e2a084c768803f00662432768c9150062279a760c49f091a257449482111da11cde46282291d8e006439b8ec31dbe13ec0e786af0d823b042db825e9d830c2c1808ec104891cde1858301118a091476382f9044a127c0ce848d033e066c67683d50e6e3b3e07280da8e6f067c0ce8ced0452006439b8ecf0b56067c0ce8ced00ea1a043418cc70d823b8a39bc19f033a33b400180790d021a0c663868f0d823b944ae873714953b962d58ee384be0844770c94b09f23b141b54edf9d8625044f980fb0b56097c3618edd85aa38d276dcdc100e93b5e0878760918b0be41858225118a3b5a76cc23301d6097a76bcec30fa53b4601983d51da2292a76ac0e31311231617c830b044a127c0ce848d033e33b41ea88c51d9f292c769895c9c5714cc0f748c5891a127c0cf819d19da0f54763803105f20c2c1128ecf042238ac1e18593118938ae10889151daa27f40f7853f0a6628ec521804b09de38aa76ac23111013b4e1088ed187861fc2767c19f0336038c1ef89389d873b3c76189589d9f083410889f09d9b067c0cd80e29d97067c0cd80e3197208a40728e069d930cc41a94ec7833a067c00b4ec587820ef44a54ec3841e2502760c0e519713afe0cf819b00f20eec07280db127106e625c83290371366629f806b1b313a8e0e08ea283af0a3c0eb4ebd8a1a142c2114ebb8c7615542504ea78aea12ec1fd846b06de3a9c2118eb998d2341275bc3fb08d61092750c2991d413ad62f485ef09d53ace5828cf9099505c61a484c102e206d2758c4e709be17e2757c3a7073e14c41c34ead869205840d84eab8982058c0d94ea98982058c0da416f869205bc0d84ea78a8e0e0c1ce4ea583521a7634e84ca9d4706f43e24e85867e3a12750c51303b9091e24083b90821090e12382ff048537c66f882409bb7195c5d782e11bb53a7e3018e7c9d3b12f423884d09abf12cc6af42b984ca0ae2747c4b51d1d3a6e2548cb69d330c94330835c8cb70cfc305865a9d2f018c0f54b4196ea068c5a04e799cf21d3274ac33f0cb13a4e28781d89d230d0c6384e8f8cc23322746c4af0c893a2e14885f48da7181413286d30cad3a262eb82869d0f18d45d786568cb7052c32d8e8598ee06aa673c0bf19cd3a0e28781d6954b12c4552459b8a6a166a740c2e906bd340e2578d029cff11842ef86349cfb0fdc230843e9cf712f426a4e798e0a104a73bc1e7167115ce2b9856909d539d63018e738666195a0bec34102f939c630286348e030fdc230860308261c0432b4e6f867e38f2640c32b190139b625984d09ccf02b47334e6b867e3212734c5910cb1399e05480169ccb02c42bf8d229cc712441e94e618e8e397e63a8b049cbb02c408c46a183be0ada15cc3370296181c0d582b90d8e1a82640c4b51901396603182449c9b178425786429c970ff40954e4983ce034411f4c818cba3202723c65d09ad38f630186569c731d1c65b4e31818e06aa709c74d0c85382e1fd84529bb7178c31a4d9f8c0a117431a4d239bfa0f4a68fc141053d32ae0318016990315dc6644c638c0a2eec5824c618af202c41124c57895a32da625c2910b15310625f86dc96ef182c1328b7695530d2c5544c39867e195c63b81a88aaf164c32c409b8136155c1da4c21895a177c3214bfb8b2620225f4cca30c852eee31a8baf8cf21d525bbc6d30cb52d8e1a18244968b182c32b4b058672181432b4add891e108a552c4bd15492aa60698cac954b11a426948a381a60912385c70b0eb11e461da84a08ea3087c0fe85808e97142c2fa872189d21602376c03b03a91b3619f81ab0cae1b2e0a285ff05a11b1628481d686b70d04173835a8d1b0124295868b80ee1bb41c0466d8a0232aa22cc509086300c40ec43bb808a03c403843ad99221ab403c43618056386c6608458869f018464042f1821201e2159c52b03c50a9665580fb1a3d0a1e0928272838f018c0f941c581220462047c3ad011e19b424182f1098e0d3c0e2411f80c21d440b9411b803e03ec68f82ba800f0a9456e8361000e03bc5fd804902362fa400f8e4b00ea0b54396868119d6331c0e3827f18ae0e2c61c850106da074408f8e3c84ff148427a8cd2838f0a9456e8e1304fe31040e38361000e03bc5fd852b054a2b7408d8be9003e012455280750d0219fc6638ceb0b42344c0e781d11b06078c1c0831b04ca0cd40fb82f1049e317c62b839518720f641b5836d07760fdc366427f9882071c1b0800701de2fec29582a515ba046c5f4801f00922a94625827f01ca01d4340867f19d6168468981cf03a2360c0f182170636099419a81f70d1a1b1c16e82b884ff312c62081c706c2001c0778bfb0a560a9456e811b17d2007c0248aa51c9601d469183d90d0219fc67585a11a2607446c181e307022ebc18d82650452) (ReplayFast.packedGroup 6 0x28a41148cd5054e0b1416389bd152a10dc34d411d826a25a4490810912aa067c0ce8153002e006429f8a4306ea27bc01d89a7139626f4727811c9397067c0ce8017003225541ba89ef0076269c1df853f05e21a046638b171caa29d208ec047023a01cc33f86991ae926de09a8969124204244aa8153093e12344db83cf14860efc07781130ed526de0e5854f026a25a40cf819d002e0c2c17c850d19da087c1b885850b7a2a624b4c38b033e067400b81cb071e272c6ca85c112d22a1c17886811bb2331c52b89f9077e00ec58b89b69b2b054c29f8e270395272e0e5850302a614fc49bc54b0cdb170449b41538cda24040a9849f033a123424d819f139633b400b83cf122a00ec1df8907071e365448e49cb8396054c76785bb0a9e140c24f830b05f2123410f838b13953b3e336890f02a60c2c1808241125208c41c58901093e12341e78915077e2242336c10902a6072c336894300923b3c75080750cfe16842928bc312b938de4f385b11c6d1c6602487188cdb04240a981cb1d9e2f0c00d819d033e19b400b803b1db6012403a86810cfe331c2d08525149626bc1df8b17071e29f276dc66d033e067400b803b13fa265c1df80790d02331c58b8a05871e2812336c01b0cda27f41ba89e28cdb006c02480750d0219fc67585a10a4a27cc3368a4a9d9f0e2c0a9c1350616067417c819f12aa2484504801b01f601240a98a4319da087c4f7820d0f06044c15284db1d95054e02480fb00360efc03a86810cfe331c2d0836b09b61c4c0f1815313011c6638c852492e30f844b84ebf84823b32750c01b0042252a745c5330a95337666e85829bb31a04675866d14ad2c6600f801b128128d601d8ea0931b168438989808c2f29f46e48a3e82a708a47664135931a04242dc813502321e4a09ac98d026a072c0cf819b0b4a042430b801b02a628d458c851f0096317c1ed83dd13e625bc76580e3047a278a58cc49f092a123424d89eb02362c64024804514ca28040778978991b28ec62f89e6946b150c0ce819f12fb33b41d04153931a072c09a86170a8606740cf815312fa27b467683a692fb046c58c8049008a29f450288c512f9054e0e58135131a185c2d28ecf191a054c4f9851b046a0e244f341538a86072c4c681350c2e32342e485a5033a067c67681531496146c51a854509e2293c0e58647033e06746768dd914a6189450f828f08f2162a6ecc4791ba928d676e872c82a728d40a98728946b37246d585190a3a28d45594c8d9d9e06740cf85bd1c6a1a0466389f919da359c52b4617821216944a98c8d1bb2250427a801f1d7e1a0416a8cc719d61cb40e886170712252a30bc5a504ea250400f84f505f212341b68dc91b56100c2f1895d0a3214744b0854f0b7a185c67e858a9bb306740cf850f19da005c4a58019007624ec75f868105aa331c39681331b9236ac4b0895d0a3a14842a789651286173c6954c8d833a067c4a78c8d0a3e012c676894b00423b6c6d54c8d9282253c62fc04b18bd26364c68915026a247448085b9046a146428e851f1266246451ac443070d263648081cb0616067417c819f19da087c4868b191252153c4c68a1d8b7a24da4c7c4431bb12636286819d033e161434bc371002d04d60e5830b033a0be40cf8ee1026a240448a850d19da087c4868b191252153c314892d126e191c2de858283e714dc672413588ba072c185819d05f2067c31786290c463a2c676821f0c2e04d44b08a3513ea046c58c8049008a2ab450a898d058e07ca30bc96513ee046c58c8049008a2acc50c88c5131d04d60cf819d19da04d46ea896913f2046c58c8049143904d60cf819d19da04d44b48ecf13f104d621085cf033e0674676850d05f20c1c32385f5053632342d285bd1dd20bc428d849f092a123424d868105aa1a5c396854509ea25044ca801b07b604d44f5811d0a7626e422786169dd325744f98ecf9d9e0aea646c19d033e32342c34e8b891a126c50f8a4f14ae294c2858dd50b9e191c74584249dcf3b9c29c853514313b9e559853d14213b861b185431dbf11741d34a1d8a16173c6ea8ab7143a3b5e2a78d2a9da7012c03b4ec58a620e7a6cac425081222ba4e5c3cf0b09233604281031199220e13c8882919b0efc3ca4731833e066c04280da8d5f3b3411e8edf14190dde28d823483971abc76381cb12b2123424f83d5148e0efc3ee43758cda1ac43748ddc8397256401f8ec3039501c60238070839700cc49280fb007e27c400c837706ea01e4340867f19d6344c0e781cb057613fc13a8a8915420e2c1ca8a6114f236542fc85cf154d029e04680eb014d1abe17c830b044a3b1c35787310422127c24688cd07a60f040818ec0919b1cc41088033119a272c07f80830ec12336246849f00660f5476947318032127c2468901006600c401783d512963b0c4a0873112aa3b141cd893b1296123424d8953084a1024466473199e61ac43748bc68d5f3b1c76b873112aa1abc00c819d033e33b4084894b178e38b671686ea8e631cc476b8ee1129e14dc763849f033a12340cf83d30b6e1abc676803b12963b1449d8387071e3adc4a9840912d216fc47d46af9dae04242db806f1d8e006417c830b044a3b0c4a084fb0d5e3b9a770ced70e623b1c7748939003203c402580750d02331c6758ee1128213ec7734ee18032)))) (q (q (ReplayFast.packedGroup 6 0x25640ce819f006e005c0368375138101b63498a61039601644928147141a1a4c53081090e222a9c03c8147141a1a4c53083db153a14d4036852b008619fc16a85a11a261cb40f2838101ce0a9c2178a8919d216e42a284f1154101b61ba806d13810dd63498a6100c2072e1ee898480db00244ac8037091a127c1e68d3b01ca291c3498043028e05140368985021a24941ba83a10a12072c0ed406d817e01fc036469380d22704032898500be24940218147141a0c2c180819b047e08bc42a83851126052c6d94147828e018c035808d1309072e0108dd7051e26ac5508d930265072601b8016828f00244ac80c9833e00dc0ce80168013027c0048985028e032449280fd0012261404f81cb0036012403a867f1a2616840cd806500c229844e0852b1b060e040a587ba828f2834031800281cf066c1c5839514c229e42958d831ba20e040f182a7138210bc114811e819300244c2809f12a900260ce819f01da002449283dd14c2017c0e44009813e0024001806b011b0f745304009811a03b40228a0d0192270400d80e70cfe08bc00440c9941a032407683df153a01bc05f809f092a12340cd83dd018e29840348537070e111453c811113aa1344264877e819301141ee8a6119ee001c2948e0501cd002634985a103c203240a3800892ab01640e5494f80ca3b324a5c00b01c525066fd836a927f13bc2a2493980c6038a49bc19b0232037a480c78707be23361ee8a648f1701ac6e64787893e1254246849b13120f6c4bc46c381fe1d7a2ceced104bd0dd650689c114c228b42958d28856b0be418582b5044a03fc4928901042204643c142b58b3a000c1ba890500ca018c0308503121e0c2c1808bc31252090411882b50a5e24da35ac2310d6a14922cec00306ea2414032891900c6243c29580611212240407f80431242167411889290b721c4411a8933122a14d4361854f1ada24b42788cd30e4e16846898d831bbe0e02361c90101fe127c18582f9091a089449283d304220f04760459d8b3a241215ac909121e246424a8301060e126c49982d708b610ec15a88d68b3b1f54068875e86eb000c1ba8067121202fc07f819b021e343c4854375817e0c2c180890f047e08bc07f810f0ec504d621a868c81ff04d4001810501fe03d44808059127104d6001893f01d603ec4b58059121504761df8025041a1404051c1cf19820daa042c2bb09ea1e2a001c0030b3a04740e5808517862552042c375023a03bc001819d033e028c2dc893901f206740cf8017026a252c017893b010a363c4b2851d1b7e10240c38952810b00bc49d894105f20c1c4a3829b04f202143c3411d800606740cf80a300060dd4361811d093e123409a83cf06160be410f8ec7005e253c6e6822912ba040c4668a4313ce292c71b8ed1057525764ae894a929f127c24683cf12fa233435fca871475047608e80311d8d047609a811d033a067c4a786bf002e00bc4ae820d13de35ec1bb89f292bb25544ae893b0b72146c6df84090722254a4a7c37d12fa08341ed89f2823b04744a546c386160c041ba8533000607bc36182449287021400b47318b82152a1bac37500061b0e0ce819f0e62005a35fc49f092a123424d894f041a27aa34bc54f1b150dd634b810306ea000a0e4c1c9002d1a5e180830b047e000c4a1893901f208bc0ce819f002e02143c24135833a067c09a468787ba25d22cec10306eb3b1c0e4c0850ebd054e18583011d7d04d60198016823b08344f340a38062005a001c9b719aa072409a811d02a6072c00180a3077e253c34b897c814728ec02583db07ba292c4ba854f0b7614b42ce823d1dc627f2001c1c9136e33541f38109076e04d408e81530396127c185819d05f21254246849b033e33b410f8db112fa1a1c4f58a65041a0dd435f86c30d1e0b5403a800301451a1e24f8495091a126c0cf819b00960f6c1ee89f313120834071807504521a1a4bec97d129d33560ce819f163233b475049b783920edc09a811d02a6072c185819d05f2067c4808919077e2454676821f1b6226da0e4c1cb026a04740a981c91786272e48c89b787b624a21bac19f033616c476c825f1afe25e20e4c109026a04740a983750392253a4bec3db12b907260ce819f039225046768ea107b6257434bc3dd1dca24e20e4c04b03960c2c17c81c9003e087c03a8681198e38844a583db12ba1a5c6d84375826a04740a981cb093e0c2c17c848d003625f40e48375043e26dc1e78a3b1b622a1a4dbc9b712fa0be418581c9043e1a5c3f8497d826a04740a981cb093e0c2c17c8495091a126c4be821f13d60f6c4e54a99893e0c2c24a8301091a126c0cf819b04823b52543c3db149526de1068207039604d408e8153136e0f6c4be89cb93e636c46888697833a067c34b497d893e0674246819f12f926de106849f033a12340cf89e912fb33b41e787dc92d3006c34dc10900e5054e0ce819f12aa054c106869a82a725544908a5d021206740cf81530d3725f44f7415382a6012c00d819f03360f6c03a82a5151a1a0426d868f014e260476580e3047a28220a9c04b003606740cf819b077e290c67689ef041a01d434186c107ba0f9c6db8980823b04d40ce819f02a6005c00c896912aa248408489b7151a16c408e8ced007a27bc4d3820d071229d417886810d0633ac3608e5304be) (q (ReplayFast.packedGroup 6 0x4242a9898100ea27bc340867f0436331c2d080bb1b020edc6ff41c98396044c0ce819f0c2e07244f74617822605fc0e58a0900920f845218021118a01d433f85a10a4a2a3429b8681198e14042a98035134e358c4498a7482ff072c08983e11486185c349806b006a00dc4d389ef0a0223141d687171452011c4de817f00f229d43408cc71cad231607280f11972260238bc1cb02260f8452186170d2600dc4f78501006a269c010800900ea053c3408207198e33ac1b5836d026607441db8403152209d405c850b0bf2162c27486470b0a01ac03785c90d7f231408b461787c226122a9c3e114861404010819f021201d40a78681040e055e663815701750f86004819d033e143401c83cb06f602ec69d8207043603944f7801f0aa62824349801714ba010c031806700ea26044de86810cfe33ac68981cf07c235ac27f8a8d152a3b9c4ae4553803e0394037804900ea1a0433f8ceb0b42073c26d84ff0e26078c54889810452106c4a783a484ff01243a241cb8aa6044c35f827f001600e401a8037039604242dc8717118a24942798e411b9236ac4f989af0a3a0eb45598a311c5a37240998de9155a263c30b492593ce13d4525851b1c851c5e2dc8039021200dc01a8009124a279c4ce897509ea011403a868105aa33ac39681d10a8a09f428e851b149e294c38b8a4a924b16e40848037006a01bc0048e2d1a1a0edc08b80b9040e01e434082d519d61cb46798dc91b56265428e813313e627dc4fa87178a9e173c2858d2a8397042403c811304fe00dc01a80390d7e154c16a872d0e2e072c16a872d0d02331c00489fd12aa265c2dc854f0a6e04cc6d58a150a3a142c50c85cf09d5072e16a81ca8e2f279c4f184f30b7214842a2427f8d7e154c0898009033a067c3498925076e0f2c084827f12fa01d4340867f198e168468689fd0e2e005c032896e84ff044c35f89250212154c349827f12fa01d213fc00907960edc34082d5198e1cb4686827f13f925f60ce819f12d524962a986bf022606740cf80bb1a76081c072892519e61ac416a807512d7010c00b49259a760394004819f0176086c34989e30b72012429080750cfe0b542d0872d0e2e36bc6d5896a8d7f154c0898009033e0064010801f003a1afc28683cb06f602ec1c4821b13da24944ca496b92de08a44a746bf8e22279a2a9c11300de002435f85530032008400f801d12d6067c05d821b13ce2654286837b083a0e922a9c97d021226846758985021201bc004849f092a123424d819f0a1a0f2c1bd80bb074a106c103821b19e627ac4fa804b0a3e13c42a98074930b01bc1d0497d8012153c0058039006e25f44c283b7015e26ac6638d0d1476279c08485b918bd25f601b80390016127c24a848d0936081c05689ab19d633cc4f589e712fa04144e249ab93561a0403b49ab833e066c0258049008a28044bc823d01b1261601b8035007202e4072898513431a0403c4985801233ac4c2899d191a279c2d284f503a2161413e850b149d26166758cc7001213cc1b6840312fa26844f4813303a229a413a850b00f217e42c282d50b9e16943968a6d0a3a36aa4bec04b00ea0b5439689c08d7f042435f472f801632e235fc1130d7e26ac4c28a650a3616bc3978e411b911cbe004819d033e28ec01c801712fa010c39749858012067c02580750d020b54675872d07b626dc4e08a4b130a0f2c67989d5840e02ea4e0c51f164d26de28f8039164e292a4d5c009033a067c00c8021003e26144be83e1195625ba4bec49f092a123424d819f13d625f451d4985833e292c4be89f292df067c4ba896f12fb0f2c10d80ba92cb012400580191d951afe4b2804902261afc4be800b003201d472d8a9892fb1afc532806f0012067c2dc8c5f13e6086c05d896b87960e8235fc0490012067c2d785250e8a1ad435c84f3040e0b5403a801901760f2c35f4965822600245008a110b5e317c38889e2926f000c185830100c6090449b41138006044c4b280d10d852596089893780de24da4aece111521044e037811292b31e0c127879292ab28245088dc913f9044e08986c28e2300dc38847318a061cc20f6c30b060207b472c8d8e924b108431489f4912711cc1c3477f82d20632388c50f04360762357c00b005a000a1bac2f9091a161c2c2850b0c9906963718dd281cf06946f1408d86160be40cf80b5017200dc110406d806a02ca004c0e7130a02341ba838d01ce01b4004895906160be41108117028d1a4e0ce819f00d6005a1bac06d091a127c1e680e7001225641ba811706160be40cf802d044202ea1bac48d093e0f3452380e7130a01b44f8800912b2051c69d8207005a24940798045029f14040158d2081cf06740cf80e700ca053c00b41cb8e5a09fa0a7c0e700ca01b44f8800912b20c2c17c8221028e0434492801f01ca00e401a8a471356140403c868105aa331c3968e5714f20e3c54486af1b922a72073c06d13e200244ac830b05f208840a3810d124a007c072819d033e2984073804b00ea283433f80631a26005c01c8035148e0e844d58501075a28b467a89c101de363c6b5814e81cf00244ac830b00da0be41108147021a24944f8801f01ca127c246819f00ae14ac7658075001619fc16a80bb0b42344c39683cd01ce09fc5444147893e12340cf80b9016600e41e6406d8012) (ReplayFast.packedGroup 6 0x13c6c0412183320482349c33916891a1e0158e208567015c15941d78a26075a099c02902650b0629b82c08cdb14240ed4219806e086230bc345195917e660a861d0c4a188c60941dd8a1e07720a9c51102a5166e01f8bd28adf0c947474553807e355a28ec33f18f631d428e4529868a3aa228ec49f034e17fc0a2845489d312fc23b84d2893f0cfc32b4483865205042f8829e88b731ec63a81a7055e195a1d6cd01034d0e0617f82f304410dd632f8cd08593132c67c8656856b117c64742b1875612ac241427d82c20d241664233848209140488caa845b0c64610422b8afe193a0eec037043607720e5c50b1dad07266a581b4832b01246d74153807a1bea0a4c50b1ae1044e13e81d0814701840b9408f80c2038a004c009011e028c48e8495091a242c26884c90fc5028e35780811d8d014628080a2801300241c88050801301440478009056a0e3c1c48921122a16e427981130d26006401a8037120e24340e4892d0a1605240a987291b921514494851d0a9e34ac2e7893282a7331c6758d0d02fe0edc10380b8829300240478051071224541c7892109e6044c3498019056a00d44838037121a0724496850b00d616e40ce8e67015e0524494851b1b9236fc394840319d6074413a858b0bf2191c27485c906e905260478051022601ac35f4113871224541c789210b72243c2908b1b1b56241439380650b42044c29b894f070e08a422281e300a62422089c06502a501460ca819d033e05240e583970d5e014452e801700b20f744c0405180a208ac004819f0226086c059411381fe366a028c30b0602014400180ff1a5a01fc02e805912b208fc3c2405180120c2c24a83010936067c11580b3016a081c1db856f1d8e017402c805b022608fc2cd845b00a213d405186871475028e01580a2845701fc76341cb8292065404789210b721f920e4c13304fa1aea0a4c08f0292246400483db143a24a20a4c149000601fc3614149801200b40448148832b023c004839b0cda023c1cd89cb0a5a1a6a089c30b06020904089417f805614040e74149833e02cc2bc80b48227066c06f8900811f023c0e48009033a067c08981950212052438889e9003e0eb453285b102fe28ec4b581ca82ff00240ce819f0796005c05d804300c6081c03a89790d0608cc71f4149822600243888195011e28040248109001205fc4f4801f00ea19fc2d081488397007c03a8681198e067c0a781cb1c4106560e4819d033e005c089817f00120e2c0e4869306160c040218065047e08ac3888194845714c46aa4195821206540cf89f31496007c0a78075040e1a0405d8cc71c4506560cf85b1032a081c05d83b70456149435c82d500ea0f7c01089748457278c4fe801f1b2638820cac6b513c6053c4fe41498a4a2f0c532408f839205fc0ce808f003600740a48ea1163224ec1ca8dd712a6251c115814305320652115c17f0292023c00d801d12763a841ca89531632375c4a38421032b18b44b04149801205fc0e4808f003a007c01085030292279c4ca8109072a0f2c4f6837b080610844fa819507ba25ba0cac04b033a066c4e284c900f219fc3428d130e1e149c23389f70c5a10bc21a89e513720184164817282931c44004408f875a185c1be81c9011e24040ce819f1955023e04f804b06160654180819b0482154c24f80bf02a6037c03080e500ea1a0433f86830b42344c354852907020f6c50889c30566360c21c822d04560ac40a4814b011e19c21d6c17f0a5a0eb234dcce50011185e004817f178624dc24fc49f092a123424d83db07ba26222a9c5230a562842294c9d70a4a271a0e5c3b713a90726004817f0392072c29485530b8229c41ed8ab68aa714cc71380088a5305fc0e58533075b362400441cb83960724004817f1786002c5008a1102a625c20e5c1c9001205fc5e181df0032002c0a98787009203c403a867f0b42149446641c98016000c0bf81c9071e01242988037006a00e400c800b0012140c0e583ad132a042403a814f0d0219fc1038cc70b42388429283b71b6226ba1d6c049006e0064004869b0d0219fc66385a10a4a04241d68e5706d627b453e83b7029e081c6d843ad806e002426d850103c627cc0f6c2291aa9072e0248009133a279c0848dd30e32391433f8a4b149e16842a784eb0b9e294c29487131d9625d20e4c10902fe002c001803703920e3c01c8019039607b41d680790d02331c6758553143e37dc4f245538016000c01c8035006e0be4183829b0936123421280190012154c4f38133162e27d41db89f90b82191c3a54553801209847298e1b040e293c52b83e18b8235ca1d6ca3f13da289428083ac84c3140464841ed8936002c004849503d9072e0bf800b000607240048035071e14c424a849b039626640f6ccf5178607b422a8cd68397002c0018037006a265401c899d0a0200640bf800900f21a043418cc719d61b0471081cf076e081c6d8800b000600d44d785b106160c040e5824503dd072e0cf819b01c608a44c9835104c107260bf800b000600dc01a8039003227f44cb89e30a02042403c8681198e358c502417f8226072c1f08a43004205fc50481c914ba154c084852b009201d44b2898d0cfd154e0e5817f1412012408980090aa61c444f741c9839605fc504804902260f8452180210012067c0e4800b00ca))) (q (q (ReplayFast.packedGroup 6 0xb9c51f490182822402684c10b1a11358e00f8ed295cb0cdc57249558272255241cc4a91071155e19e855689d312c42744113804e044a6abc5051d150b0603482c09aab0c2c004855b05f20892073c19701cd02de01580b696ef0ce45bb46d386721b4a3a7c0570e9d352e1998dda84e306741384cfb99f6132a6a1c31f0c8534ee68187ee9a5b1a4c438469d83a61a72694c011001602ea690c4650f91100609b84009a2314441bd4acb820e03dc5654abd8212040c55e4d0f8022002c0594d018a7e13aa485c3cb121533e6165845099d303e40848ac48407080c2ac4ac781f204245634ce78652194214ec2fd05e60a7266ec47907493366254877284d3003c134813b13c932461fe8c9099af129c3b54b1d8a1e1622200c40116392c9e66b8b270fdd335e12b8cd5849a20024ccc169133133462828509053933066368e72997318144114ac182062b02655c3291d6a1942642c10b1909326625d83cc815f02bc00b4c9184d2383a58ec269163920f625484a71079323e3ed81c10ebd17ae2f58426991b1f6c0df87ba95c312a425288448bb700d42ed4abf905606fc3e3490b8a1a242a34ec13d00810a2618b83190ff503b614480ed01e62afa144cae101fa2b120d3c69d034d0a061448280990f05d40da48638a3615123bbc77710c532160818109157d317e18282f7054523c6231846511e13056134813702552f4e0b1847308a52d0e7518769037e1d72494c4a9094e21ea442cb431109219e494831090c7218c433824d0ef522164478bd311092d0e5a187849827139c26f85f290c315241bd48598eea216412888548ef308b418c8c868eef1de443082510eed1de612582570ef12f4e1268788968b119443c4b1986623a923c2cb190f092d0e12b8b2784a2220258cc24b0f052c5e009800b02852b960a581aa956f1d242968b429567328c32243d7832a349c1eb40d98a2617d2051c0d90145272e00689ca955b003400580da81b3005400980d884e7175c1394aa79cbe38e219ac1f706692a86173835e953b052c285496b868e25aa548c56115212a6618c86448bab14ec2ea4a95895e32da548c5e10c812a362738d7684570cac1154a8986560c42543c50f0b0118d630384610c6929f600a801301b929e61bc80408ba7174c2fa45d98bb210041394a7586663262538c10315c909c631c8271062129b600a800f0169055618a8a5c82a3025c112400582aa00140a84a69863a1d2a4acc54312b1299601680b494c309b4168435d86460d7252ec333148d295e63a8e3c83eb18140fa46a185ee28020fac33905ba09940cb849f18721b4c3aa80bf03ea1b1c350823e94a714c42754a4f85ea0b42525c0351bce38ea1bac34506e9291e1708352866b0cd42c88b76948700d46a94a3f82c2368a285c3390c161cfc349427d8a1633720f7cead02c207bc13e4a3b84da0c42518c1f9193628b611080370cd925ae63d8c750d960c144b54a29994638f2512c5050a96139c2fa4a1f8a12088a50ec32f06a525ae19f896a8f1f0cdc3c74a1989be17d250ac03f17ad284601b8be0941b270c3354a0986860dd2502c33319092806122824100c634e24fec3290be212e432849f9867e06a214dc9e500620a6a4fbc50513eb17cc4f9c4e70a9527c61908c2493df0e0c1d249ed98da2c124f5c46b07f61d061b78cd88d931b243a049e98c0a279e0608c3893cb0a6c4e381d893c70fec23584b706de108a2c1c4e50b05275e4ea8067047d243e31c890e93ab091411f853903e10a5625b82949397002c06e45cf8b9e32bc2f946cb867e31ec63a86ca938f0a6c289829e938b0c7c61049c3897615d432849c19a86002c6a94687877a1a1a4dec53b0c2526e630383f708c2052c21f49b7868a31c20f7c1ef05a126be24c848b084926ae2a385c4934f016402e823e9343059473b499d86f608ec01c821e932714bc4c9861293130cfc4c4499984ce0b324cbc231176107be29e806303dd265619e8e3c9327138c2a5498983f208fc65880bf0b1a26240d4498f80ba2c2a4c6c05d03e1262663b8e94930b09a4091829a93030c64321497d82c606324bcc2e50efd25d62bc8222920317c4480464f8aea193a4b8c039084925be02c8061031524161988904918b23143ad46cb893e1b2c0d3496b9d2a339c0d44965817e09124b0c4851cc5257631d81fd062125662c685c488b7116c462422782be089a4aac1591c95254e2ee855b0c8124ce239819081af035c499490d836e02444864907896e241a4a7c36f07a1251e150859b085124fe2068dbe9277153c1104937860a0bdc14e493381aa005a2edc137002d09ae13585da925b0a7414f803b03b120e62578838925309a400b4787896e0dbc3c38422924b026404883ce92430504480491584822454122424983fe092248ec039074d24665838310922b018c0f8490f84d60c42466c327119924360da81b700c20372485c03906f524261d38ded0739241e1b783cc920b03040d4490186de11e421448cd84420a061408310918b19bc1a9489383fa15623c7c14b034d1e1e24b83cc8e97157c74647378b36076401883a68b2b16542cb84ea88ff148449f424788fe091a38bc04900ed1c4e25a8e648df700ac3c746c38a3e334a35fc33d1cd1044e27f81128d77007403840eb81d61cda357c0231bb91a6e0148d628333) (ReplayFast.packedGroup 6 0x122c24c8743089a060c201842306ce00941df836908d611d43708cc7116222cc2d087290c0622b449e85bb0a3e0fac11a493d8c7618e431b850909d614bc2a38581000d22b66c488ad0b772a5c6e286151af6282a1b3c743089a126424581830846100c71686390c6e16ec55d893d0ab60ef41b3846b08ea331c45887290c06362454d8a970cca37842e24d898a3e16cc6d5493d889a16ec55d84030c7624f4717828d09be143c3768a8b040e16e436187290e56331c360836707b62a7c1f48db50b4524f622689630b763624388893c9b1328bc3158a8a92c72a8c3888962957713cc27e8a928b77100c22688ad073616ec55d871109fa2a8a55dc5bb0e22249c0258a3780423632456c5090c7618e431b83bd08d611d427588b10a5e151c3018665157522661a888ad114e159413143c3804a0f0a0c1c7431c5a060c1de83bf146e22624e3c5090c7618e44e34d1987b62a7a51bc5090c7618e42dd8711138f0f6c54f895b8a5a13aa2ddc5090c7618dc4ad85810b7626ce1ed895e91330efc1de844d113224f42268711145e3624545493d9292258c315895691330df40c2839c83071d0c71688af113206147168637116e177c3a188991c5a11341be893d03060e824d8c3db155d24f651b863b0c720c0c184850909d614cc29782cf142e2ae415688a0913338b431b88b7095a0df431d863909260c0c1848499073a14246eb84eb0a6614bc16784511142177c45883390e011d0e716893d0e8622644578637116e036468c4743927a38b42458499080610ac4d7851313621d0c4d4493d877a0efc4d68711127926c623588b11c06180c4da47438c7618dc28f8743127a08d42d285b30b0226b23a1c4f30e2226b41de8e090e85226671688990c7218dc2f9837d0c7618e417d8309053e076c01884eb07420f6c29689b091330bec2458637061212642878513138e26b44d9842b077a22bc45b85e5113138fe314862f146d38de2898e369c73386c5224e2f807638ba71bc6390c6e11344d785f29c5b127424583cf0e220f32711c30d05f607540ed850f0449388611888969bb3294c28a8d01141637642cd4e1b8c4a187451080d914a1384655a861d155d366e30e892e911b24ac488830d060609044464a538a12294a446c23111191ace31c853b0d65266e29e8a231b36297a49fca2b144228dc4cd85b3127d383e0108bc69a0318ec31c8d009c0b36245174dff944229143158a5083bb0a640ee4dc58c7237126fbcdf7140e036450b8de90c3a286a6f4c6391bd137de31d849d061e124c2458623143617542898df69bf7124c28a848b0c76127418785d51436036430e8a169bef18a450b4ded81b2285c27886c3021239024dec639137937a629d84430c21379e28a863b093a0c3c249848b19a613c45358a810baa188c55c4a4194a218a45204de38c3a001a6efca6b0c3a29ba6cac63b1b29036631c863701b137062a28dc11a6535f633f8d131afa1cd26eec5210c7218dc33f82d51a261cb439a859f0b4a151430384f11572036614780d89bb718ec1868303047e260c2d183dd0a6e297a6ecc2071b1e012429b8a8f1bb2255c10d8a8b0b5716ac08486b49bb3363c29b8a8f040e012407d83069ba318e43088613085e0a9c379c6f30e69294e31d863914a5373631d849d061e124c2458a550baa28f26c6cdbd1b19370e00d801d1279111e3178615088e296a2d3cd8f0a2a18ec24e830f0926122c2ea85370c4a2ad42d3800687870f0c1b54db788a618524b6c96d144d10b61a8842c9b67144c2f94daf8c161cd26cdc62514dd186626886189b2b14dc2d14d9389be18426c7c63b0c72145427544f789ee101c1de83669b1708a42d14d358c76362c4fd8a210a4237246d58a330b4a34d26c5c63b093a18e418784930916362c2ea84eb0a6e363c3128a549b1f37243128ab49b17143c2898d8b0a4218ac50b4d8b8e8636263158aa299b3147c2908a029393189450d497f8c5e188c51c496d8c4a2a124a0c9c91b7225b23dcca071b7225fa3d8c4f309e2294233ec3bd09f225041fa41998a56066433e817e845f0c9466c41cf841e073a027c04f045e345a3d7c7b10f7215943d747b18ac615843d84d178a42345a660c3330952330250ec2df1439360625f8345036935fe01084f906d928461478a10860f16c435a4301860e0c041664d7b854e360a6bbc40b113535d615385a11b0535ce00f80749a67012403a47358a5634ca38ac3c3004a1cd438a4d1f994639ca445c56311153366330864c98ff12c42348c7e99af3af42c0863b1b85330618c84cb05921c743918c7d0cde2604310835294bb099c1728d1e8c9f1cf44c0456b864605f2115c3250cbe193a036c4a50eda336466b84a304560fac3b8857506de32641e88c69092e0ec4682842b192a01b2115ccd919ae08ac2ba83eb0ee108ae2b584c7094a1db466c8cd713fa1d941f587711d4e0dbc2a3876f19320e841e883b1005a02cc115865f0c931da42e1c603062a330452e456b894a1db466c8cd709460fac3b885751d4e0dbc1e88c690ad614dc6828387192a343a2b5c5751932125c1e8809518d215ac1958d0f01660e1c01a8531085619242e1456b8aea270c68285310b890ebe2b583ae8bdb15ec2f68650948f0c545234d7188c6132a6b6cc570bca39e20d5c33f035535ae19e82c8947f)) (q (ReplayFast.packedGroup 6 0x60c507827f8a4204242dc8dc08307036431c863b0206060c54f853709d6144c55180eb149200845298a8b01de261c084804500ea1a046638d87026629ec4d681851c09060e06c810314a62a2c0c18a0f1a02144c551862914f601ac29f83870886378a0c1c0d91492040c5298a8b09e609fc07540d98306040c52980eb1c5a18e4388850f06ce1bcc2b98d010a6e03641df895712be2514279827e81b3040c2878a5301b21ec45224183820638b418683030306292439b850f0b1a340412089ff046222420c1c10314a603ac71686390042060c545850f06ce1bcc2b988ad1a02146429b8a0b151e091611888bc830703ac010806f0206294c1d38e2d09e634343708cc70b421ca40c183670f3e16944314183820603ac0c18a0f0a4201240f282a70c0a1acc0034183820634042898898820703ac03783a101d6036451e80210a12040c53184f9077a0dac3728733048a081c1a8818314cd0d462d48566848b036451e810314c60ef4075802109f20dac37085a10a1218ec31c86c509d614bc29984dd14de280c5358d91051e288a075ce2d01b20c3417d80eb0a12294c48d8459020608940c18a670c020d42081c0d914a638b41b385c114e503ae06c81031236036451e8a5f06ee298c0188e2d01d625441228a03163616ec4bd435187be25ea122c0d9147a297c1bb8a63077a38b417d8303048a288c1a889ce848b036449e40eb8b6613cc38a80eb048a299c077897a86ef036451e8e2d0e220d9c37989510b4a081c01283bf1ace1b9466386910e52029c4bd824501de3724533424599b208d2081ce2d048a040c2a68927122e1c441b3879f120616941bb479f9c5a18ec31c87110a1e0d9c27585a50a3214dc11a895e8e6f18ec31c8a49149a143c30ec53709d515361c88e2d0c7238dc2a686290c462a8c55c83670de614ec2b9454d8c7612741878493091629ec540850f0c3a17545424103848a38b431d830d0c720c0c5458a4512461c4428789571a0213ac1df8a0b0a6e040c5478241046202243cf42459c5a18ec31c848b0932091439b854d148a2a3c1de853709d6144c549839114ee108c2038a770926122c4e984d1099223e22a6c54d149a0e4431c863b0a6e13ac2898a408a9b0e442a683bd119e34042898a811c5a124c24584d113b6132445948cf8a9a340428984990916108c1de8e2d115e103420389a50302274417d8303144e0d461ac8351114d15361de85b30ab638b431d86390a9a14dc2758513119e285c1c88629140d233e29085370b6613bc31d85450e52331c5e380011b16345a39bc2450c7618e4491892b0a6e13ac289892f0b9b187431489351bd2247a122c245122e0ef42d4858d0ab638b42a6c5c5116909162d4858d0ab638b4018854d0b8a09141de88b4848b13bc2d4858d061a0c0c2e685bb048a25dc3c5804f13fd17362ad830d05f608944a683c10422233a2a6c5a90ab629141de8a450b1a38b424584990b8a0e4453b854d0a262a4c211840711f51536716858d0606340439b8a0b196208c446d44dd8a3214b42978a6714de15342e684dc92b7012468b493f8462065249ecde50ce6377a371c6e31a6522f607d80491c0d2266551861d1bd2001a3d8ce1b1b991bce31d86371639182631d830d060616642cf8539047d180601885bb821a34f21b3c63b0c6e2a1a0eccc710cd1060e31d863912b50366716863b01b207644cf844d0306291428f87b106ce25343888a490b66151439586c1139a042c2dd8e2f051a137c376820704be08a41ed85a3149916ee4e682fb060618dc510835911310d9e04f818301b207644cf844d0076388c1468dfe83b30364716863b0c6e0d9c524850f0b0207642de8a5886cf03640c18a450a3e0df41d0836709be144c2dd8a550c0237444ff460194a229140968de50c5624fa2ddc0d9030638e21b3c18301b229141b3855d9c362952235cd130b4236bc6c1436781b218ec31c84eb0a6a07661ed8a4c8307036431d86390a12060c52a852f09d5060e06c850903063a2c30286030de627fa0c1c63b0c72151c27540d99c5a18ec31c8637030600a406c84f903b214241de88b706d613ac37085190a5a14bc2a388b50b52157455a860109b9076606c8183005204b4716848b09320764289842b06ce2f1c65d8d8886cf2a4c1de840d115d076606c84f9030600a4716863b0c7218dc0ec8367077a22dc1b588b50aba13ac37085a90a32168454784dd1a5614d45058a970c12360a1b3c1d901b238b41de85b31169076606c84f9030600a42d281d90a3e15143948cc7178d07662d280d909f2156c0c1802906fa18ec186863905f60ef41b583a10dc21b94018873303b2081c2b38a8f1a5608946ed8dcf1415036606c8e3701b20df41b3854307390d9e0c1812d01b226bc716837d0b760e7445689c681b3060c71680d906ce11ac2dd88ad138e2a2a456c63b0c7218dc388850f12ae13ac2a385808b770efc457840d154626c45e18a9288d7147c590818301b20d9c28f8963081a16e46df43678c7218dc6d940d9830604b4716848b093210ac28980d906ce11ac2dd88ad0c0611d41f288bc915b180c45845bb8b7622b454b8bc307b62ad2456c6391c06184429a874387b62a3a2ddca8b1c06001a1b3c4030c7618dc28f8dbf0b4a16b42c08aab145e2a7c33286251ac2383400341839c5a) (ReplayFast.packedGroup 6 0xf6c2308a5a848b299c55a843314fd041e038823b0a2a07641cb838d0462150c6c7859b061a0c0c08385b90482150430d8637112e164c53f8ccd0c522aba083c071047607641cb838d046203646c7859b0926126429a8451020e29ec54285790b72180c45f4107892601c428a81d9071a0e5c24c8d8f0a6a114411d823101b2166c122825f020e11347178e3e848b01c428a823b046203642cd86390c6e17cc122425f892601c428a81d9071a0e5c24c8451047608c406c859b0c7218dc20585f304bd041e4d189ad020e26d212fca6b15462ae4083c5790b72041a122c629154615e42dc88b88463076406c80711b1e14542cd8493091612642a68399072e2a2c52f8a77048a19cc7178a93084e26a411d840b0af2097c1188535152e1144219883e8463282c186830304822a3c2d8823111b9097e52f863b0c7234ac3a1424583b201c41cc839714ee153452f8d8f14560914505853d0c4e2a5a122cc4f07b62a5c29a8a8e83b30364038851503b2098c717830704be37640388d8f0a32298c52f89a30e2214b4299801d12a2299c1228a0284bf0c1c038851504c638bc50a828f03b203646c785190b36081c31d86390612298c53589a30e2213c400e8951021216e413f8cd314061cac3968d2b0d820b54533825f1db21aec114897b13760b1474b430980e2145468082631bf601c46c78a15060e14540848493091618ec24e830f0baa098c14781d901b21464024845900ea0b5439683891bcd0c1e0388a1504c60a3c0ec891b125e294c2e6892284c707640388d8f0a2a18ec24e830f09260c0c245830904c6246c4898d010baa14dc48882cf126a0ab4446426383b201c46c782630a6614fc4cd426382120764038859b040e363c1318dd914be280c2968049060e299a131c10903b203640388d8f0a32098c388835112a2288c501801b117a18941188a6f0a6a299a1a8c543021201c46c785190b36081c28a863b093a0c3c249848b0baa14dc2dc835108860fd4519824513f50fd64e480490c4a1ad455a426380e2166c1038d8f14c628bc50785370b4e012435a8a9e83b301c46c781d90a7a18ec31c85151a5614cc131874307b62ad43128a3284c701c428a8a15051e18ec31c81d91a56363c299874300e2363c0ec853d0c7618e428a8d2b07b638420ecc0711b1e076413185b90b62248c296892a84c707642d280d900e2363c08485b90b62098c5478a9f08d6284a131c0711b1e14642968a8b14161c444ab801b0f6a22f20ecc0711b1e098c0ec810901b20fd429685351516282c54b871108861d3a1fac3f5021203640388d8f07b62a7c547846b8e2214bc4d98ab500361d3a0ecc9230a5a0762131c26303b2150c1be80711b1e150406c804b07ea11ac0848075003626cc3888d1888d719fc6ba8d7c87eb0f6c509426380e2363c29a83f504c6286c6f6862513f5098e0388d8f0a6a036422c810904c634ca22cc54300e2145400e84430e22001c4d686251c5e28ba131c0711b1e14d42cd82070cfe1a0c2d08d130d82360c159873504c608a416f86071bba28e2221c0710a2a006c6e18e2f06a10fd60388d8f0a6a285449a862512260a3c6cd40d980e2363c28a855b01b2116422189230b6611ac1fa891a88d70c341818d010a6e24442e2892b048238821fac0711b1e036422c8443124616cc277851906fa137448883f50a6a151449a846b0e4d137606c844300e2145431d86391a560762221c45900e2166c2ad830d05f608946c7854d088614e426e86090b4a13b44bd8a5f140613bc02744ed888601c42cd855b061a0bec11284dd0c1216946c785350a72116428c83dd12e626444c1805709de151439385a11a260e5c29387b8888701c42cd855b061a0bec11284ed088613760388a15007e0c2424c84dc89db15342768a668a9b0e3403844ed8ab601c42cd830d05f60894038838d142a00fc184849907be25ec26ec059021a024469c8ced044e11fe2ed812a88b301c406c8d8f14a614b41cc83f488870f741ed898a87eb246c0ecc3db1255040e249848b0c3103662ad80d903b2040a1a8c95712ce18944a441d980e2363c0ec8a53177907660388d8f0a8e01bc1d2410381b201bc038859b040e363c0818dd90b6e0e94296852f0a6607641a88377809216aa1a8c3db14050766249849908a2299c55a8a7f020f10cc45f410381b2124c24584d10b6601c42cd810311820f941f688b501621e4a081c0710ab6040c2cd40eb9c5e109a06cc0710b36156c18682fb044a03640388d8f01d614e41ca855b0a32166c24e84930606122c2d2859703b2130c23a823b076e0f4c058890d01be376c27785450e4e1cac2d086d11282041c1fa41d980e20e542ad8a15060618dc0ec85ca82070c3417d822481d701c41ca855b0b360c3417d82250b8a036608485b700e2166c3c980b1047622d423a83e5118101c608183511a0213b4035853f01b2294c075806f06ee291401083bd06d604243758689070e0e9c2228071137d0dde06c80eb06ee383c375868905e10dde08183511a02144c5298dff02060d4438382c70ab90d4606c810314a603ac1a885b309de0ddc4ff804912b61d141148d9514990dde06c80eb0206294c1a885b31c1e331c394847f1bee34d21a8ca451416008427c83bd0212060e371836a81b3040c52980eb01b22924545802109e6))))) (q (q (q (ReplayFast.packedGroup 6 0x35a2361c6e10d862dfc02b8b83026a2eac5a98027008a0eec08d87330d020b54575800719d61cb428683cb121633cc08982071766072c2d7cbb10a3616bc16247338d862dfc5a98027039e1ac416a83ba8e5716d42cec1cf041e1672361cb530d86007437046c38d861b86568838d03591b0e09a8bab13be39445c183dd0a5725245ce421592d22e920d6c3dd173904d605b813502a30f74589413596a60544030805900ca018c5b58ad1173a2e0c00e81350d850546361838b173a14ac5bf839915a2277c4a28b8316a6007402489e1026a1a345b5842f00ee19fc2d085251762012403b867f0b42360c15382b30452047c0d781ad0d2e00fc2d082b304521e743368327042a2c244868150842b0c9c08c80cb042a219a361c395174914ae02b8b8307162e741ed81ed81de2ec20c1c62b1765015e0c18ad100ae2e740f6838d172d07b60f68b1303062b4402b8b9d072604745d58aeb0a4216e45b641ed83062b4402b8b9d16360e4c5d541838a562eac0f68b970a020124084897b0306053c5d883b7077a081c6d880068a5707b45cb85010e5507b600f81ed123a2eaa0f6c057016f0e2c5ce405780ae02dc5684057803e1b0c295805707b604245d887330a5a1a0433f8ceb0b42073c0f181ed000d1b0e5d584f5016e1cac56840b78a560f7458980b7175613d436180850e4e373c57540b787ba2c4c4bf8aeb005a373c08686ab0dc202dc4be497f823a25f61cc8b96810b16e4042497b82121ccc4bbcd270a4925d62d7851b0212390a4b9c62b171d25b62268bb292d318bc5c74967872a0e6c5cb8ad1077a13e4010804b02122de24b1c4a90bc21cf465b495f85ce18524adc7d118ae1f224abc19d1cce35524a8ca1507a1143e1a381f9047e079c31b832b0a1e399c0ce8a3a8a1f0cac31b834703f23554137850e8f6302240c847af88da1eba038c0710f6125360248968929301c46cc494580e237d24a0c0711bd51496024852490c711a443142638652098a2f6c4bb0bd91ece03887b2866b0c6c19a493d837e2c62152c31b1521008e01182a4850301c414045678ace132a49ac26d02b62ce2497c2dd123d24ae0588974924f18dc544492388ee356248fc2650a15247627a827e923711ec69f491788e225f2327c4ad0bbe1184327491388ee12c469f49118112062a481ce61045923ee6628d70917f07642588adc842322fc5738211041e2b8a37dc20d0df523e6254898091bf119444648dd98fa3a6a46dc4a90995233e2548d428cb7164c063865a918312cc69148bf842208345bd42cd85e60b323d7c5f1163d1e6e2988dca8f3303e455e47958f5e1e543cc855f0f3502d61f287b68023004400580b4917b052c16e8607066e31e245acb8f170e188c5c444d5897e1352459c34b19590ebe10083ae915b0d2c06981b09147141466643d987b20f6c34a87530ca519de252867718ad143e0fc8cdb047e326c287821e91330ccc164468b803e1a2a2f3c0870102005a0c1c021030516260488035069d072e0e5854f0bce1622075c501081203aa30ec54f0c39224658980f315a1223625284ca90c712f46f744d5896613523dcc15b02ca02ba3dac03912160dec288865083cb1484024801f0f6a079403b84f5178a1a023dac049003e35923d8c03b17b906960d28e568f3f0fdc3c9c4ad1ad907ae58582d103d51d3e00f804700ed1d16651849e8e87124c24c89bd1b6d1cde2c58d4f08491cce0248d728e57007c13f47158b26163c46f4701877a2282379c03f0b362c8c5eb46db8db61fda057c0ab015d143e2878ed68193032400142bd83260af40c546e38dc60f041de8af68dc72bf41df8c2c8db71ef40df87ee85df0bbc1a946d18aae31dc68346c585ca2f7a360c2d912d510ee21d8b988d771c6c35acc751ce91ace1a4816105ca385a318c6031a95186e0698eac8c33177c256870088d731ec63a8c6b08d639ca304c34b1145180626083f485c70d0417145db868632c22eac4651d650b8e1718e168b9b293c0be45cb81620f3a2e4cca31a0516ee1df8b008b570b9c64f45a781a61572028c20f00a10fd606983f48b2f2acc74a430d80e20c3417d82208b0b099c4f245678db60d4a2aec089022d15360388bd88a8308bc5a745278cbe06e2083c2fd020d13b617e835889cb13045e944dd8112064a267c26705c60d04166449d867a33ea235c1450bfe115a22ccca30459111e1188b668887099454e4437897a114a0e7c4fb039d10ce25a84bd099d102e1a58ea887eb0d2c0db43c388f6135a1b3c2e513310d4663a8556861f180c3184309805a2472183c5af0d690c0e26f84e50b090b1627a854484c717c452e425f863e15842548644848b13e41e1423184622d9421b8b9c846310d42198b6a845f08bc5a6840716a108be20584091729076625884d0820f0d7c1ac83250cc9040e27a86c281d700ac1b640d9896a08ba038c07103b20e5c12280eb0c2a01c4083836f00e2363c12285350a7608c42a180d9142a097c1b385c90472040a12fcd1914c503ae0388d8f048a14d429d80eb0462124c24c84530c1e097c51183db1465097e317844707b629fa122c23101d625fc118896d01d7041c0ec80710a2a122c24c867301d5041e118854303b201c42cd8d8f0a2a18ec31c849309320e3411d8397020e34ac29e85b90c36114445c88bf048a) (q (ReplayFast.packedGroup 6 0xc45758b5316fe102437d401d803a2e0c0f280270a5a2ec4011804515a1009e0118ad107262e74284854b176e16fc1ed8bb08047006c5cb801d1706012c0138b53004601240d284f90099009e0138b8f003a2e0c6eb81e4809b2f0c00340239762009c5c7801d170601240118b7f1bae2d4c4bb8dd280972e9400e8b83071e2e74025852517622f0c4b38006809700745c181e50d720b5435b8cc7003a2e0c0138b8f00362e5c6eb8b5302662ecc508894d15d5009e00e8b830092006c5cb80211aca00745c1804900362e5c0108dbd00462dfc00e8b830092006c5cb8021004e2e741c78ba51b0e2ecc01d84db09f2078c02580068077006c5cb836b0d360ef41df8b53000e07745754027803a2e0c024801b172e008401386f50d1201da013c01d1706360c15482b304521bfc0118b7f0e6a009c01d8006804f012400d8b97004213e46bf836b004e1a0438b404b845200ee00e8b830d2e265a013c3ab16d6006c5cb89dd07ee0d9425586cf0e1210fc34d8b53004e00ec338808b018a0d3c589402787f204841584023804e0076011801d009a012c02a80ef17620f6c5ce838f03250156011804d009600745898193071e06b2026c10915a1012e0118ad119ea2dac023801b172e00745a9802900e61a0466381331766355c0258aeb14222dfc34380eb000e2e945e1838f17620f6c5ce404b80362e5c1df86af048a0da45bf800708060a3c0eb85770b15008e00d8b97003a2d4c01489df0f662dfc011804b16262bac00d8b97077e083405386910dca1aba025c0ef176201161ed804c8047006c5cb89df0f662dfc280805d1c5614cc4c68347054e00745a9802d004603bc11b823307262e741cd815b174a2dac02a804480472c4c011804b009b0e4c5ce404b96d6013400d8b9713be1ecc5bf85010a662634153801d16a60df4022839b174901161188da08047277c3d98b7f003a2d4c67a8b8f00362e5c1cd86bd1749007600e802315a20e6c1c98ba502ea08c2011c01b172e277c037802100462dac023804516fe01c422680631766224427e80730d02331c1b583bd077e001c3888aea808b00740118b6b008e10bc0228b1301de2ec41ed841f1739011600d8b97004214cc07980750d02331c34380070e622eda011c01d085e14cc0338023070e2e72011c01b00de0df40bc839e803b0074011818115a1008e00d8b97003a375c5bf8501005633d45b58047008a2c4c011810900ea053c5758681040e024401a8156808b006c5cb8cf516d6011c280802b01e60eec0a78681040e083c663800706d60edc1ef8db11761007600e8b8f00362e5c4ef804b173a0e3c0358ba500e22dfc022811d15d602162c48190808b006c5cb8361176614045688b131122011403c814f146e1a041038403198e1a1c00383e1176d012e00e8ad10096277c0a8806301de01c45d88b7f0a461a2a00ec17500ba38ac299898d068e277c3d98b7f005e006c5cb82d104da005c1c98b9d07ba2c4c048811d15d5006e00e8bab00360e64568401d816e2dfc00d8ad1072e2e940528b9d0a3e007407e87271a26085c1ee8b6b162616240428aea81fb02dc5bf80a5020502de00e896d00362b441cb8134814b006c1c68ad08037046c5d580b7003a046c5d5818316fe277c01e819516d625045c1812313c20f7458980610b120d3c575808b0132006c71a868d0d0219fc217868f0b42360c1538173035e106411d83b701fa02920cac01d02362eac1ca818316fe375c03781450321060e08d8bab016e046c5d58395174a012c00f80571706060c5b580770d0219fc6758d13042e148c5d88151047a1a5c0e780068307015c5c1801d03060edc00f806f007a048c03380171ac6022c340868f02a2162457587a91c65060e013801d02362eac1ca8ba5007a0e2c5ce81531766060c5c7850706f6100c67a8b6b08ae08c43a788b10d0a1c3c1f28466830713fc00f8d6304f638a208dc18302362e0a0c1c1ed06de0bc433f85a1032a08a40c1806f003a00f402b8b7f051a154c72e8db902862c5c6718b1283db00740a98bb30c522e9420e823b03cb015c5bf4183803a060c08dc11b03d9060e5c78b8303ca2dfc226818283db2e741ed8bb101de054208dc11b176216b428d8389174a007408480790c5e18a416a8b8f17662edc39682910842162c2a2864709de001a08dc389174a007408d84210225046e1c48ba50226007401e89df0a22054c0f680071dae0f2c1e483c70ba22bac1608b6b008e046c0f98b7f0af228d20f6c109089a1e2c5bf8229003e1caa09ac6291749009e02b8b82803b00741cb8135175600745d2802716fe07b4339811283db08545d541138c522eca00ec13516a62b4400e811303da2e745688b8300922eac13f810909de01d4003867f0b4224fc0ca8bb1045214dc2a741ed95a2044c5c1813517562d4c00e83db04fe2ec427884ef1766001c1418bb682271b0c589811303d9072e5db82831765044e0138b7f13be0f6c29540278d862c4c09a8bab16a6009c02b84f517061b8456882c5000e14342d7872919d60aec679811315d6081c5d983cb1216072c4ba8bb08b5f2eac081805717062eac2d7853f047a153e2a785a2858b015c5c18bab004e16d40e78ceb0e520b1428d81ec8dc32eac3708ceb0e520e34081c10317391b8615d8cf3039e2bac10380070796) (ReplayFast.packedGroup 6 0x526193814883bf0cc430282df187239cc05f87550eb6090c363866f03be0bbc15b407387ee01ca325c9ed02a917664628e728ba300046498ba30c462ea22bec32b0afa141432845af971616d45c445899d8a0e9a2bbc58b175915b630389628aab12a454c43ad866e181c1d6455183fe005a2a7cd3b106514fe0ff853e8a9b0b643018962876b1a4c1da45458d2626543ff452b8c2a011a1dac99510c9055e4ca88008237180c6b5405586320ccc660805502ae1b6463a8c7d023639ca178c2f10a560ed22a0c5b5000d14fe1a38d308a5708041204525819a034400b445b86a21d1a19cc45b08a108ce19c82328a47117c446406b868201aa026c42f009914860dd8904811b03940464281993e07e41a18d5506460a02186c30d1199147e1f2882a8a370fac41843b39cce0452101c3b304050fe614483f9118d1466368876289eb13d42d144ff8bf2311a27ec03306f5100e306860f08050ffe1ff845689eb07f449d41cb8682072a279c64b0ada1e42046c00901fe156c04644f18bc621f2140c281043d100e15f840289df140c50f44db870614bc22b44bb890a35e2255c305025634da24dc3a5073e141c3a4449989c632ba1ffc3ff0c25125e29d8dac88d300cc017842488b7350422940f1962203c45674405945a0892139c311080a09cc22a44458066344221fc4df0de1108624d8404881b15045d1840d1721104e3a88222880b12642ec83108807257427543f9863a20ca1f0c3ed0ed10f7e232882c878f031c75243bb89721eba1dcc3ed0ebd0ede1f68234874714ec29783a487430fec22880691add0e4612e8390872b1194422439184a220221c7c4bb19550e2617083330acd0dc61f6876486d711942b34121824233f21b4c4a910650d96252882c86c309443ea435d806600f40c5435398fa0ac21a7c3a5073e141c1bd42f18aaa0b1604c83b4858323d447285df11c50aee199871b08b61c8a159c48717810ac63be877b045a1e02154c66d142a0e8a137c5df082506de0b486c482d7059c13740d789820d2c0db81b502d6035a14ec46510e90a0e25284a710f109fe3b883e70ed509ee02b876684ef0fb43ae426f82ba005a135c5e3048b2c1430282dd177508de0328016846b0f943b542338c0a1cfc582421b864a05f210cc6cb0e3501be1b78475073d013e4a78907009e343c037421787d6212210ac4a7106d083e30288ea84171814477420992ca06a20f9c4e31be5016e02d817283db11ec73641e586e20f420f1cca318ad077602b88d682df0c7c0b741d798ea28120e5c63904dd071e0958016835f0d8c20741ad87da1dba03bc0770c8506962ad8906832b099c0f74183869622cc0da815901ad05fe7308c2082df308466288de82af1b5c38d874706a6236c31688f882a30c640a7cb0518da28720a4c1f9068e322c4c4890f061a07a42b9413586e23aba099c3ff04d504862a88cc8823b34144f1411b8c3e190a089c0cf0196005a081c34b01ae06c207ec0cf02dd03ce25488fb196d03be74a83df13f103ae25a866109a5009625e802481cf337c00b8379084903162f88c94816f12d432e84d2809b0a9c02640b5896a246a053c46f014b3a746a684d6809b1854026408b85be1de2039c69500e501de2ee86450ab61e1a03ac66306b901ce3a98e3c80e331ec35186d70eb23b243138e7280df0ec466f406b864234c2033c95b0f81017625a865080af12a4553405586660c6466084a906a6189c3168be91ce501460b08ead0312032c0678cde809f241c24b8740809b181c000404b853a321c1504049897e3572023c6030001011611686b50e8d00ee5f48e6e804b0fec234845480471c1c67c401d8976194200dc069070d00060118b8300022b4400d8b970042009439682d507762c4c031801d07420e9c084853f0089009600e8bab0b72011c0038025174a008c5c1801d1756006c5cb8dc9176214e40008ad1004213cc2a2851f173a01ac084803b00ea1a046638d6715d6012408b801d1756006c5cb800115a2008401d80750d02331c686838708de02d42de8bb6809301ac29c823d038e02441c3817101c5011e0128ba500462e0c00e8bab00362e5c6e48bb10a720004568802109e616d42a2851f173a01ac70781090dd61a24022c0750077011c1c3844516d5009600e801b00023b7a011c00115a2006c5cb8021003a2eac279827e8003000400380231706015c5bf8031003a2eac290801b172e16e411a8b1b15d62c4c086821b1aa5000600e8bab00462e0c290801b172e13cc2da8545009e1ca45898cc700b20914575810d01222f1c0008d971a2d008e00e8bab00362e5c4ef805d004a146428f8b9d07222e94011803b000e0ef40288b7f0a9a144c089403b803a2eac012851f173a0e445d2851b176200745d586290395009600e8bab0b72009400d8b97003a2eac2798be5076e0ef411a800715d600ec1c88b9d07ba2c4c5b68d6904362dfa01dc01b172e00745d5802509e6151411a8aeb17ca0ee43948cc706da12ac675805d174a0e7431484050d3614fc5d98b5300762dfc0bf81d102ea2db4105820916d62c4c39c80f9011206043ba8b8f04ee039a012c01d1756006c5cb8025005200ac5758b5316fe11345d989730ce62ecc00e8bab13be278410c8d2517620f6c5ce83910269009e32381488047006c5cb802d005e))) (q (q (ReplayFast.packedGroup 6 0x1294446893d0ace1c6c05f82d9075e0aec4b5872c85370e543ba83650d89063e14d818e83cb15d41d7809d01a2079400b477586520ba43ba48958f3a2254748882c912b129474886c587be0cfc1648eb3034e17fc40e81450d891e7612c87e4872b0e54570879d1d2201543f7479d8ff60e561ca8ae10fce132c38e8c7d0f3a350a1cacae1072a3a4402a83de90eb11943f9429b84ce0b9414d486790ce0fb443a489189521fea43ace910ed10a6e359829a90e3177c41648678ebe14ce12b87d283e31c1c0f8853307491e1e4f886688eeb197c70f46b384ce268409b853f833e14fa2a8c8ad02be056430d80d30696020c2a845998fb20b7c3ed453d869614f413381610d660b944d08b3903d23aa436e8ead091e035409b81890256040c0188d85054114f61a58ea90839011e02387e0815716241d3854b0a0a140c3c3409d83fe03341d880ab0139115e383898d0a7a115a1c7c4df09c20e3a215cc690b3110762f487e087fb12dc1fe813b0eea10ac2cd841d05411e3e6708dca836306c40da8d5312c117be4b08039097517a6217852a8aa315444ea4537883e14dc12143ff87fe114a1d7c3290aea270c2f785e90b2a0ebc12185c50a663ad229bc23f1952329c29b8b06898b0fac1f68770875b1e3c0a58c7b0e3635c423e84c507590ed638d8c7507691a26252811a8bab0f9441b40c5818a1f82141c7ed0baa1fca08ac117022a01f405740c5818a0a0c1dc43c781061a22141c2e908e6219c04486d9010a045a062c3e50506031441b4283850619641e387d48cb3031428f4283818a06541a880c5032a1f5432c8871050624a402a48718fa20a0e141835187ca2afa141c3bb05060f945a2428387760a0c1a84659832a1f121e3c1bf0da1031606283c7037e1f6a22dc14108da25e220ac4a90e510f1e06286d10fa9059e19d83c6818b03143ea819502cd0cf605886d882cf1f2c0b387c50fa207ec19e83fb028211b46dd85dd08b6260219ec7c908b608b20fdc4a90fa1059e0fd8166853b12943e441fb877207ec12587bc82cf0ca44e185dd0aea27f443a829d094a0cf42c98659093a1d4c3aa8b430e0619e4044847302ce0b641728e7110e1059e2008193032204b409e816702d6105405783b106c632fa10bc3e5107503160ca80c50a3606fc43e40c5842e1f54062851b04a61bfc42840c591221f5428d83eb018a11941dd8842818b0314063883b094e24f2062c0c7127a12941258843018a1fe2448c19510fb0fac3e7487984ce1b2a35bc1410d6d219e23984dc90cb041c241473582960eb210cc2190995074e3f48259101106560ca81d30ffa26dc40046d587d62022354c4e714311a0e03e80cf022d06563eb81d310ca26dc0ca447f841e1cd20cac19508fe083c30a868307ca229c00084c909861c5c334847918a5083e301820e8d070d942ab87590daa23c426581a10aae1d5438480e5103a20bc41681c30c0a0fdc04486a907b21a0c03c8930835f15d44e185dd035d21960e9886487b30f6421e4865936e0f823d9c3e910551ebe03b882c8f3b177c3ef41d383a61ff43ce81d30f530fac40c460785be181a3cec1d30772155437a824b0fd5046e231811a8aab0f9440841d383a615543c8c3e5100515560ca87ff069a130c2aa880b06521c5c40284650e7e0fac2ee89c310111556582875318fa0c640bf88f90aaa20143bec5dd0ab6154a3bacc91027604a46dd41d383a60ee23adc2530fc91d461f5884283a70d3426181d30cd6065423f874f8c2a167c3a787158b3e185465c871518cd1d3e30187358b26319a0e9c1d30e691cfe16f8c628e73118c232883e8e6b0f943ee473387ca1fc2396c3e5103d11fe239847e83a7092c0e987d28e57092c3fa472984961fea105c60304151c9e12587f283cb02bc0f241d381620c9c2bc81d28c9f155c2e4883688ff11fc09e847f02c6020c0c546078c0e193a35dc6bb1ae10d4626583510e351c8e0168d528e2f0ca42f88a0d03711c2e6b88a570e351bfe25480548df7182c349870b05691bd6058857912a224aa378c33b1c611b2645e86c90c69039e25b80e68dcb1ee435e80ae838f020c0c081c68bfb17f41ea457f82b62982007c00f001605ca006c00d129507ee19580b10afe326c63081fb00ff046408a807f01c51a1e4548687109912ae044818885230644148818a83a7088c11281d305fe07ec11381b50362123c0678137095505960b2815b1ccd1b8626f8ca712291b66044811888ff3aac20081128753089c2438485036a06cc17e80cf08fe044a0d7c46107ee38f4039875307521c0c0d78c988d9f197c74046cb85360622347c31b03ee1a3a35cc4b90d711b0e69480bb19be25c2166c2f505991af613681391c951ae62ba83d1815e0f4235bc08908f2064a2a9c4790f0d08061008cb287ab154c74183d48d6b11e41b78eae8af717fc0db43d187a20f4c1bc83b1002d04761d78c9d03d204721c7c57b071d0656172834903291abe4dc8cff15c91a6e0b48697811224ca348c60317762652347c59316ed1a3666f818a8d173ac4677468980fa005a09bc137027a005a343c25311291a163018e7d19863082340c5e1063a00ea33fc67f023110e621c83e28b2f12bc2cb467f9a520244071426f87ee09ba339c1d3002d19c62e48e3c8cdf04b409542ef8962109a15bce670445) (ReplayFast.packedGroup 6 0x69c2ea81eb0381069e03985290b4e065401680d3100e117c33b81e5101501ce0d385a7094a00b40398215048e20042c983df0939091e754832d0b4e08660ca802d062a129410bc2e106d5085641781d38e56201a039c5a7032a1294016842f08be0fdc291871b0e3a31d43818c7d18ae151436e80fd02c201cc10a857510661ca40e942158922121424784bb07a60d8c057841104da19ba0dcccd50fdd00b60dc802d076d07ee3b9824d10150536231814c837306e401683e5106906e60dc85a703f607ae0b082e701fa0d140be8a3f05ea07aa0fdc071005a15540dc85a70a5217540e0c52908be053c3c8837503f504be1f2812e837300b40d3c5a703131ccc1f28803025f092c415402d898e04bc016816787da1db2016c12f00e200b40b3822b034e1b7475682e702c2121424881b9139629f46a98143031a06241cb83ce83731b74247816105ce3ab429487e107ee1ce406a8c2505ea0dc40db8793025a062409585e6834f08ac038837107da05c613d877282cf04bc262402d825e00b43f081a708ca3aa4179817100e207040b381b900ae08520dcc9c30bba09120d3c02d0fc2102c039402d80e204bc0e0845f07ee13140dc86dd1d5a05842428491034e085462b85e50f261d340968705081e0d8c1e78091016600b42a68188834f04bc0d341c18eca07044074215906607043b941a783720d240b08575034d06e60b386930c161d4c3aa8c7d0e1219e415a814503de065462b8215101606e441942158aea069c17989c30bba082616e863483df01c41a581a70ab615d41fc8645036f0fb43b9414d85ba15b2097c1b7069a03940d081c30d4a1a6409780d381a60654294814d0e7207bc0fd882100ae21120f7c0d3068a0b9c0be82f503dd07ee2ab875318fa315c42588290bc60b74348414d84560fac3f2412f81a606543f4831b100a14a440383f708be06540d081e51016315c3c98747025e015c34286030df205341bf843c83cb08ac36a41df88be1e7a0e9c80b100a011440341b98ea631f462b8728836f1f6c06981118faa092c3e940738a361d6c0e9407180e2131c03940d38aa222b4069815f02b204420a7c3eb042d0446057811080e709d403981950b4e053a0d8cb070ab106be09e80870325053e0a78c8f00e1069e0da85ef0361059e40e81c10ecd053e4db807380e61eea08dc5df007503162e48b0480e7046c03881bf067e130c0d086db00e620cc18f8275029e0314338803b157e17742ef89211059053e26181a100e21b6c0df807310660c7c0a7875318fa153c61088cf157e20b42ee8920829f2c14737849f103a15ec417411b864201cc0d0827509860ba408d87d5018a31c40be82fd029e059c32d882082cf09d4062842f02821b2c00789e4829f09d406283f708be065c2a2814b8c061d5438483d882370ba43c3835e820f052c37d4073820e01c40d084c300e61c5c1a84073820e01c40df833f03420ca40cb83df105a046c0a780731cde1d4c3aa87030e1226e474f881d028a099c17286cb035e04b41238abe829f06fc0d08b4304ea1964417840103ca06841a8411b80e206fc28d810789860ba436788650d9e1d440838e910faa1b3c08d842f05d21f4c194814f071e26543aa8709049e3a7c4dc8145104e099c26782e31b8e24b20a7c4631d221f5419d8197049e20ec0398e6f0ea61d5438187091d3e0514123812d029d041e08d82e900e206f42618e6f0eaa1c240b3876d0906149c0834167937208e43b3411b85d209d44f880c480e309d40388195034e059c0fd811a834f069c25381b702ce09d4038819512021f1a0d3c27500e20314231827500e206540b381b704c603141da84ca82cf09d403880c508c6059c0d381df00e21f5420a836882cf01c40b341a784ea01c4062846304ea077c03880c5085e069c25482390371069e1748321036e01c43ea833b0282069c0a284ed0d95077e13a81b703be098c03887d5018a10bc141824b075a1fb20efc1b70986149c174886482df1f243de816f0fa106de13a8071018a06540db87d50d121f220dbc0710faa06dc0ef84a50e4e0d920efc27500e20314217873902cf059c3ea41b780e206dc25287de836f09d406287d5067606dc1a08267085e1ce41748218836f10bc39c870b08fa129439a8820829f0ba4255411b84ea01c4062811b0fa901c60db80710a7a077c3de8317029e07ec02a87d0829f098c0a787c283bf06dc29e8e910f8906de038829b036e1bfc13187e6836f0a6c0ef81b70dfe0c5c0a78828837320a41d6884a836f0a6c0ef8317036e01c4748814109860ca42f881b913fa0eec38b85bd0412117415784a7042a0eb440f42098662251c21482d90b363b2462f82a30dae0bf463d8208855f0c5c1988567034e226415787d883bf0a6c0db807103be224402a87fa83bf06e44fe82630b7a077c3f6429b80e2219c748829b04ce098c17289a108b60da43f78833105e0c7c6b8871d18fa340c3218645105617742ad84b707fa0f4214dc0711d22050414189eb0a3d0a0e40e83ad105d06de0db879d0fa506de748851a831f21cc349887e80e314f4038885300e221d403887f3094a0cfc164870b050617fc0db87f480e301c429e87ba80e3225414d8317072a0ca431b82bb08ba1194038814f18d620840a282e50d66063a15dc7df112a0a6c1988317072a)) (q (ReplayFast.packedGroup 6 0x64a08ac1bd0ec9015e02b87de810b02140c941078112021426e40f3811219fc2ae405788ca015a031c06303e1019e18f8d031842239a02bc05100ce03cc02b40bd90261d146104057817a045408380570fb1045605e807110360c7c409817f1019041e422826b105103f663d81aa817b01440168071064a02f4504817d0fae0c6c07e8197020e07dc36987d8820f1ffc135880481fb216c2f1824510ad02f603381150fbe014405e80f385ce1a6a05ec5e3048a1f62033c3e500e200b405e80f315c2019c3e488450d0220fa033c071005a014405e80f300ce1f2c41b884b1d361d1c63d8c7500ae208c173834102fa0bd424f80fd0d99019e038802d017a03cc570811d07ee178c57080e500a20d34016807100ce1f440b7874d03be070c382867902621a9c2078cc71a1a0c3a079cae110361f044098815063e046a05ec051005a01c419280bd045605f408387c7103e20d40798836820f238443588e7020e23a205ec0bd0fbe1f84252811d832e0fdc0a58e6e822b01c43d440fd817e17fc2bf811481e7178c16e86c881ab0bcc35040559b4e0b5a028c05107c2014428f811d005a01443e28055017e0354038880f0fde0c6c4fc8c7b0e361a7c63e833f01e60da44198ea518ae11743d740f38242237c41640d580a2146a062c15b0d7901460288055018a06fc05f8331035231ec36b83e500e2291c40840c5805a03f4028c055017e00b403880511686031419881a918f61b5c06a831704ae3b241708764818b04bc028c055023a014405f80c481ab291c3f540c5866206a463d86d700e2291c3eb4051823a00b43de80f3005a01c43e080d5018a014208ec02d1919033e04486b480ab15741db855d07c2157402a806d87da1d8202ac2570aba00b45a1812f062e01c403687850eca05343b680cf0fc2192c02a82e102aa11b41fd87670ee629d436b851d02d21634235844b02390536038876500da0cc418b8216825f00b413b40ef98f631d40774121811211e41b78589096e15d475c855282071b4440140fd87ca1f1a079c24b0f7d035601680710f8202742e187cb08da032a020c19f0081032e044836f13d60e7c1c28cde818b00b469040bd805a21f2028c02d053a0c541c44041896e12841d880e6805b0fb40168041046900b6016804100a21f8475580bd08da0fec260816308a612dc03280dd06de249205ec46d07f613040b18453069602f403280d5018901461f68041046a0fb40208761008200b425b80cb00e203cc115806d0eca1dcc0b88cb702c21b741738747091e31d42ab847900a21d8a079c04100e2040c07e80f3008203f403686ba81e71e9407987aa81fb040c038802d0082032c26184c901fa1e943d586690c06178423c804f18a631442b88d508207032c01680410aea013e23c804e81fb0104036807106661d9471e86030ea61d541258c7d0d8e1d8c0f7814502c20b6c3b34051832211a402840cf8c921d92065c0410989031666f874080a3040c09c818c8083014406280fd008200b406788230c360482028c0fd025e06540628041005a032c0b3815700a21512097c61b018a010439640c581fa031402b819482431fd43278806818b04bc07e8041005a033c03888ad028a031409088c8818b048406288e8825f03f42d3814d032903f607e815f008200b42d3817900a21fbc097880082f320a440f881d07e20dd441340fd82be0104065c0cb0f22092c39940cb8c361cb2028cead01fa058417380cb0d7a250c028415f808200b4067815f00e2062441b884b03a60fc441783751091033e75580cf0196337c0bc41898c0222b440a8145024105e60b1846d1221057e2d387e7008206240ca82a7085e18541ba859f03ca1f52090c2dd04ca08ca020c02d00e201040ca81790242057c0d681a703b906b6016807102f204840208195063a10bc25481c10ea631f4322877d0c8505e625b86dd1d5a03f40b0849101961b9435e85fd002e337c0418a7882bf13040b1846d07f6114c465849713c504863f3802d02be04841ba8ea702f21cac4174179805a0484753861506ea01c4020819502f2083c40e87ef08c61a3c23c8a8282f304840bc824b0fd905e60bc802c824301c401680410986167c0d681eb024214a43f041218cd604840dc41eb80e200b4020859f032a10bc30a87d903cb1f94305859115620cd43e941b98c2a19ac23f41ad80e200b402084c3069a19ac0d68715024318dc25b819b024106b6261834d0cd610bc3a7417988c61cfc34185dd0d72270c17a895482bf00b403880410fa904862608ea902c611b41fd845311960a54179853b0241010625b83f5115a154404e81ad0922057c0ac822702f202bc1bc83d5008106b61fa88ad013a123c0af815901cd069e2ab816791ba1d4a069c5930b1e1e82039c5e3041100b6016807302cd00b60d380d3032a1294039802d035a06e4294873903ca132c38e8c7d18ae086c0fd87fa83cb00b406984a50e72132c38d8c750383155c2a28806835b12943b487630b2614a439c849c834f034c199821881a701cc20581ad081600b4039852b01a60f84252840b06961ce4265816107ee1c6c37c8c75034e17fc32983db0879069e17385cc81a701cc01680710b860dc2039c073034e20143f983e5049620d4069882c834f01cc016840b0c362084026883e80e7169c0ca80730a52) (ReplayFast.packedGroup 6 0x1fcc25884771ac202d40a085f70fea123c71e84270ea6177463e803b1a2a12bc2ad81b70fe106f60ec821901561fe432e87fb04121fbc481822d008a1fb43a387f502d231d42388e9d093e17fc15940ab83b2086405582ed062606f43f786610ff60c743f58e9105d21fa435f87550e1208543fa82170fe6186474f89b9025a051443c87ec842f06f43f780ab0432076433087fb063a1fac17486b6842b076425e8471042d06f605583150fd6076414484b5069a0bb42d2847b0112029c26887f5091e38f40e987550fe61c2474f89b9028a06f43f640ab842a16940ec84b31d3a11ec044822701561fca113c219067e1fd471e87550e121d4c63e81d91372308474f87ed0ff6051433081910fde0b9405a421b8376038210cc3c303b1085e736821587ce1fc2104c1d903f7198c1e141ef8ff607ae2af87f083bb03bc58a41b7920e12442fb419d89be160a0a3cce5085503263ca856f03d607742b181ee8007000c064830b05f200242ad8221028d03fe17c834306b2067407f852501a2000c01c819d033e179c0db8eaf03ef11ec03341b7891a066e74e806681ff00242ad819d033e0c2c17c80bf0e5e005c032819b0442354c07f8ec30f05066e17382e905b206740cf85e703360aa4239847b03be06dc3f041f58b6e16c42dc8c54836f04c415c81b6838f05ec0e3402d805a1a1a0f8c02d0cf907be01687b683d700b43d641e5805a119a0f1c02d108d077e01687cc83bb00b43cb41d9805a1fda0ebc02d1081074e0a085f1084d070e23d8190838302440868a64837f11bc6af41bd85ca06420dcc6390c7613aa050c7d301421f720dbc02d104906b6016884e820700b442640c581ca037c68440b58fc20124033c02d0fc501260d680c50092244c554824b02062012024c1ad018a01242d281b7016a2aa4033866709a906de48981ac80932aa448981b9009206dc022824b11a106e612588d280cf0ccc03381b784962352033ca2900cd06b60628259023b1f5c08e87e5020606b423b87de835b391c3f3411d8c7a1f5c08e87bb0662178417086031c7a3a1c3a9875508ba31f433c8d0b0c6602242ae855b0a8617141d281a980ca38720d2c231087600020cbc8430c0e209a063c4b30b95031606280c7032e069442581a50352075c3a341a9805a211c2d28c57124620fa0d2c2e1062a169419986031c7a040c3a9875518fa19e40d2802d108a248c42741a58bc219042da8632832f00b440b80c5018e20542d2881b008a248c40940c7818a031c098802d108e0ccc71e875318fa00b43fb802d109e213465b86f5107104c60168816818f03140988819102a0ccc3018e3d0ea61d5c3ac8c7d0cf61a8c0d2881b0fd61f0418c86f5032e02f44088477096217dc257848f0c8617741d584270d2a04fc09c80c70ffa14941d9807d022d031e3788593018e10e20d2c4bf0bee206c02288128263031409887f5062a0ccc71e81030ea631f40d487f30f7a1fec2fb86810bc212442578641034a1fc20d4c4bf034f17dc3f9413182621f841998e3d0ea631f437a83150fce39343ee4131909204760818923108503160d481a7018a206401687e307ce204423d8712818b06b43f0802d05c21f8c09884770e260ccc3018e3d0eaa19e40628253011217dc26b81170232123c24a80ad023a0f9c401411d805a1f8c23b84b50a4a047409c8615084e177432385410c65031601682e10fc611dc3e78443104e03143ad88090a1e1494068808312ae0472098c02d06561f8c25a847b01121c4c08b81190f6a04c20d6c02d016a1f8a0d3c7eb035a069c01687e3096a11dc0ec84d7091e12441b789070c8e108a0d6c1a7005a1f8c23b84b509a2123c04481170232024436141a9805a1f8c6408e4708ee1fac0d3c7f302061fd20cac2c10f4e06ec0c4c18910da177c43741898bc213c20c1cacf17520f5c5c0417f82fe13fc2fc8c1b0c4e316a0bfc5dd0dbe17e4624862d183905e60bc88bb0bc2226a0bcc5df0bc622720b8c10b1745041608280f5159105be0f1849e82cf224c2754161837626220afc4bf0305055e5658000805b00b41dc4155864e0b9429f80ef04ce2c544d08672829f1e040618868829703040a5414d818e1d8a0a5c0c70f4504be12a825b1101047e08f855c823b07e41a3850f124e03340688cdf057904563018cb8805b0f940168089023202c43ee40e788f21a32020c04101cd040e230863081df0b943594077896e0f42038c3471be101b6256826e80af18dc27940518586100a016c02d0e6600b402b806d0aba1b6404880ca805b052c1db8057025e040c18f8479095201dc3a38c750296014402785710c7a0474016807101de06f408a8171093e39bc17383410bfe1f844f181690ba60b42081c14b029a06dc097805102960474038814f02aa28241f9810282ab197c19287650a320c6c1a181f506b61d9a0a7c1bd046905360a5812f00a208ac0db414b825e015c23c811d00a200b4044855d023202fc04880cb01e602ec504813f007220f4214818b0fce17740a28d4301fa1d1a065c08908f20dbc0658131873e1e6c1d340ab811211e4055412f825e04743f2825f0e8e31d473540ab86de02aa097c7e7098a014402b814f064a022423c85ed06de04862c4854b074d015e02b87d2823b00b43dd405787da015c3af4115822a1f0208dc6ed17a2)))) (q (q (ReplayFast.packedGroup 6 0x177c25682ed0e0a384a07ac5c503ea1dc206cc4d91d3902a607a8ce880bb04245604009811207dc07e8009074e15f40338c8100ba14c42a5405d801207dc1cf4057802a004c071400980ae002420d805c80af015c08b405d823203f419580b10f69015e02b80850231015e08c81650656002464a80ad01fa019c104805d1d3a1ed406c8c81028202d40de400981fa0cac328855b0012193464a8067099a046405487b5082e015a0b2c0fd0656059420d8e5d0f6a04620b2c0fd0656046405887b502a617c4100818b02ca0baa100c0670cc2135a08ec11d11e507a65a08ba681a302242ae847b0db203440f48eaf121600e443085c483d316fc70e83a483c7180c3b741df9c3a26ac1c341d78c06042c00041c78de6088a0dcc0691c3904ee04c8236824f0fec66b40cf8c061f82066c435173502be1918a311786140c057409d8cba10ca038c071103101f6238818a80a30d0c02881f90786198c370832300fa3a4423d86d901120cf40568117133a14940ed8063073e09c4110861d048101f603e81f90786198c1a1805108ee1b846b0809d0112337424d80af9d16176a04ec78f0a6d01f66b08343013a0bdc1ac81ff060a12c423b8209015e01f40e340af83fe045c08c80d1019e1b0a04ec09d09620f0c33183431d32014474884770412109c21286a90a2217d46548914813b12c41e1866306863a6402880cd013a02bc01789a7002e04ec09381b704fa06e423a84228373067465a8914815f11d4057410f8b6e001a057c0cd022e034408c80af024e04ec1a184b10786198c74c81b71a9209f421140cd868603340dc80d1134e043a0dcc34300a206e20e5c39902fd06e609c813f0a4a2752066c34300a200d469480bb019a27520d6c211007505be2f188448263138c6c9405180ce0b9c68e80510fc901de42e88b902de230a038c5e10bc623fa028c34300ce3a643f385a500ce0d0c74c807100a212cc0e582c7057e075c07f81b90bb601dc098852f033a07d2098c5a5035901de1a1806700e204c42f0805103960b1c2d284b3057e075c07f81b90bb60b642ff8239097a3584736845d00761cf403b41b9868614d46978ca7195239ec0dc83571231075e11f82010485072e1a1806706b20bdc64f85a51d3201c40b68d2f048207a40d6c61109c607cc2a581f482db06fc03340518b4a01c41a181ad064607e464f8217058e255c120816d194e01420d6c0710bfe04c4650831d0ea631f43a582a5110d05b61a1824103963782098c2390fad041e23d86d90112041c08b40fd896a019a038c2e700e101de15289c5102501c611c8347043201c40f3835f184a327c17a831305ee0c94168860916c6051405f803b035a03f409881df0356178434f86a318fa1d6465b8c570c8239bc41c81d70ab6078c0b6807681fb198c11380fd04361f0207ec2a50e8e03f43dd422790321f3c0d5869f0d4631f43ac8c571cde210c6b08848835b06b4331885110be086e7428e6a84330d7c1a38c2505ea0b3c168823d043202743dc857f078e043a10ccc2506460c94189858d00ce198c10c81eb843607ac44588b683d715840f5421b907622242b288c284332aa410c883b1186165c42e421995521eec74a875318fa1f9c3a587dc842f0d1c7244215842a307c2d98c18842b16a42d68c1680bb109c712805c8413121c37741ef83de0f041de8aec83df300c1df8af283b30e2c0348eae823b047447e41bd914e0f9c4554197891237f2081c2b31d3901264188849023a10bc1a68197020612d423b804903a6123c2fb411d823a1f3c03384bf069a11ec05b411d820606f419881a1085e0d34421811d1c7a1d5438489b91d3e209c0a282e50f6106f623d8102832f2144081834d085e02d40cb82e50d6e01144214197869a248c0cb41a786661762075c4bd08e203aa05bc4d71a9a1342055ceaf00e700e408c403b80e6069c0ec803b0f7a12fc62087ed01561fec73687f1095e2a9a055c03b0f7a02ac29487ef08161fa40ec8073097e02dc10440ab8fea069c01d87bd03b231043f6826504ea12fc055850b028a36040da87ef069602d4593876080e7069c01d87bd03b206f43f98c4108e21fb43fa8073175e1a4a0dec47503b1069e0de81ef0ff61fbc0ec803b0f7a12fc10a876115521fa42ab875318fa08b40d34215837a00ec3de8b27042a102c3fa421580761ef40ec84bf037a07bc3fd87ef008a069a0f7c1ef03b200ec3de865d0ff2085455483ef0ec108563f481ef037a1fbc0ec865d0413094c3fc41ef837a1fbc3f581d900761ef425f8c4109d21fb43f982df0c0a39cc3a9875518fa19e411687fb096a0ca432684d30bba367a0dec03b0f7a26dc3f540ab80761ef40ec82dd18821fb201dc21903b202ac3f981bd0ff200ec3f786610ff6177c25682090fda2c143a9875518fa1c2431f89b903de06fc3fa420981561fcc10c81d900761fbc33087fb095a0d0417382090fd6315c34087470fea31d425e847102d2127c3bf81910bfe00bc2bf8cf0841300ec11c87ee807700ec3b081bd04361fe20dec0ab0fe60cfc01d876104320764104865d0fde1fec0dd8903045a09443bc87ed0e8e1b043f440ab83b212c40558e9d0fe902ae19f8e3d0eb21a8c01d876101561fbc10483ef0ff102ae01d85210ec100ee10c81d901561fe4104865d0fde1fec1988289037a) (q (ReplayFast.packedGroup 6 0x60e30a81d682cf143427e416582d211cc32e816503f60b4c307860d18821a5c0b385730b8905be0fd8217037e11cc113822a82cf1ddc2e28dd503e21c7a0b2c16905a6183c180802d03f63104239810702ce05941b3832d0b1a17fc2d184e1199a1c7c06f8b2d01ee19540a683530ea5059e25e83fb09623aec2d14165805a07ec0838c4108e6162c110871e82bb18a40d3402d805a05740b2866702d2070c081898f1b450596173866682bb1994016c47309ae2a840164151987206220a7c79901e904fe0c489e70f4d02f618c85e1017904ee2388066821330341cc8bfc819303242c38006820b1e2c19c40fb8bbe1e0207cc5bb186103c659f8621167901ae49b806a81bb11ec3cd839e818b05bc40d4023897a1c1c011843681430414078408585e6369202ec57302cd016602e808500ce07dc30a84bd00b204ac07280c480b3185402c806100ca0e8c1ff405d810a019c30a81bf00b902160b28067037e021402ec0a1009a0172042c0850256039403080c59a720312042c067010a040c3f04085821617a202ec59900ba03e40858b0d038229c202ec1f70142021402e40c58216019c00080fb01ba03140548579038e356a062c12b018903ee033800101f6042412b87d9007632040a887e6821304ac00087c5000227a440e40fb846e1eca03bc077103102a629987da814302a4084810b158900060858000808f162c0bf40418082189c30f8b3080832d2c3168b32804b304c0bf4001804a019c0fb8041000204fc02380eb01f6028408d89f70275028603380eb02560394174804d0b1605e405040478082011a09fc0670082000401281f70256039468e866305d2013406f822f158e320409f8aa5008d04fe2c5861f01e1010603381fb004a019c0fb86150932264c0758041199a04fc38f82e906aa05e45da413f825e0c8c09580e518e20d640bc804d0143037c07840419ac21852012c06703ee0d0c6388e99004a34741ac82f705f20bec05084b1083a12f41fd84a1008212644c98d510e3d01061fd84bd10c6010422a8707029e275a09dcc97171a189c5d1411b800222d43138625173d030e68d81428143019c1a18e9918e2162c012835905ee327c0fb80e5083a05e40618a4b15d206fc05040c3971a046c5be818d0326275c0de8b5102ba2ba2012c06706863a64638822903ee0134012832303f201d4057841d097a108407d858b0186062c011817903062d42061c32303f20d0c2108177162e11544ea8e890e8603fc06140fb846a019a012c067046a0094026806706863a64638858b046207dc09580e5159e03c407d896f1a722ba2012c04d00ce0d0c74c8c7101ca08fc012858b159e03c407d8a4315d100960bb804d00ce0d0c74c8c7103ee04e409f841d097a009424c87431aa2276409d80f0847f019c1a18231046b358420e423180ce3a646388178845f039464289c119d1086e55680ec814b0294415417181ca085a095c12b00ce07ec0b883610fb506ee2388cbc834f351c577418795ea2bfc3178b02827712c41fd8e0b02761282095c171030e03941c8812a830f019c62081710a5226dc6c087e1028a061c0d3824d0075069e0d3825b0075069e40c892f11b104be0978897049a22220c3c0671b02051429487e1068a26dc620817106460d6416c87d504aa206448f88a482f702e4642417180ce0d2c7548c4102cb042c20e40e1809a062a06ec2370fb503360488d3901ae0372052c7c703761daa038c31f00750136033804d03f606040bd8d81030e0294066807101d6086c08185ff00ed01c60c3817b00ce01340c0808903f603343b8895f00e2020c3f0810b02c901c604481fb05d2061c0388661078501c63b887e100e2162c0b88461108503360528067009a05ec6c082e705b21eec3ec83370886181432b87e10ea603ac0df8c7d0fce29a43ee40a5809a0ba43eb4083871a2dba026c083014a0134118806702f6061c0c083c30cba08240668e19034e0b943e480e10b9e00040818114834f162c07087c8819b061c03380a504120f0c32e808701060134118817b03020e3410c87e102ca04c430a84d905ca1cdc17780cc81c308bc20640a580ce061c0528231008e019c0708c410c29038630a82c31bca0224026806702f6061c0c08209041a179c69780e101be025c12040e184922162066c189174603345b4404d8462019c16c8089046a1f8407083c30cba08fc0d3804d1052170c172881a834f0c640d3423f8fc21da411ec60313cd038604482310ebe03843f2423784ba1f9211ac23100ce05ec0c382331d3a0acc2ff89e6846702243af423181060224110422b8ed212f474e8d5d05661dcc2ff8459093d089e0dd87b2844307c43dd421b89623adc10cc4bd071a08242294217905a1f240dd876c842308440dd8871106508463b685df0ee5083660a8e0105d507c63af81bb0fb5020e0c0818702f6019c04184bf03da06d63af83e90fb904ae455878904aa223a041c4bf036a0bf46fc80830226082409541a78c06069a020c46d008101b6230806c820711c408140c98ab603220eec2e503b9008601081f083a712e40e941bd821a1c8a0d2ce4700cd04d607e8ce68017002c09a414f81320bc20a5c14b029d0576106888280830fec1d08d6f02ba01020b2c1a5088d030e0fc832306860c42060c0c101862152036c61900da) (ReplayFast.packedGroup 6 0x10c46418c888057037c015859f01e900ae060810b161d00a60118029004e0224015859f005a000407a402d80b203d2015c13b004611340438197004e0a0c026808902be00ac5e88c9f054e09fa015c13b049208bc07e848d091608c409b8293050a07fc03d4029810e04ec124822f01fa122c026877f005a02dc2d581d5052603ba011c13b010e092411780fd091a122c0138257009a0224025802304b61dfc01680b70b56036c014806b052e03ba014c1970506050c2c58d1b1a121e9c157876a8047009c084804b02760e740438197050608240268089085e008c014844f035a06140c0840703ca1c34663836d09ee00ac5f14181832e0a0c1048023030230420d6c13b049214a405b41858302305c60d83bd194a085441d418181e20ef407c8b75019a07a442b82ab17ed03c63b583ef107500a609d82090046009c0848249045e013421782b302ea06040788409005103c60788b58830330445fa8c49188a0ab4380402980520db437386eb0e1e19d40f28c1104c22f6a084c50109f22f8a025c13b0462013412c839d0706021c124822f01fa122c0cb80270506095c08481750206012c306814d131e060428b80d903ba162a0c0c4eb0b2a06c20a6c2cd00ce077449a8142809705d409d804d04b2092411780fd04ae173c025816e8213013409d80890efe09b40458079877a2e9c5af80791889022e3b58167011503c65b08b57055a1f6206cc2970df900ce12b803301e2145406c40f1849204ec1c6839901e22f3c5e68277088a18a45ea40f1849204ec1c68363009a03c4605810904ee11143148c0e81e306040a68399049204ec1c6804d04ee08642228175054230fc0788b5a830318bc0a6c24902760e341cc8c3b04ee11143158c3c81e309e46bb40db816602e404a828281171f6c45b88a1011622ba01bc13b049200dc05b40798812085a01bc13b0462066c07e824904ee03c41c9838b070a100413a80270b7e04cc09b801712f2062c00c870702c6053401b80db056e03cc11480e50b4a06040c281ad0a02074435882d50dd201e41b68ad908122b320d6cad5177e1c645f34185877a1f720c0c1810b3a1f9c3ee8bb915a62f2c2b2837683032b5c5f98719186d036e06d875f02ce33a20a6c1190d3a036c1218884827b05343ae4133827608c42df8549049209dc07883930a62009c0d3820309d606040b2818b089e04cc147813c830303c42988549004e04ec11885bf040613ac1c981a7049209dc0c98191089e04cc14c813d853a0a6a095c223035903c60788399024e01cc01c829a81e3092409d820908a203c424c8257049204ec1048451033603f4451852f025603c430985d7073e0134150829f064e10c2095c13b049204f4104845302ea0e7c093c50701b103c609d816904120a5206bcebb0405010602080f1165500be124802e81170cbc045405f89b627ba017c245024d009e09d8231033603f4113828d0336095c0138185044e04ec118820904920e9c0178089030205d408184531baa14ec02f82a902de1b7406b81b30392012c3098a8d03823a4c103812b0ed60abc15a83bf1a8e2bc43148aee856b0ac45f68c01180a2dc40298306856318b43158c2a855f061c1df8c33185e18bc60342a982760824124802702ea114c081853b0302066c11380fd04b2161c64f802d09321c84309416f82760e9c044819b044e05bc153c1670e3d05be09d871f02760e9c044819b044e1dac08185ff01fa095c1f3877102de0a961588d1f0ef50a8e13f816787d20292025c17503020924044802f01ae06cc0258a7d0285009e0cd822701fa04ec118828d02ce04ec118825705460134136877f0336089c04480fd1baa009c11b811b042e01643b4877312061d9a0b3c2a3009a04ec0c6819b044e095c0b380fd04620a341ce844f02fd0a8e0cd82570546242c1e4807305350a8e09d82310336089c07e83a7051b170421f8730830b00f41e4416585ca061410481770492114c1c28137051a04f4145818102060e8c13b8613093203641d38731034e059207dc21101f6085a14ec0b9012631ba0b2c19b091a05941c080b9053732143af4165921e1d7c04b80930f31009629d802480cf0594033416f82de019a011c02300cd01f603e806681bb037403342198432019a041c08300cd08ae115806683f707ec0334295886e019a144ce1900cd06ee0dd806681a3034403342839c2a019a028c05100cd027604e8066820f041c03341038206019a075c0eb00cd06de0db806681b3036403342098412019a0cbc19700cd09ee4898066816f02dc033415f82be019a063c0c700cd07b60f6806680eb01d403340a7814e019a13bce6d00cd09c6460806684df246c033426d922e019a135c8bf00cd099e63f806684cb360403342638c2e019a12fcaa500cd09766ac806684b7310403342599a3a019a12bcd6100cd095626c806684a734fc033424f8bee019a126cccb00cd092e6678066849312f4033424788ea019a122c4b100cd090632e8066847f12fc03342378cc6019a11ac66100cd08c626b8066845f134403342278966019a070c0e1031907d61818009087d07c60338119022e0e9473683a700ca12f41e58e1d03e9075e12c803a838f1e9c2bb40c983c60322037c06f00cd07161a08c7302f9070e21f8e26837f02240b581a7838a1572039c03300e5))) (q (q (ReplayFast.packedGroup 6 0x1d4c3aa87590dee31f438486a3088206ac240847d0c7e0f1443d400583ee095c0b68021000a064c0c88029089e00c41d3803d1a2205fa018c1f7000a00840c9819102460824018816d04ae027401381fb006e041c2c58e3b044201e2014c3a5073e00f4093400583ee0824010803102da095c04e8027049207ec043800501120df414a845102d20b2c0b585ff0b9e1264014813309fa076c0358221025501ae0e080b9040e088409f8b9516222df40cc8b80806306ec272837d000900860b6825703ee013403a81030042096c0358499074e0d741bd402183ee027412b804d00ea01f4625823102ca08241248453070a040c2ff816d004e07ec2d28021006202941f4807e806307ec0fb809d04ae08c403a81030bfe013403e8165010200c408c40818582062405e80c480ff040c2ff81f704ae02740fd821704560a92018c1f70462013403a807d02ca0824124845306fa040c2ff819b094605b412b809d004e07ec71d8a6d022e02fc01887c506661f444c0874718ea195a018c5ff05b2128c24f87530eaa1d5c63e86790cf600c44c0824b07560f8c4ac8632806320cc4158a95101d008603c8e3b002a29b40728117017e038c1148151159e2eb40108b95047600c45be4079823201e40768aad018501ee05c8035034e02ea03cc7a70ed6071c1e08ae880eb05b412b804d03ee05a403583a7074a113c0b181fb00ea0c2468881bf0442174203ac04d023205b412b81f702d201ac1d383a5089e058c0fd82210ba2344410d875e80d707ec02fc03705d5010e07883e707d21dc2016ca2519de0ba4016403382ae007e06987a718c9001e2ae801f00d6037c019800d0122023c49c810d01c6010c032800700fe0ba412c401f80d6037c019800d0122023c49c810d01c6010c03280070162137c296801f00be07dc0c5812102820dea02fc2370b8d007e058854703e9001e05883230cda01ec003840503f607d2003c07b0a5e0c8c03c80e5060a0bfc10282d700ea07dc02f80070102043c5fd8beb003e2b7a040c5b70415001e08a800680f702c403d82ff00ea01fe2a581f71b3901ee03d80090646101428181fb0b0101ee19181fd080a15a471340798a5a13d2035c033064601441a180ff03f228040358bc3146101ae0fc834313e22f0c1864033864600cc02881f9155a087c140866c80670c8c06f807f09de046404c8097044a01ac03c839b006501e60fa854a80d70e64063406783ae0122029c11d11da23dc3578876803f007c0e786ad1ae5012e0fb818a806708dc1184031803e1672016c725182500ae0fd8023010e00141be813b049208242298169005309241178209073a095424c8450804700141be813b04920824229845102d2264a002c0330102001401180290276092411780fd032e009c141820904ae0134044802b005a09643af80870a86092409d80890202059c36e88cb1d56173c066815d030d00b6044877107d220ea015c5a507ce03c2014c13b0a860e741c180870462092411780fd0916065c013828304ae013401585af17160ef4014402b8276150c1ce8383010e092411780fd0916065c01382830462095c3178ba1077a16cc014c83b009a04ec08d871f089e33342c58dad031a144c14b80310299008e00280810066013409d8023170a18bc5c840238052150c09d839d0706021c0268089005603dc080802d004603343178b34805b2bb40668b288057150c09d8249045e03f4246848b032e009c141823104ae0134044876b005607bc5ff8c0301b616cc3b8825901f6188c6038c09199a162c6d6844f0a262c940a6877e805704ec0cb802705060134044802d0056033406d804b0c5e04f459a404b832e0a0c64f82a30c5e16945f7842d166900b609d8249045e122c0cb80270506082412b804d01122634082877f005a29b471d815501b500b63b5862f0dc500a609d8087032e009c141804d01123aac0668029020200ae3b586e30c5e07ba014caed004718bc57b40058066008c0148c27004e30c40158bc909f62e4c0268c010276092411780fd091608c412b8089085e021c016844f031a2dcc1588c330b16036413a803117e20aac00286ab039a084c10380db15f1001602985a10d32078400282290342068c06f8b36806304ec026818d08ae03bc4c7402d827630ac026802d180100ae09d8c2b009a3004015844f005b189c61a402b82760134600818d089a0ac4619402982760824124802b00620e4c014845080570e4c09d8249045e03f4104803304ae01342288453114605d461482a102f1008e09d8249010208bc07e80330412095c0268089010e008c1c9845109ca114c2ff88a302ea05a401482a113260964015813f173500ae10b819516ba102461e40298cda142401b81fb1b4d008e043813b032e009c141823104ae0134044839d0706008c014825900562b0c033804b04da3aac22680cd005a01ac1de80f880d71dac0808afb1606101c457404b8276092411780fd032e009c14182570112022c09d808904ae009c025402b8276013412c8087032e009c14182570112057c015876b009701e4026804a8057021c0af804d04b200ac025c175089a05ba016cb89173e18b45d4402b8276013412c877f00b100a6011813b073a021c124822f01fa123424580270462095c0268089005209b40c6844f005605fc2898be10bf6) (ReplayFast.packedGroup 6 0x14c107810e8017022408b86d90016003409a800f92160372006c1f70002000c12e400b8112045c0308107034e0004175815b002e01cc06e4007847e000400181f7016d00060fb8000800b000c0038a250a0a00842f94001800a08cc0058227045e0034191817d000100360068003025d003600c8343001600140268359193e27c41af823f044e022411a8003001a06f406a80851a5e14e46538ca9028e17d40e5400d8032002c002804d193e27c41af8491046a000c126827104fa07cc0ce86110395002e00280890369001600282770022003c002800b0026093c0d386d9022e01cc00680510175004e00d80128023006c005826504c60564008801380021d7a008c0730225003e1748028800b00141d2801b0046002c1748a1500321854001823104020d5c007818b06ba00540098065022e050c1b78373003e004420940158016003c1ae818b004608c41ab83550402006c38382e9092a124c002801900060e1c70e84e709be1aa41438311002a005c69b81a7012e024c0ce814e802b0804005802305d2006c00c8615047e001400181390029003e100801b00461c1c00582e90032185411f8485091e00140018177001e01a40dc8173070e137c3548427002b0dec01286d903e20f2c00a40258c2a346c12181150065008e11f801b000a00640c98191024605cc03483a48037001400c82e703220e9467b841f038900561058022801700141d3400789c627ca002c0190006006c012800506820b9c2bf8107032608e4021806f0016050a002c01b004a08c411a80190006009c00a8c71000e07b4037823f0242001436c83cb005500166388003003207b411f854b0e9208c411a802d000a0674015c1150045001600c8003015e0012003c0270006006c0128231046a00640e18007048a0d3c0908073007200fc111801e800f000c013822f047e048401581b50db2001c03980ba8057000c0d38042802b00641a18355002a0642013c01b1b3900962978019000604c42a5401b8a620064012801b0321009600c81d90716000c100802d04d614c4174801901c22c5c1c34023821e01da00fc17b003d006612b802b0006008c0b680eb027614a401280e5020e069c08b802705d20b9c0318b5513261a2c081800702d600640bc81eb18ba2fe438c8ada805700ac017875f02760e9401b816d0a52069c36c811700e60e1405d805101c500be01b816d005e0ba4075824901ca00c41278c850b16004401c80cd014100c62ee816d011a00bc17382e9006e03ac01d835706aa05e4018813b0492099c09c841902ee026c139403b84be05e201bc13b074d00be09d83a702da04ec0c881690326041c01880eb0492000c0a9803d02fe1c7c0b58449006e067c122802f0832035c1628095165a3514074875e806f00f424c837a805327c401440318916066a014c003006208e400082e9020e00a400182e9020e26dc06f835f046a08e42cf8021006e173c09e8b2f168e18b459d403798e20bf4174835f046a000c2cf832100423134611862f0c5a31646328cd113e900c62c78bfa8053033c012c0030336089c0214021848e008417481af0e4a0c840a080e1048a094c0cd80250b0a09a402d402580420ba41238141048a066c11880e1193e15ac30a80148043091c00182310cce08240e94015846e07dc08380210029007e11a82370191005600f87e103ee098c00a8193024605cc034823703ee0e7c0c98263020e08d4016802506de010a012c12d0082052c301806d02ae1e3200fc1f7046a007c034802904c605cc0918193071a020c01289088053041c0fb8235014608fc4db824f008d007e08381f7046e007c010c0a3047e09dc021401f846e167c00081e301a6310c1ee8b48802b041c0fb819700b600540ba8129001e08d411b8399156e0a24021824d050602cc10e87111c4e261460980058002078c00f4003800a07ec00187c5006e00140fd8029004200c40728166806f000c00281fb006e1f140fb82310482065c0fd8029004203940028603044e000c24f88330ea61c0c63e803b0af206dc1e6817104220d8c1fb84ad08c2103a01dc1f70412089c0fd80290042039401d8071138a20b41b7804f12a6108a01bc003000a07ec3e28031805208f40104003800a1eec00281fb00520084072822100b202a412887d50b860d1c0b087d703ce000c0a44005800a096c0148183004100a600287e0804307dc0fd80050ebe069408382d9004200a4172803104de011439d8747006e1f24025822d0fa1012e419820f1cfd00de00281fb03ee0694083802100520b942ae80bf006e1d6435182090db202240d38ae5035605140258c15006a04dc2928065069e0cf4088889e808b31d401bce6f0f92063c0228d2c806307dc3af80890aba041c01080290462082436c81a703f6001411380d1006203cc056834f00ca005c09b820d0ebe008401481f7044e041c1728231000a034408f80318db207dc04481a70d0602ac1d4402983f60014018400d83ee02240d3800d01c6015c0a1896e804307dc118819704121b6404481a70aba07ec002824501961b0c01085490a8e16fc02e8029006302d43ed4029848a05042f54021848a07dc04481a70aba032c36c8209000a09ec361809f017e06941d38cdd06c60df420f80650352039c66f80e303be05142138cb10ab6177419686031c7a)) (q (ReplayFast.packedGroup 3 0x4001825d03ee1b6400283090112069c000800301fa00240cd80bb03e20122002c1f70112069c10481170db200040018005048a032c12e80090d8500160fb8089034e045c08386d90002000c00280e1006a001c1488137051601941cf834f1216007412e40078db2001c0058089022e003c0fb800501c2022436c80350286049458b81070002045c0d38197001a01ec14180e30a0e0bac00183471d160152006c00b03ee022400280e10db200d408b80b10f360d3a005c0010006029a002c107000200140b4805e800b07dc11881070002000c00580050c8e36a434580fd00120b9413780670112045c05f80010006) (ReplayFast.packedGroup 0 0x60fbc000875e8007000c3f2400183ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26050 : (runProg 6 (evenMask 217) (s26050,get4 s26050 0) p26050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u81 := (R (R (R (R Z4126 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84) u103 103)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s26050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5104 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z6414,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z7691,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z5313 u20 20) u84 84),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1335,Z6644,Z1335,Z1335⟩,(R u45 Z2306 45),Z3352⟩,⟨⟨(R u40 Z368 40),Z5954,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u93 Z1491 93),Z7022,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2532 49),Z3707⟩,⟨⟨(R u76 Z605 76),Z6146,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z7420 u80 80),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2781,Z4782⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5131 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),Z6496,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2182,Z7725,Z2182,Z2182⟩,(R u60 Z3056 60)⟩,⟨⟨Z263,(R (R Z5354 u20 20) u84 84),Z263,Z263⟩,⟨Z1357,Z6678,Z1357,Z1357⟩,(R u109 Z2328 109),Z3463⟩,⟨⟨Z429,Z6006,Z429,Z429⟩,⟨(R u93 Z1527 93),Z7090,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨Z724,Z6198,Z724,Z724⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z7469 u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4822⟩⟩,⟨⟨⟨Z87,(R (R Z5173 u14 14) u78 78),Z87,Z87⟩,⟨(R Z1196 u88 88),Z6544,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2215 u47 47),Z7789,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u39 Z309 39),(R (R Z5408 u20 20) u84 84),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1391,Z6720,Z1391,Z1391⟩,(R u109 Z2421 109),Z3547⟩,⟨⟨(R u76 Z501 76),Z6046,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1580 93),Z7158,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2626,Z3864⟩,⟨⟨Z797,Z6274,Z797,Z797⟩,⟨(R u40 Z1940 40),Z7513,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2877,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5208,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z6582,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u60 Z2245 60),Z7846,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3306⟩,⟨⟨(R Z351 u103 103),Z5589,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1426 60),(R Z6886 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R u76 Z544 76),Z6090,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7281,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2749,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6344 u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u39 Z1996 39),Z7550,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z2959 60),(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5111 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1096 24),Z6426,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2151,Z7695,Z2151,Z2151⟩,(R u63 Z3012 63)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5323 u20 20) u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1344,Z6654,Z1344,Z1344⟩,(R u109 Z2315 109),Z3359⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z5966,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨(R u93 Z1495 93),Z7054,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),Z3719⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6154,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u100 Z1846 100),(R Z7438 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2785,(R (R Z4788 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5136 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z6510,Z1148,Z1148⟩,⟨Z2186,Z7738,Z2186,Z2186⟩,(R u60 Z3066 60)⟩,⟨⟨Z276,(R (R Z5368 u20 20) u84 84),Z276,Z276⟩,⟨Z1362,Z6684,Z1362,Z1362⟩,(R u45 Z2332 45),Z3471⟩,⟨⟨(R u65 Z447 65),Z6014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),Z7118,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2590 49),Z3794⟩,⟨⟨(R Z748 u47 47),Z6212,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1871,(R Z7476 u80 80),Z1871,Z1871⟩,(R u40 Z2843 40),Z4836⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5179 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z6552,Z1200,Z1200⟩,⟨Z2231,Z7821,Z2231,Z2231⟩,Z3197⟩,⟨⟨Z321,Z5437,Z321,Z321⟩,⟨Z1396,Z6745,Z1396,Z1396⟩,(R u40 Z2453 40),Z3579⟩,⟨⟨Z528,Z6060,Z528,Z528⟩,⟨(R u93 Z1591 93),Z7168,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u100 Z2666 100),Z3874⟩,⟨⟨Z883,(R Z6300 u80 80),Z883,Z883⟩,⟨Z1967,Z7525,Z1967,Z1967⟩,(R (R Z2891 u88 88) u104 104),(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5233,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z6590,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2269,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z355,Z5619,Z355,Z355⟩,⟨(R u76 Z1451 76),(R Z6943 u80 80),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2515 113),Z3639⟩,⟨⟨(R u76 Z548 76),(R Z6098 u64 64),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1734 u33 33) u36 36),(R Z7304 u80 80),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,Z2764,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z980,Z6366,Z980,Z980⟩,⟨(R u40 (R u39 Z2034 39) 40),Z7559,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2979,(R (R Z5088 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5118 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),Z6434,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2158,Z7712,Z2158,Z2158⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5331 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,Z6662,Z1349,Z1349⟩,(R u109 Z2319 109),Z3375⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5980,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1499 93),(R Z7079 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z6164,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u100 Z1853 100),(R Z7446 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u63 Z2796 63),(R (R Z4794 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5144 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1155 24),Z6518,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2191,Z7754,Z2191,Z2191⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z289,(R (R Z5384 u20 20) u84 84),Z289,Z289⟩,⟨Z1374,Z6693,Z1374,Z1374⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨Z479,Z6021,Z479,Z479⟩,⟨(R u29 Z1556 29),Z7125,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2604 113),Z3811⟩,⟨⟨(R Z771 u80 80),Z6220,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u109 Z1906 109),(R Z7484 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 (R u24 Z2850 24) 40),Z4874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5188 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1209 24),Z6560,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2236,(R Z7831 u64 64),Z2236,Z2236⟩,Z3209⟩,⟨⟨Z332,Z5514,Z332,Z332⟩,⟨Z1409,(R Z6791 u80 80),Z1409,Z1409⟩,(R (R Z2483 u80 80) u104 104),Z3595⟩,⟨⟨(R Z535 u12 12),Z6068,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u24 Z1623 24),(R Z7199 u80 80),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u113 Z2713 113),Z3881⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6324 u80 80),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1973 u104 104),Z7534,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2927 113),(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5247,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1299 93),(R Z6598 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u76 Z2275 76),Z3319⟩,⟨⟨(R u24 Z359 24),Z5732,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6986,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2524 49),Z3647⟩,⟨⟨Z557,Z6118,Z557,Z557⟩,⟨(R u100 Z1751 100),Z7343,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2772,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6382,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u40 Z2044 40),Z7591,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2991,(R (R Z5093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5123 u14 14) u78 78),Z35,Z35⟩,⟨Z1138,Z6442,Z1138,Z1138⟩,⟨Z2171,Z7719,Z2171,Z2171⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5343 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z6670 u64 64),Z1353,Z1353⟩,(R u109 Z2323 109),Z3422⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5994,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1504 29),Z7085,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2575,Z3756⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6190,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u100 Z1860 100),(R Z7454 u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2834 u103 103) u127 127),Z4809⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5160 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,Z6528,Z1187,Z1187⟩,⟨Z2204,Z7761,Z2204,Z2204⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z297 u78 78),(R (R Z5399 u20 20) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1383,Z6704,Z1383,Z1383⟩,(R u109 Z2361 109),Z3505⟩,⟨⟨(R u76 Z489 76),Z6030,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7152,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2614 113),Z3854⟩,⟨⟨Z776,Z6238,Z776,Z776⟩,⟨(R u40 Z1925 40),Z7491,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u40 (R u24 Z2859 24) 40),Z4899⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5197 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1216 24),(R Z6568 u64 64),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2240,Z7838,Z2240,Z2240⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z347,Z5528,Z347,Z347⟩,⟨Z1413,Z6864,Z1413,Z1413⟩,(R (R Z2487 u80 80) u104 104),Z3615⟩,⟨⟨(R u76 Z539 76),Z6082,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7242,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2731,Z3885⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6338 u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z1978 39) 40),(R Z7538 u64 64),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,(R u113 Z2939 113),(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5278,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1321,Z6634,Z1321,Z1321⟩,(R u100 (R u76 Z2283 76) 100),Z3333⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z5797,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨(R u93 Z1487 93),Z6995,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨(R u76 Z595 76),Z6134,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1756,(R Z7402 u80 80),Z1756,Z1756⟩,Z2776,Z4770⟩,⟨⟨(R u93 Z1070 93),(R Z6398 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2090 45),Z7624,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z2996 u124 124),(R (R Z5098 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5106 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),Z6416,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2136,Z7692,Z2136,Z2136⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u76 Z178 76),(R (R Z5314 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1337,Z6645,Z1337,Z1337⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3353⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z5956,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨(R u93 Z1492 93),Z7024,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨(R u76 Z606 76),Z6148,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u100 Z1799 100),(R Z7421 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2782,(R (R Z4784 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5132 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z6500,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2183,Z7728,Z2183,Z2183⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z268 u14 14),(R (R Z5358 u20 20) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1358,Z6680,Z1358,Z1358⟩,Z2329,Z3465⟩,⟨⟨(R u65 Z434 65),Z6008,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z7091,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),Z3764⟩,⟨⟨Z729,Z6200,Z729,Z729⟩,⟨(R u100 Z1868 100),(R Z7471 u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z2839 u103 103) u127 127),Z4824⟩⟩,⟨⟨⟨Z88,(R (R Z5174 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1197 u88 88),Z6546,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,Z7792,Z2223,Z2223⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u39 Z310 39),(R (R Z5413 u20 20) u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1393,Z6729,Z1393,Z1393⟩,Z2435,Z3550⟩,⟨⟨(R Z510 u78 78),Z6050,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1581 93),Z7160,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,Z3866⟩,⟨⟨(R (R Z798 u12 12) u14 14),Z6278,(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,⟨Z1943,Z7515,Z1943,Z1943⟩,(R Z2887 u104 104),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5211,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z6584,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u60 Z2248 60),(R Z7848 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3310⟩,⟨⟨(R Z352 u103 103),Z5601,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1440,(R Z6932 u80 80),Z1440,Z1440⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R u76 Z545 76),Z6092,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1712,Z7285,Z1712,Z1712⟩,Z2750,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6350,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R u39 Z2003 39) u47 47),Z7552,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u60 Z2962 60),(R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5113 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1106 24),Z6428,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2152,Z7698,Z2152,Z2152⟩,(R u63 Z3018 63)⟩,⟨⟨Z194,(R (R Z5325 u20 20) u84 84),Z194,Z194⟩,⟨Z1345,Z6656,Z1345,Z1345⟩,(R u109 Z2316 109),Z3368⟩,⟨⟨(R u40 (R u24 Z373 24) 40),(R Z5970 u80 80),(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨(R u93 Z1496 93),(R Z7068 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),Z3722⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z6156,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u100 Z1847 100),(R Z7439 u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2786,(R (R Z4790 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5139 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1149 24),Z6512,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2187,Z7748,Z2187,Z2187⟩,(R u60 Z3067 60)⟩,⟨⟨Z277,(R (R Z5369 u20 20) u84 84),Z277,Z277⟩,⟨Z1368,(R Z6688 u64 64),Z1368,Z1368⟩,(R u45 Z2334 45),Z3488⟩,⟨⟨Z455,Z6016,Z455,Z455⟩,⟨(R u93 Z1535 93),Z7121,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2591 49),Z3795⟩,⟨⟨(R Z750 u47 47),Z6214,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7477 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u24 Z2844 24),Z4857⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5181 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1203 24),Z6554,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2232,Z7825,Z2232,Z2232⟩,Z3198⟩,⟨⟨Z328,Z5441,Z328,Z328⟩,⟨Z1406,Z6746,Z1406,Z1406⟩,(R (R Z2458 u47 47) u64 64),Z3589⟩,⟨⟨Z531,Z6062,Z531,Z531⟩,⟨(R u93 Z1593 93),Z7170,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2676 u84 84) u124 124),Z3875⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R Z6310 u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1969,Z7527,Z1969,Z1969⟩,(R (R Z2892 u88 88) u104 104),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5238,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z6592,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u100 Z2270 100),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),Z5657,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6944 u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3641⟩,⟨⟨Z551,(R Z6110 u80 80),Z551,Z551⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z7305 u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,Z2768,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6368,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z7562,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2982,(R (R Z5089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5120 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z6436,Z1114,Z1114⟩,⟨Z2159,Z7715,Z2159,Z2159⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5334 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,Z6664,Z1350,Z1350⟩,(R u109 Z2320 109),Z3382⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5988,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1500,(R Z7080 u80 80),Z1500,Z1500⟩,(R u113 Z2557 113),Z3737⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z6174 u80 80),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u100 Z1854 100),(R Z7447 u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z4795 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5146 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1158 24),Z6520,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2197,Z7756,Z2197,Z2197⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R Z5385 u20 20) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1377,Z6694,Z1377,Z1377⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z6022,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7126,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2605 113),Z3813⟩,⟨⟨(R Z772 u80 80),Z6224,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u109 Z1917 109),(R Z7486 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u40 Z2852 40),Z4885⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5193 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1210 24),Z6562,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2237,(R Z7832 u64 64),Z2237,Z2237⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z334,Z5517,Z334,Z334⟩,⟨Z1410,Z6796,Z1410,Z1410⟩,(R Z2484 u80 80),Z3596⟩,⟨⟨(R Z536 u12 12),Z6074,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1629 u64 64),(R Z7200 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2714 113),Z3882⟩,⟨⟨Z926,(R Z6328 u80 80),Z926,Z926⟩,⟨(R Z1974 u104 104),Z7535,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2928 113),(R (R (R (R Z5073 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5256,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1304 u81 81),(R Z6600 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u100 (R u76 Z2277 76) 100),Z3320⟩,⟨⟨(R u40 Z360 40),Z5734,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1484 93),Z6987,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3649⟩,⟨⟨Z564,Z6120,Z564,Z564⟩,⟨(R u100 Z1752 100),Z7356,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2773,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),Z6386,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u40 Z2045 40),Z7592,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R Z2993 u124 124),(R (R Z5095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5125 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z6444,Z1140,Z1140⟩,⟨Z2176,Z7720,Z2176,Z2176⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5345 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,(R Z6672 u64 64),Z1354,Z1354⟩,(R u109 Z2324 109),Z3427⟩,⟨⟨Z406,Z5996,Z406,Z406⟩,⟨(R u29 Z1505 29),Z7086,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6192,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u100 Z1864 100),(R Z7458 u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2835 u127 127),Z4811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5161 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z6534,Z1192,Z1192⟩,⟨Z2209,Z7776,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z5401 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1388,(R Z6712 u64 64),Z1388,Z1388⟩,(R u109 Z2363 109),Z3506⟩,⟨⟨Z495,Z6034,Z495,Z495⟩,⟨(R u29 Z1567 29),Z7154,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2615 113),Z3858⟩,⟨⟨Z785,Z6260,Z785,Z785⟩,⟨(R u40 Z1935 40),Z7492,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2867,(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5201 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1217 24),Z6576,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2241,Z7840,Z2241,Z2241⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z348 u103 103),Z5555,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1414,Z6875,Z1414,Z1414⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨(R u76 Z541 76),Z6084,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1655 u80 80),Z7259,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2734,Z3886⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6340 u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7546,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2942,(R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z5283,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1322,Z6636,Z1322,Z1322⟩,(R u100 (R u76 Z2286 76) 100),Z3335⟩,⟨⟨(R u24 Z365 24),Z5798,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1488 93),Z7016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2529 49),Z3689⟩,⟨⟨(R u76 Z599 76),Z6136,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1763 u97 97),(R Z7406 u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2777,Z4773⟩,⟨⟨(R u93 Z1076 93),Z6408,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),Z7625,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2997,(R (R Z5100 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5108 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1091 u81 81),Z6422,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2138,Z7693,Z2138,Z2138⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u100 Z180 100),(R (R Z5316 u20 20) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1341,Z6648,Z1341,Z1341⟩,(R u109 Z2313 109),Z3355⟩,⟨⟨(R u24 Z370 24),Z5958,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u93 Z1493 93),Z7029,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R u76 Z607 76),Z6150,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u100 Z1800 100),(R Z7434 u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2783,(R (R Z4785 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5133 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z6506,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2184,Z7730,Z2184,Z2184⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z269 u14 14),(R (R Z5359 u20 20) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1359,Z6681,Z1359,Z1359⟩,(R u45 Z2330 45),Z3469⟩,⟨⟨(R u65 Z440 65),Z6010,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),Z7092,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2588 49),Z3765⟩,⟨⟨Z741,Z6208,Z741,Z741⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z7472 u80 80),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z2840,Z4827⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5176 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),Z6548,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,Z7818,Z2224,Z2224⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u39 Z316 39),Z5422,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1394,(R Z6733 u80 80),Z1394,Z1394⟩,(R u40 Z2446 40),Z3563⟩,⟨⟨Z512,Z6052,Z512,Z512⟩,⟨(R u93 Z1582 93),Z7165,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2651 u20 20) u36 36),Z3868⟩,⟨⟨(R Z802 u12 12),(R Z6294 u80 80),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1949,Z7522,Z1949,Z1949⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5223,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z6586,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2254 60),Z7849,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z353,Z5606,Z353,Z353⟩,⟨(R u76 Z1442 76),(R Z6935 u80 80),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2511 113),Z3635⟩,⟨⟨(R u76 Z546 76),Z6094,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1729,(R Z7298 u80 80),Z1729,Z1729⟩,Z2754,(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6358,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z7553,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2965,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5115 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1107 24),Z6430,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,Z7699,Z2156,Z2156⟩,Z3041⟩,⟨⟨(R u1 Z195 1),(R (R Z5328 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z6658,Z1347,Z1347⟩,(R u109 Z2317 109),Z3370⟩,⟨⟨Z380,Z5974,Z380,Z380⟩,⟨(R u93 Z1497 93),(R Z7071 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2554 113),Z3726⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z6158,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u100 Z1848 100),(R Z7441 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2787,(R (R Z4792 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5141 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1153 24),Z6514,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2188,Z7749,Z2188,Z2188⟩,(R u60 Z3068 60)⟩,⟨⟨Z285,(R (R Z5371 u20 20) u84 84),Z285,Z285⟩,⟨Z1369,Z6690,Z1369,Z1369⟩,(R u45 Z2335 45),Z3489⟩,⟨⟨Z459,Z6018,Z459,Z459⟩,⟨Z1553,Z7122,Z1553,Z1553⟩,(R u113 Z2602 113),Z3799⟩,⟨⟨Z767,Z6216,Z767,Z767⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7480 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u40 Z2846 40),Z4871⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5183 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1204 24),Z6556,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2233,Z7828,Z2233,Z2233⟩,Z3207⟩,⟨⟨Z329,Z5474,Z329,Z329⟩,⟨Z1407,Z6759,Z1407,Z1407⟩,Z2467,Z3591⟩,⟨⟨(R Z533 u12 12),Z6064,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1606,(R Z7192 u80 80),Z1606,Z1606⟩,(R u49 Z2682 49),Z3876⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R Z6312 u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1971 u104 104),Z7532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u49 Z2895 49),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z5240,Z139,Z139⟩,⟨(R u93 Z1292 93),Z6594,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u76 Z2272 76),Z3317⟩,⟨⟨(R u40 Z357 40),Z5659,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1468 29),Z6982,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2522,Z3642⟩,⟨⟨Z554,(R Z6112 u80 80),Z554,Z554⟩,⟨(R (R Z1736 u33 33) u36 36),Z7311,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2769,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6374,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7578,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2989,(R (R Z5090 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5121 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z6438,Z1127,Z1127⟩,⟨Z2162,Z7716,Z2162,Z2162⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5335 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,Z6666,Z1351,Z1351⟩,(R u109 Z2321 109),Z3410⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5990,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),Z7082,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z3739⟩,⟨⟨Z618,Z6178,Z618,Z618⟩,⟨(R u100 Z1858 100),(R Z7450 u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2817,Z4804⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5158 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6522,Z1167,Z1167⟩,⟨Z2198,Z7757,Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z5386 u20 20) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1380,Z6696,Z1380,Z1380⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R Z483 u12 12),Z6024,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1564 29),Z7130,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3816⟩,⟨⟨(R Z773 u80 80),Z6228,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7487 u64 64) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u24 Z2853 24),Z4887⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5194 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1211 24),Z6564,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2238,Z7833,Z2238,Z2238⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z340,Z5519,Z340,Z340⟩,⟨Z1411,Z6801,Z1411,Z1411⟩,(R (R Z2485 u80 80) u104 104),Z3613⟩,⟨⟨(R Z537 u12 12),Z6078,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1639,Z7206,Z1639,Z1639⟩,(R u113 Z2719 113),Z3883⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6330 u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1975,Z7536,Z1975,Z1975⟩,(R u113 Z2933 113),(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5261,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1307,Z6630,Z1307,Z1307⟩,(R u100 Z2279 100),Z3328⟩,⟨⟨(R u24 Z361 24),Z5736,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨(R u93 Z1485 93),Z6989,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),Z3651⟩,⟨⟨(R u76 Z593 76),Z6130,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u100 Z1753 100),Z7383,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2774,(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z1042,Z6390,Z1042,Z1042⟩,⟨(R u40 (R Z2056 u36 36) 40),Z7612,(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R Z2994 u124 124),(R (R Z5096 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5127 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R Z6446 u64 64),Z1141,Z1141⟩,⟨Z2177,Z7721,Z2177,Z2177⟩,(R u60 Z3054 60)⟩,⟨⟨Z244,(R (R Z5350 u20 20) u84 84),Z244,Z244⟩,⟨Z1355,Z6674,Z1355,Z1355⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R u1 Z408 1),Z6002,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z7088,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2577 49),Z3759⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6194,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z7459 u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R Z2836 u103 103),Z4815⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5163 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6536,Z1193,Z1193⟩,⟨(R Z2210 u47 47),Z7779,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3158⟩,⟨⟨(R Z299 u78 78),(R (R Z5403 u20 20) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1389,Z6713,Z1389,Z1389⟩,(R u109 Z2409 109),Z3545⟩,⟨⟨(R u76 Z499 76),Z6036,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7155,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2616 113),Z3860⟩,⟨⟨Z786,Z6270,Z786,Z786⟩,⟨(R u40 Z1936 40),Z7494,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2868,(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5204 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1221 24),Z6578,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2242,Z7843,Z2242,Z2242⟩,Z3304⟩,⟨⟨(R Z349 u103 103),Z5568,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u60 Z1417 60),Z6876,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3619⟩,⟨⟨(R u76 Z542 76),Z6086,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7262,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2736,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R Z934 u81 81),(R Z6341 u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7548,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2946,(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5296,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1327,Z6638,Z1327,Z1327⟩,(R u45 Z2298 45),Z3339⟩,⟨⟨(R u40 Z366 40),Z5839,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1489 93),Z7017,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2530 49),Z3690⟩,⟨⟨(R u76 Z600 76),Z6142,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1765,(R Z7408 u80 80),Z1765,Z1765⟩,Z2778,Z4777⟩,⟨⟨(R u93 Z1077 93),Z6410,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z7688,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124),(R (R Z5102 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5109 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,Z6424,Z1095,Z1095⟩,⟨Z2150,Z7694,Z2150,Z2150⟩,(R u60 Z3009 60)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z5318 u20 20) u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1342,(R Z6650 u64 64),Z1342,Z1342⟩,(R u109 Z2314 109),Z3357⟩,⟨⟨(R u40 Z371 40),Z5962,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u93 Z1494 93),Z7039,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2551 113),Z3716⟩,⟨⟨(R u76 Z611 76),Z6152,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7437 u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2784,(R (R Z4786 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5134 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),Z6508,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2185,Z7735,Z2185,Z2185⟩,(R u60 Z3062 60)⟩,⟨⟨Z270,(R (R Z5364 u20 20) u84 84),Z270,Z270⟩,⟨Z1360,Z6682,Z1360,Z1360⟩,(R u45 Z2331 45),Z3470⟩,⟨⟨(R u65 Z441 65),Z6012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),Z7093,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2589 49),Z3793⟩,⟨⟨(R Z747 u47 47),Z6210,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z7474 u80 80),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z2841,Z4831⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5178 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),Z6550,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2225,Z7820,Z2225,Z2225⟩,Z3195⟩,⟨⟨(R u39 Z320 39),Z5432,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,Z6741,Z1395,Z1395⟩,(R u40 Z2450 40),Z3575⟩,⟨⟨Z524,Z6058,Z524,Z524⟩,⟨(R u93 Z1590 93),Z7167,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u100 Z2660 100),Z3873⟩,⟨⟨(R (R Z803 u12 12) u14 14),(R Z6298 u80 80),(R (R Z803 u12 12) u14 14),(R (R Z803 u12 12) u14 14)⟩,⟨Z1956,Z7524,Z1956,Z1956⟩,(R (R Z2890 u88 88) u104 104),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z6588,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7851 u64 64),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z354,Z5618,Z354,Z354⟩,⟨(R u76 Z1445 76),(R Z6941 u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2512 113),Z3637⟩,⟨⟨(R u76 Z547 76),Z6096,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1733 u33 33) u36 36),(R Z7300 u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,Z2757,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z979,Z6362,Z979,Z979⟩,⟨(R u40 (R u39 Z2033 39) 40),Z7557,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,Z2978,(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5116 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),Z6432,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2157,Z7702,Z2157,Z2157⟩,Z3045⟩,⟨⟨Z218,(R (R Z5329 u20 20) u84 84),Z218,Z218⟩,⟨Z1348,Z6660,Z1348,Z1348⟩,(R u109 Z2318 109),Z3373⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5978,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1498 93),(R Z7076 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2555 113),Z3729⟩,⟨⟨(R u76 Z615 76),Z6162,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u100 Z1852 100),(R Z7442 u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u63 (R u39 Z2795 39) 63),(R (R Z4793 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5142 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1154 24),Z6516,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2189,Z7751,Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨Z286,(R (R Z5383 u20 20) u84 84),Z286,Z286⟩,⟨Z1370,Z6692,Z1370,Z1370⟩,(R u45 Z2337 45),Z3491⟩,⟨⟨Z469,Z6020,Z469,Z469⟩,⟨(R u29 Z1554 29),Z7124,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z3800⟩,⟨⟨Z768,Z6218,Z768,Z768⟩,⟨(R u109 Z1905 109),(R Z7481 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u24 Z2847 24),Z4872⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5185 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1205 24),Z6558,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2235,Z7830,Z2235,Z2235⟩,Z3208⟩,⟨⟨Z331,Z5477,Z331,Z331⟩,⟨Z1408,(R Z6790 u80 80),Z1408,Z1408⟩,(R Z2482 u104 104),Z3593⟩,⟨⟨(R Z534 u12 12),Z6066,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u24 Z1620 24),(R Z7195 u80 80),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u113 Z2708 113),Z3880⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6316 u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1972 u104 104),Z7533,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2921 113),(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z5245,Z141,Z141⟩,⟨(R u93 Z1293 93),Z6596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u100 Z2273 100),Z3318⟩,⟨⟨Z358,Z5694,Z358,Z358⟩,⟨(R u29 Z1469 29),Z6985,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2523 49),Z3644⟩,⟨⟨Z555,Z6114,Z555,Z555⟩,⟨(R u100 Z1749 100),Z7313,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2770,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6378,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u40 (R u39 Z2040 39) 40),Z7590,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2990,(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5122 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1131,Z6440,Z1131,Z1131⟩,⟨Z2164,Z7718,Z2164,Z2164⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5336 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,Z6668,Z1352,Z1352⟩,(R u109 Z2322 109),Z3413⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5992,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),Z7084,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2574,Z3741⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6182,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u100 Z1859 100),(R Z7451 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2820,Z4808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5159 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z6524,Z1186,Z1186⟩,⟨Z2199,Z7759,Z2199,Z2199⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z296,(R (R Z5388 u20 20) u84 84),Z296,Z296⟩,⟨Z1382,(R Z6698 u64 64),Z1382,Z1382⟩,(R u109 Z2360 109),Z3500⟩,⟨⟨(R u76 Z488 76),(R Z6026 u64 64),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1565 29),Z7131,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨(R Z774 u80 80),(R Z6230 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1924,(R (R Z7488 u64 64) u80 80),Z1924,Z1924⟩,(R u40 (R u24 Z2856 24) 40),Z4894⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5196 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1215 24),(R Z6566 u64 64),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2239,Z7835,Z2239,Z2239⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z343,Z5526,Z343,Z343⟩,⟨Z1412,Z6843,Z1412,Z1412⟩,(R (R Z2486 u80 80) u104 104),Z3614⟩,⟨⟨Z538,Z6080,Z538,Z538⟩,⟨Z1645,Z7221,Z1645,Z1645⟩,(R u113 Z2726 113),Z3884⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z6334 u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1976 u104 104),Z7537,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2934 113),(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5264,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1309,Z6632,Z1309,Z1309⟩,(R u76 Z2281 76),Z3331⟩,⟨⟨(R u40 Z362 40),Z5739,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u93 Z1486 93),Z6994,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2527 49),Z3672⟩,⟨⟨(R u76 Z594 76),Z6132,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1754 100),Z7390,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2775,Z4769⟩,⟨⟨(R u29 Z1044 29),Z6394,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z7618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2995 u124 124),(R (R Z5097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5129 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),Z6494,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2180,Z7723,Z2180,Z2180⟩,(R u60 Z3055 60)⟩,⟨⟨Z247,(R (R Z5352 u20 20) u84 84),Z247,Z247⟩,⟨Z1356,Z6676,Z1356,Z1356⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨(R u1 Z420 1),Z6004,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1509 29),Z7089,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2578 49),Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6196,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7468 u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R (R Z2837 u103 103) u127 127),Z4817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5172 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z6542,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2212 u47 47),Z7784,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z300,(R (R Z5404 u20 20) u84 84),Z300,Z300⟩,⟨Z1390,(R Z6716 u80 80),Z1390,Z1390⟩,(R u109 Z2412 109),Z3546⟩,⟨⟨(R u76 Z500 76),(R Z6042 u80 80),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7156,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨Z787,Z6272,Z787,Z787⟩,⟨(R u40 Z1937 40),Z7496,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2871,(R (R Z5059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5206 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z6580,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2243,Z7844,Z2243,Z2243⟩,Z3305⟩,⟨⟨(R Z350 u103 103),Z5573,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u60 Z1420 60),Z6879,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R u76 Z543 76),Z6088,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7278,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2748,(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z936,(R Z6342 u80 80),Z936,Z936⟩,⟨(R u40 (R u39 Z1987 39) 40),Z7549,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u60 Z2958 60),(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5301,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1330,Z6640,Z1330,Z1330⟩,(R u45 Z2299 45),Z3351⟩,⟨⟨(R u24 Z367 24),Z5848,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u93 Z1490 93),Z7019,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2531 49),Z3691⟩,⟨⟨(R u76 Z601 76),Z6144,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u39 Z1783 39),(R Z7409 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2780,Z4779⟩,⟨⟨(R u93 Z1082 93),Z6412,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z7690,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999,(R (R Z5103 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26050 ok26050)
