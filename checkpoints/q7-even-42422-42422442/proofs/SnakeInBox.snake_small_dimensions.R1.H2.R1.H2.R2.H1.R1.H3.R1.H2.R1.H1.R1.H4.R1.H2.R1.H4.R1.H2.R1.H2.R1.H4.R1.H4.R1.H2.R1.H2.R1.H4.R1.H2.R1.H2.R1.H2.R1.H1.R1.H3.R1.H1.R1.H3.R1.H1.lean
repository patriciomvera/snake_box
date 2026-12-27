import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 7084324422609508073488) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528713) (lf 9150666023434607001652) (lf 4899528713) (lf 4899528713)) (node (lf 132507057823917) (lf 8560226073697495678984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13356032135) (lf 756694357259911184) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 7822194193255813709854) (lf 15772000427) (lf 15772000427)) (node (lf 5704933397) (lf 85221278416904) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 108861583835156) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 1008898686447255592) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 8855247895680004816936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810645) (lf 1130537657895387172) (lf 1810645) (lf 1810645)) (node (lf 25636552798) (lf 1153051257985663012) (lf 25636552798) (lf 25636552798))) (node (node (lf 14429708439) (lf 105557948653632) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 936856480001851448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 810727102596153360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611409) (lf 8855401025763917086774) (lf 15906611409) (lf 15906611409)) (node (lf 132507192058031) (lf 1153011673955860492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11342520453) (lf 954870333050617872) (lf 11342520453) (lf 11342520453)) (node (lf 130304812884133) (lf 7822230222052832739358) (lf 130304812884133) (lf 130304812884133)) (node (lf 7986667603) (lf 85221546852364) (lf 7986667603) (lf 7986667603)) (node (lf 7986896983) (lf 91269531746326) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956873) (lf 963864884028997667) (lf 9731956873) (lf 9731956873)) (node (lf 9002857884217955877012) (lf 1116985074618269736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321425) (lf 1130537658029604902) (lf 15101321425) (lf 15101321425)) (node (lf 3227907) (lf 1153029267886997542) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 117660831105096) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1130538760359821392) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 7674737355146901635140) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 8265006115321614434320) (lf 31338833174565) (lf 31338833174565)) (node (lf 14966907023) (lf 9150548936441364922432) (lf 14966907023) (lf 14966907023)) (node (lf 132507192074449) (lf 9002749776382260445198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3020038157) (lf 810737553727979550) (lf 3020038157) (lf 3020038157)) (node (lf 1360147563759845390) (lf 963857187447832606) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1108003719927611542) (lf 137998641856532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 91270471270436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 7895990184446622285868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876131) (lf 16846258284) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 2097208) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1008923970718318627) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 108807751488355205353373736) (lf 1152999579059339272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 1153055658985029712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 9150593946049359642640) (lf 128104447385737) (lf 128104447385737)) (node (lf 1974481) (lf 9150548947436481200212) (lf 1974481) (lf 1974481)) (node (lf 16443662547) (lf 135249460641806) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 1116979577060089886) (lf 25840603766799) (lf 25840603766799)) (node (lf 7717969971) (lf 774711499716657192) (lf 7717969971) (lf 7717969971)) (node (lf 1549304248285167688) (lf 891797948437413910) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 141303956283625) (lf 17181212708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9150404810258172526636) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 138004547862584) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 135253889826896) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 7084261372214724771856) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 8264916043329066860560) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1153055654153191432) (lf 1957999) (lf 1957999))) (node (node (lf 40133315338247) (lf 810727101253836816) (lf 40133315338247) (lf 40133315338247)) (node (lf 8633859947400709554314) (lf 9150359766565317345310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 936833943771676680) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 140747420925972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6420178585566483398790) (lf 783720904101576748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716797751741530148) (lf 8855256902879259574312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510338079) (lf 11141341222) (lf 6510338079) (lf 6510338079)) (node (lf 141303956250817) (lf 11140530214) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 100615985488019) (lf 954870336271843392) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 9150593961442522431532) (lf 1466539) (lf 1466539)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535)) (node (lf 3408169) (lf 1098987168514752568) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 8855247882485865283600) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 9150666024534118629430) (lf 14832672909) (lf 14832672909)) (node (lf 1080995317913796782) (lf 17181016076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1006739467) (lf 1008885487810928656) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7084369466302363254814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426781003799) (lf 16845488142) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 114359276273686) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 1008900880973979692) (lf 14026940553) (lf 14026940553)) (node (lf 31339772796951) (lf 9150539916047970631720) (lf 31339772796951) (lf 31339772796951)) (node (lf 17248821457) (lf 140754334040102) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 9076843010646034153510) (lf 3318163) (lf 3318163))) (node (node (lf 19059081228) (lf 136350381572168) (lf 19059081228) (lf 19059081228)) (node (lf 12819226783) (lf 9150404811357684154414) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 1130537662458789992) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 1153035866970128452) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 963849490866438160) (lf 57728185999399) (lf 57728185999399)) (node (lf 122059750949006) (lf 963886874261880904) (lf 122059750949006) (lf 122059750949006)) (node (lf 141303419347153) (lf 747675607227482126) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731940491) (lf 89620801454110) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 7896161313535881281566) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167561) (lf 1130533258775068692) (lf 5839167561) (lf 5839167561)) (node (lf 8121147509) (lf 8560036937906308562980) (lf 8121147509) (lf 8121147509))) (node (node (lf 3556941829) (lf 1116988376039227438) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 7084360466799689891884) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892515) (lf 16846323828) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 134153572876356) (lf 3375377) (lf 3375377))) (node (node (lf 1581215) (lf 1080981571400237142) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 90169080578056) (lf 136905372803301) (lf 136905372803301)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 6715371534432717832222) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 8855446079352376918102) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 1153049057485979662) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961376916589078724614) (lf 810740302842593320) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 9150359772062875484200) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 1062939679261130788) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 47830836371463) (lf 100066497462326) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524816023593) (lf 8265006130714777223212) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 17181925432) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 8264852992934283558928) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 963869282075738164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1126030764565946538) (lf 17180983304) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 7084333429808762830864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1008906378532159542) (lf 7047094345) (lf 7047094345)) (node (lf 62129856897071) (lf 6051207673089068548108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 79791760605864921497911300) (lf 864780748316999696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 783713201413275678) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498612) (lf 90170020102166) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 44531361898505) (lf 864785690750451747) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 7896071247040891846696) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431)) (node (lf 141303889002688) (lf 127554489745446) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 118209782210711) (lf 1008911876090257472) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 810743595270570030) (lf 2056363) (lf 2056363)) (node (lf 7986798663) (lf 1130538759688732742) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 140751447654456) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7822239221555506102288) (lf 127005875364007) (lf 127005875364007)) (node (lf 129756332327052) (lf 1080969471201968192) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856913489) (lf 6051207674188580175886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722763) (lf 1080943082922598416) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8264961087021922041886) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 140754333843470) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440087) (lf 17181098006) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3422740499) (lf 810743601377476654) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 8855446054063609479208) (lf 65424767508503) (lf 65424767508503)) (node (lf 827427) (lf 16845930564) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 13153894456) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1008922871206674467) (lf 1302559) (lf 1302559)) (node (lf 21475369016) (lf 8265006131814288850990) (lf 21475369016) (lf 21475369016)) (node (lf 66528037642281) (lf 1130537662861443182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 8560226107782356140102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 7896161305839299887120) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1008923970718318664) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 8707610878401625505806) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11611021453) (lf 954870333990141982) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260750) (lf 8265105202209998159902) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120885321) (lf 747682760361295894) (lf 8120885321) (lf 8120885321)) (node (lf 8121147449) (lf 107763145932836) (lf 8121147449) (lf 8121147449))) (node (node (lf 12147925139) (lf 98966985834548) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161174) (lf 8264952087519248678956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990851) (lf 2097403) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 130855172161606) (lf 3195157) (lf 3195157))) (node (node (lf 1843393) (lf 1117015860944044067) (lf 1843393) (lf 1843393)) (node (lf 11953868501719538221060) (lf 9150593962542034059310) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117024664621465828) (lf 91268592222216) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 7895963155152276619294) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 90169885884436) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7822203205952626606120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827027) (lf 140747891458070) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 7305793448880598712356) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044238822162438) (lf 1008906383028650038) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308769138242388008) (lf 963864884029227052) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15638241445) (lf 1130517868833275972) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 135255768875116) (lf 3440927) (lf 3440927))) (node (node (lf 29140078338053) (lf 6715371526736136437776) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503777927) (lf 7896161325630509187124) (lf 15503777927) (lf 15503777927)) (node (lf 7584194661) (lf 140746615619592) (lf 7584194661) (lf 7584194661)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8264925050528321617936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156182241290) (lf 8265096208204882935862) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13503521126143666995246) (lf 738667308461096972) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731907719) (lf 79169669586960) (lf 9731907719) (lf 9731907719)) (node (lf 1351139264859242508) (lf 8855220868584682405918) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1098999269653364884) (lf 140747891343368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 8560027923010472411158) (lf 2023543) (lf 2023543))) (node (node (lf 1225023080250851336) (lf 107213927022636) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 846776247694688404) (lf 954855485617012776) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826975) (lf 936839992360697894) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 936839987327336486) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 116559171977288) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 8855247898978539700270) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 1130531063778312272) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 140753326932024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 9150404794865009737744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730823) (lf 8855392024062220468288) (lf 16040730823) (lf 16040730823)) (node (lf 1657386792527921232) (lf 738668407972724750) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1155085) (lf 878294296917508126) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 8265006123018195828766) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 9076734915458884042774) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161191059) (lf 95668450951214) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 6715398563727063498796) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 15838576696) (lf 3211529) (lf 3211529))) (node (node (lf 157236471259158) (lf 1080980466318344227) (lf 157236471259158) (lf 157236471259158)) (node (lf 17248559295) (lf 963865983540854830) (lf 17248559295) (lf 17248559295)) (node (lf 108807751488355205487820840) (lf 140754334695542) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277113) (lf 9076897071433748742214) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 8265105194513416765456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192721) (lf 1117015860944044104) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 107761669537806) (lf 7986913395) (lf 7986913395))) (node (node (lf 17043571204107) (lf 1008913529518686238) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691421747) (lf 9150593953745941037086) (lf 3691421747) (lf 3691421747)) (node (lf 8120967241) (lf 85222217941014) (lf 8120967241) (lf 8120967241)) (node (lf 8121032761) (lf 129753378816036) (lf 8121032761) (lf 8121032761))) (node (node (lf 14295408773) (lf 963869287243235380) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 819749695013699628) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 138001997414456) (lf 7315726437) (lf 7315726437)) (node (lf 3162391) (lf 127557308317776) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 6346391609265000529936) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 8855256909476329340980) (lf 15369674949) (lf 15369674949)) (node (lf 1117024664621465768) (lf 9127264264) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 94568939282476) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 6420241643651337650206) (lf 7181033515) (lf 7181033515)) (node (lf 14430134419) (lf 747682759421771784) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 91269397528596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745239183) (lf 954855490918711336) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 7084360464600666636328) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728667) (lf 16845668388) (lf 1728667) (lf 1728667)) (node (lf 3113068) (lf 8707755005684329529380) (lf 3113068) (lf 3113068))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 7896161321232462676012) (lf 1548467) (lf 1548467)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 17181818990) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 8855193839290336739344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 8855401024664405458996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 1153029265873731592) (lf 16175177963) (lf 16175177963)) (lf 3178841))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 774698305577123856) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 864791188845625398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 1153035862943596552) (lf 16175177901) (lf 16175177901))) (node (node (lf 7305658333200028598407) (lf 878294295977984016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 7895981169550786134046) (lf 11745452171) (lf 11745452171)) (node (lf 7852433477) (lf 137997836550152) (lf 7852433477) (lf 7852433477)) (node (lf 136905641320629) (lf 114359142055956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671480967) (lf 1080956280485314600) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 9150395800859894513704) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 1130538757407031332) (lf 1826911) (lf 1826911)) (node (lf 25636487262) (lf 1153052357497307172) (lf 25636487262) (lf 25636487262))) (node (node (lf 12282159239) (lf 107215269199936) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 8855401020266358947884) (lf 1564843) (lf 1564843)) (node (lf 7449944167) (lf 936857584546742342) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 1044942872669356088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 7822230214356251344912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771213) (lf 9150548930943806783542) (lf 14832771213) (lf 14832771213)) (node (lf 16175194287) (lf 91268860657676) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342585993) (lf 963849490866135056) (lf 11342585993) (lf 11342585993)) (node (lf 130303739076749) (lf 7896017198347805163550) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667591) (lf 747682759824424974) (lf 7986667591) (lf 7986667591)) (node (lf 7986896951) (lf 7305658333195195957270) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059465) (lf 963864889196724268) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319459988) (lf 7896161319033439420456) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248821471) (lf 1107976778201088038) (lf 17248821471) (lf 17248821471)) (node (lf 3260675) (lf 1153030367398641702) (lf 3260675) (lf 3260675))) (node (node (lf 1269907) (lf 123151745351715) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 140751448268880) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 8560181070686570725444) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8855301925681393827856) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040648847) (lf 8855446067257749012544) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363537) (lf 9076536752677232869390) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3020005381) (lf 819744752982736926) (lf 3020005381) (lf 3020005381)) (node (lf 96218744414351) (lf 1008893184392626206) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 1130511268542185492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028512710705334) (lf 747687701855387684) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 1008901980485607470) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8264925065921484406828) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 15973179502) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383))) (node (node (lf 12819095695) (lf 1008923970718318659) (lf 12819095695) (lf 12819095695)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 6124994647185017716744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 9076897090125446414440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 92919873962120) (lf 9150666003643397701648) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712273) (lf 8855446078252865290324) (lf 1712273) (lf 1712273)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 25840603750411) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 7822194198753371848744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248956272712) (lf 1130512368188047382) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1153058410315284712) (lf 882795691481956388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30238650327059) (lf 1080962877555081268) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 864785691287486508) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693605) (lf 138005084799032) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 17181573200) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 711647910793822224) (lf 1400995) (lf 1400995)) (node (lf 12027736550504451858498) (lf 8855301945472603127860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 130851011411976) (lf 16040960235) (lf 16040960235)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 9150359758868735950864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047028805) (lf 8855301946572114755638) (lf 7047028805) (lf 7047028805)) (node (lf 7584211051) (lf 6051171644292049518604) (lf 7584211051) (lf 7584211051))) (node (node (lf 40134926016521) (lf 810737552788455440) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 6641611579735509680158) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 1130517864806744072) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 9076734914359372414996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 878297596391964716) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 9150404808059149271080) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778327) (lf 16845684774) (lf 778327) (lf 778327)) (node (lf 141303956119745) (lf 107763280150566) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 118208171532435) (lf 963875879145463872) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 9150666019036560490540) (lf 1466523) (lf 1466523)) (node (lf 7986864231) (lf 1130533262130511942) (lf 7986864231) (lf 7986864231)) (node (lf 3457321) (lf 140750776483896) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 9150395787665754980368) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 954868679756546112) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 140746884055052) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 1008895936393117712) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 819741998432305182) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65427317907479) (lf 85221681070094) (lf 65427317907479) (lf 65427317907479)) (node (lf 113038991888536552793096246) (lf 127553416003606) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 936828446616682632) (lf 1008913530458210348) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508531) (lf 8265105207707556298792) (lf 65424767508531) (lf 65424767508531)) (node (lf 1153045214564942032) (lf 1269816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 1153049059096592422) (lf 3326211) (lf 3326211))) (node (node (lf 2326548) (lf 963886874261880867) (lf 2326548) (lf 2326548)) (node (lf 864796144030826654) (lf 864786790799114286) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 140754334580840) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 1153049061109858372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1008885487811231760) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855843971214) (lf 1008922871206674504) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419314385) (lf 7231871352502177021966) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11610988683) (lf 86866250981406) (lf 11610988683) (lf 11610988683)) (node (lf 855780147877691534) (lf 8265096195010743402526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885333) (lf 1130537656821645332) (lf 8120885333) (lf 8120885333)) (node (lf 66528440393785) (lf 9076545771971115532324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5704425477) (lf 819754099167117364) (lf 5704425477) (lf 5704425477)) (node (lf 135801968320663) (lf 810742495758942252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 17181474884) (lf 3408145) (lf 3408145))) (node (node (lf 1843359) (lf 1117010363385823267) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 7231862342004387381256) (lf 132506789388457) (lf 132506789388457)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 127554691580040) (lf 7084306415907579953182) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948497) (lf 9150593984532266614870) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 1153055654555844622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448974183116652550) (lf 810740296400142376) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 6641611585233067819048) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 1130537656955863062) (lf 1810643) (lf 1810643)) (node (lf 140754200477928) (lf 1098968476816965668) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 47832447049751) (lf 107214598111286) (lf 47832447049751) (lf 47832447049751)) (node (lf 94300641436780481776877608) (lf 8855301941074556616748) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15906709733) (lf 891820488761327684) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 135255500439656) (lf 3522845) (lf 3522845))) (node (node (lf 24741763391493) (lf 8855148803294062952464) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736550504384708614) (lf 1008905279020531764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 882780298319167496) (lf 1941613) (lf 1941613)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 783705504831881232) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 1080963973643829302) (lf 5436416009) (lf 5436416009)) (node (lf 7584210991) (lf 82472767504396) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205152082650513412) (lf 864770297789153296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1351104630041640972) (lf 7822203200455068467230) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 134704470204565) (lf 1130534357481406472) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004367540) (lf 738672806019235862) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44531361882121) (lf 864785697394393132) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 8265006128515753967656) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 141303352131776) (lf 134151559610406) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145159) (lf 1008913531800387648) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056347) (lf 7822230230848925761582) (lf 2056347) (lf 2056347)) (node (lf 7986798631) (lf 140750777180230) (lf 7986798631) (lf 7986798631)) (node (lf 3326251) (lf 1099005860212703288) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 7896026197850478526480) (lf 127005338427527) (lf 127005338427527)) (node (lf 129757137731724) (lf 1116998268757803072) (lf 129757137731724) (lf 129757137731724)) (node (lf 62129722695761) (lf 82472901722126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 1080953530431176720) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 864777994706092062) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 1130485979774369812) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440055) (lf 140747555143702) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5570224147) (lf 819750800632234030) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 9150593959243499175976) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 13288824902) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 13288128568) (lf 3547567) (lf 3547567))) (node (node (lf 52228882882575) (lf 1008922875703066708) (lf 52228882882575) (lf 52228882882575)) (node (lf 21475369016) (lf 8855301942174068244526) (lf 21475369016) (lf 21475369016)) (node (lf 62129453998121) (lf 140754334629998) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 1153035867104346182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 8265096187314162008080) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 1080981565829988424) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837136) (lf 8781397854696597929998) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11610988677) (lf 1008893184392323102) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664227982) (lf 8855401012569777553438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256201) (lf 1130494776001740822) (lf 6510256201) (lf 6510256201)) (node (lf 8121131113) (lf 108862657576996) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295408787) (lf 954862082686615587) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 8855247897879028072492) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990819) (lf 107762541953080) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 134153707094086) (lf 3227925) (lf 3227925))) (node (node (lf 123158188507280) (lf 1117015863829921888) (lf 123158188507280) (lf 123158188507280)) (node (lf 11953940559313576148996) (lf 819754093060210740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579048063144) (lf 7305658325498614562824) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 3020251147) (lf 8264898036627138740254) (lf 3020251147) (lf 3020251147)) (node (lf 16309199059) (lf 1130484879457419272) (lf 16309199059) (lf 16309199059)) (node (lf 8121131109) (lf 738671706507608084) (lf 8121131109) (lf 8121131109))) (node (node (lf 96216999387271) (lf 864783491928686632) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 140754333909014) (lf 2056415) (lf 2056415)) (node (lf 25502318700) (lf 8560172045895129923620) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256777044239291965446) (lf 1008906378532118582) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417835) (lf 1008900880974020652) (lf 417835) (lf 417835)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 17181802604) (lf 3473695) (lf 3473695))) (node (node (lf 55528894341157) (lf 756683907067609104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 8265096207105371308084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194605) (lf 7305793433487435923464) (lf 7584194605) (lf 7584194605)) (lf 3342667)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 8855220860888101011472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832771269) (lf 8855392018564662329398) (lf 14832771269) (lf 14832771269)) (node (lf 16175194347) (lf 7231862344203410636812) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342520455) (lf 107212047974416) (lf 11342520455) (lf 11342520455)) (node (lf 95119232770189) (lf 9150368773764572102686) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 140754333794312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147479) (lf 8707601875600417259542) (lf 8121147479) (lf 8121147479))) (node (node (lf 1225023080250834952) (lf 954857684640038947) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098981675319574692) (lf 963862685005971496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1098969576328593446) (lf 3187075) (lf 3187075))) (node (node (lf 1237129) (lf 116553870278723) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 9150395804158429397038) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 1098992668690514000) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 140753461166136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 864770298124697616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382927) (lf 9150539929242110165056) (lf 14027382927) (lf 14027382927)) (node (lf 132507192107241) (lf 7231862345302922264590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957195) (lf 774708756708950046) (lf 1140957195) (lf 1140957195)) (node (lf 1360112928808026126) (lf 8855301933377975222302) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1108007568553951430) (lf 10403086356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028513516142806) (lf 1153035863883120662) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12013723795) (lf 954858784151683107) (lf 12013723795) (lf 12013723795)) (node (lf 11437233557518980268054) (lf 7084333445201925619756) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1925349) (lf 15570526312) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 15972810808) (lf 3293449) (lf 3293449))) (node (node (lf 157236471259150) (lf 1080980466318344259) (lf 157236471259150) (lf 157236471259150)) (node (lf 17248559293) (lf 1008901980485648430) (lf 17248559293) (lf 17248559293)) (node (lf 108807456308923179341512744) (lf 76974940848136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309881) (lf 1153055658313941062) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 8855401004873196158992) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271052884049936) (lf 1117024657037197384) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7852679219) (lf 108861181181966) (lf 7852679219) (lf 7852679219))) (node (node (lf 25839664226315) (lf 1080953531370700830) (lf 25839664226315) (lf 25839664226315)) (node (lf 3557187603) (lf 9150666011339979096094) (lf 3557187603) (lf 3557187603)) (node (lf 12691900407449786155080) (lf 137998776074262) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141303956300021) (lf 130852890460196) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295670933) (lf 1008905279020367907) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136309) (lf 7822239236948668891180) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 114359611818040) (lf 7852597349) (lf 7852597349)) (node (lf 3211543) (lf 129756331606096) (lf 3211543) (lf 3211543))) (node (node (lf 352291) (lf 6420178585559972954128) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 864790089333997620) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621449384) (lf 107761266884616) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 116559171977283) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 6641602572536254922782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309182611) (lf 1130494775062216712) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 747678905762365460) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938911371) (lf 954870334661230632) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 810740296735686696) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967398977690) (lf 137999715598372) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 25502318700) (lf 1153030367264423972) (lf 25502318700) (lf 25502318700))) (node (node (lf 14429642899) (lf 1116992771199516707) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 8265096202707324796972) (lf 1548459) (lf 1548459)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 135256305746036) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 6420241635954756255760) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 9150548929844295155764) (lf 5436416071) (lf 5436416071)) (node (lf 132507057873069) (lf 7674737322161552801800) (lf 132507057873069) (lf 132507057873069)) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 7822194185559232315408) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416069) (lf 7822284278442500816950) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 1153049057083326472) (lf 15906676909) (lf 15906676909))) (node (node (lf 1122313) (lf 774708755769425936) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 8264916051025648255006) (lf 15772016811) (lf 15772016811)) (node (lf 5704818709) (lf 1130511267736879112) (lf 5704818709) (lf 5704818709)) (node (lf 134706483601589) (lf 134150351650836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222791) (lf 1116985077504344104) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 819747495990444072) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510338135) (lf 140748495478820) (lf 6510338135) (lf 6510338135)) (node (lf 210014640652382) (lf 9076897052742051069988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14429642887) (lf 954868679756480547) (lf 14429642887) (lf 14429642887)) (node (lf 1564827) (lf 9150548925446248644652) (lf 1564827) (lf 1564827)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 1098986069003108408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 7896017190651223769104) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513037) (lf 8855446061760190873654) (lf 15906513037) (lf 15906513037)) (node (lf 16040943791) (lf 9395699724) (lf 16040943791) (lf 16040943791))) (node (node (lf 756683911430455428) (lf 963859940119330832) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 846771849111306380) (lf 8264952079822667284510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839052823) (lf 1130494775464869902) (lf 5839052823) (lf 5839052823)) (node (lf 7986798679) (lf 10066788374) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 1008900880973791267) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8265096200508301541416) (lf 1499191) (lf 1499191)) (node (lf 15101305041) (lf 1130538757541249062) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 9002947947960004640806) (lf 3285391) (lf 3285391))) (node (node (lf 1269899) (lf 123158389325896) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 140754334384208) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 1153030369411907652) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9150449830861283524624) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845455) (lf 9150593972437638709312) (lf 16040845455) (lf 16040845455)) (node (lf 141303419347177) (lf 1153011674090078222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652990688889487364) (lf 864780749256523806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 1080950779504295966) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 7231871364596804927524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3556941843) (lf 1008913530592428078) (lf 3556941843) (lf 3556941843)) (node (lf 135801968418983) (lf 8855220876281263800364) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 16846274670) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 114362363281476) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140077751713934) (lf 1080981565829988387) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 8855392014166615818286) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 7305586267904576503816) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 1153055660864077932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 127554691580068) (lf 6420223629252828135454) (lf 127554691580068) (lf 127554691580068)) (node (lf 16175079633) (lf 9150593983432754987092) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 140747018272782) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750407) (lf 783718705078321192) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282405043) (lf 7895981175048344272936) (lf 12282405043) (lf 12282405043)) (node (lf 1549304248956256328) (lf 936833944711200790) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1153058410315284712) (lf 891802890870915108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 47830836371475) (lf 1116991674574110772) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023605) (lf 7822284272944942678060) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 135250333057080) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 129757942218856) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 12027664485213765386246) (lf 9150449850652492824628) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 134149546344456) (lf 15906726059) (lf 15906726059)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 6641611572038928285712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899512329) (lf 9150449851752004452406) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929839) (lf 78074720927756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9740061023700435124228) (lf 819744752043212816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 6715398556030482104350) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 1044920334828765192) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 1153055654958497812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716796102272647188) (lf 864783492264230952) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376054815) (lf 91269867438118) (lf 6376054815) (lf 6376054815)) (node (lf 141303889133792) (lf 108862791794726) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 118209782145171) (lf 1008911876090232867) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 6715425586424339398702) (lf 2056371) (lf 2056371)) (node (lf 7449927751) (lf 1130534361642156102) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 1044949469739221048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 7084369458605781860368) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137731780) (lf 963875879145504832) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129856946281) (lf 6051198666989325418510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 1008885487811190800) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 7822239229252087496734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 137998239203342) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 130851950936086) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8855401018067335692328) (lf 31339772698647) (lf 31339772698647)) (node (lf 843877) (lf 2056248) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1153051258119880742) (lf 3350935) (lf 3350935))) (node (node (lf 2326540) (lf 963886879429279828) (lf 2326540) (lf 2326540)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 62129454227529) (lf 1130537662727225452) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424565) (lf 1153051260133146692) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1080943082922901520) (lf 31338833158153) (lf 31338833158153)) (node (lf 130856783577230) (lf 1080980466318344264) (lf 130856783577230) (lf 130856783577230)) (node (lf 9445818464107210014928) (lf 7674593210272011567118) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 95117487743109) (lf 107212987498526) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 8855392005370522796062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510272585) (lf 1130538756333289492) (lf 6510272585) (lf 6510272585)) (node (lf 8121147497) (lf 1153012775078117412) (lf 8121147497) (lf 8121147497))) (node (node (lf 5704687637) (lf 864790095440904244) (lf 5704687637) (lf 5704687637)) (node (lf 855784546461073558) (lf 7822230229749414133804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925315) (lf 16846340214) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 114362497499206) (lf 3457297) (lf 3457297))) (node (node (lf 1581201) (lf 1117010363385823299) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 7305649318299359805448) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 127554691563656) (lf 756691603649003550) (lf 127554691563656) (lf 127554691563656)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879698046982) (lf 819747502097350696) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 6715398561528040243240) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 1107970730551590934) (lf 2056413) (lf 2056413)) (node (lf 140754200461544) (lf 1107975676205924388) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10256777031044682629126) (lf 954863187500105782) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308765289750364200) (lf 9150449846254446313516) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443580645) (lf 1130512371275055172) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 17181769832) (lf 3359007) (lf 3359007))) (node (node (lf 55528357437477) (lf 9150296708473952649232) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503909063) (lf 1080962874132201524) (lf 15503909063) (lf 15503909063)) (node (lf 7584194667) (lf 891787497708126216) (lf 7584194667) (lf 7584194667)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 7822203192758487072784) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 1116992771199664182) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 6125057699778824273932) (lf 7449960495) (lf 7449960495))) (node (node (lf 9740205152083120300038) (lf 79169669324816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351139264859291684) (lf 7895990176750040891422) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1098999269653364932) (lf 1130537656016338952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 7231862349700968775702) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1224988445433233416) (lf 94562832187427) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 8855301938875533361192) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827031) (lf 891803996086911014) (lf 1827031) (lf 1827031)) (node (lf 1157561459784024256) (lf 135251071254566) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7896026205551422750854) (lf 1116998271643877440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 7896017207143898185774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6912794663) (lf 140754334302278) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 1108013059601662008) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 8264961079325340647440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137633420) (lf 7896161332227578953792) (lf 129757137633420) (lf 129757137633420)) (node (lf 1657386792662171752) (lf 6125057700878335901710) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 1116982327450206224) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 7822284265248361283614) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804653068487) (lf 1130493676355878932) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 1153029266813255702) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 9150666016837537234984) (lf 65424633258023) (lf 65424633258023)) (node (lf 843843) (lf 16845946950) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 13959299128) (lf 3383707) (lf 3383707))) (node (node (lf 157232243326990) (lf 1008922871206674499) (lf 157232243326990) (lf 157232243326990)) (node (lf 2621505) (lf 9150449847353957941294) (lf 2621505) (lf 2621505)) (node (lf 66527500509225) (lf 140753864188020) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178809) (lf 1153049061244076102) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 8855391997673941401616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 53331750363153) (lf 1117010363385823304) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731804368) (lf 9076545759876487626766) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 774698310208405636) (lf 1008895937332641822) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 9150548917749667250206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967253) (lf 10403102742) (lf 8120967253) (lf 8120967253)) (node (lf 66528306077753) (lf 114360215797796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 9150395803058917769260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929278100447367282850) (lf 138001863180344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 135253218738246) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 1117015865977405536) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461608) (lf 7674593206973476683784) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 7181017131) (lf 8855193846986918133790) (lf 7181017131) (lf 7181017131)) (node (lf 14295916691) (lf 1130485978969063432) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 7305649324896429572116) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956871) (lf 92369916067880) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 9150368779262130241576) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971)) (node (lf 25502318700) (lf 1153029267752779812) (lf 25502318700) (lf 25502318700))) (node (node (lf 84023517546408279781031942) (lf 1008913531129298998) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21072592938) (lf 1080958476085690412) (lf 21072592938) (lf 21072592938)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 134156391448686) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 8855392017465150701620) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 7674728314962298044424) (lf 7315693613) (lf 7315693613)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 9150368766067990708240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906513093) (lf 9150539923744552026166) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090799) (lf 8560027917512914272268) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731907717) (lf 954842291477176336) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125925) (lf 7084360459103108497438) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653250196) (lf 10403020812) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147447) (lf 9076536757075279380502) (lf 8121147447) (lf 8121147447))) (node (node (lf 79724190736521) (lf 954857689941966892) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319574676) (lf 1008898681950765096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338129) (lf 1044926383417786406) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 140748628885542) (lf 3195139) (lf 3195139))) (node (node (lf 1220745) (lf 116561319460936) (lf 1220745) (lf 1220745)) (node (lf 105565801316524) (lf 7084369475098456277038) (lf 105565801316524) (lf 105565801316524)) (node (lf 15638257831) (lf 1130537660848177232) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1108019656671526968) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7822284257551779889168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966988943) (lf 8265105220901695832128) (lf 14966988943) (lf 14966988943)) (node (lf 141303419363565) (lf 7305649321597894688782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3020005387) (lf 783713199668355102) (lf 3020005387) (lf 3020005387)) (node (lf 1360147563759878182) (lf 9150449838557864919070) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 999917328870719638) (lf 16845537300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117028513516142774) (lf 9076843001849941131286) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14161207443) (lf 963865983540641827) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695334) (lf 783720897994670124) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1990885) (lf 16846225512) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 16375513144) (lf 3326217) (lf 3326217))) (node (node (lf 1288081172555022350) (lf 1117009263874179107) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 140750441922748) (lf 1080959575597318190) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751456828358694338600) (lf 78074452492296) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 1153049061915164752) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 9150548910053085855760) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271053890756624) (lf 8265105231896812109908) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986896947) (lf 114358739402766) (lf 7986896947) (lf 7986896947))) (node (node (lf 17043571204103) (lf 1080971123556745246) (lf 17043571204103) (lf 17043571204103)) (node (lf 7717953587) (lf 6641602578033813061672) (lf 7717953587) (lf 7717953587)) (node (lf 1549291054145634376) (lf 882790749182656534) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554793) (lf 134151425392676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258181) (lf 127553751547960) (lf 7047258181) (lf 7047258181)) (node (lf 3277079) (lf 130855843250256) (lf 3277079) (lf 3277079))) (node (node (lf 417827) (lf 6641539514444890226704) (lf 417827) (lf 417827)) (node (lf 15369543813) (lf 7822284277342989189172) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 734173610343907344) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 8929188018558074372242) (lf 10402988040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 7674593213570546450452) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671480971) (lf 963862690173468712) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 7896017203845363302440) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101305045) (lf 891802896575283236) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 9076843009546522525732) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546503) (lf 1116992774085738550) (lf 10671546503) (lf 10671546503)) (node (lf 1548443) (lf 8855392013067104190508) (lf 1548443) (lf 1548443)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 17181868148) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552453) (lf 6641602564839673528336) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 8855446060660679245876) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 8560181037701221892104) (lf 15906726061) (lf 15906726061)) (lf 3277145))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 7895981161854204739600) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 7896071254737473241142) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 1153051256106614792) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 22541129293831) (lf 783715955024183312) (lf 22541129293831) (lf 22541129293831)) (node (lf 15771984011) (lf 8855211861385427648542) (lf 15771984011) (lf 15771984011)) (node (lf 7852433429) (lf 1130512367248523272) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 17181081620) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745353871) (lf 783720896249823267) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 8264961092519480180776) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 140754334023716) (lf 794719) (lf 794719)) (node (lf 141303956250849) (lf 1153055656032239652) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 14429905047) (lf 954868685058244672) (lf 14429905047) (lf 14429905047)) (node (lf 2056383) (lf 8855446056262632734764) (lf 2056383) (lf 2056383)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 140750642249784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 8264952072126085890064) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 9150593966940080570422) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 963877532305375248) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 8855247890182446678046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7986667543) (lf 10403037198) (lf 7986667543) (lf 7986667543)) (node (lf 7986798647) (lf 108861718052886) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697043081) (lf 1008900885470511148) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 8855392010868080934952) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821469) (lf 140748629696550) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 9076734924254977064998) (lf 3293443) (lf 3293443))) (node (node (lf 19059081228) (lf 131948912115747) (lf 19059081228) (lf 19059081228)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 8560226106682844512324) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 954842291477479440) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783577286) (lf 9150666030031676768320) (lf 130856783577286) (lf 130856783577286)) (node (lf 132507057856721) (lf 91268994875406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743115) (lf 864777994370547742) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 1116979577060130846) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510272597) (lf 1130531059751780372) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 5704425491) (lf 1080959579020197934) (lf 5704425491) (lf 5704425491)) (node (lf 105015642742935) (lf 9150368781461153497132) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892547) (lf 16375832692) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 127556503011396) (lf 3326223) (lf 3326223))) (node (node (lf 1302673) (lf 1080981569252753494) (lf 1302673) (lf 1302673)) (node (lf 1614019) (lf 9150539919346505515054) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 1153003977105915912) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 1153056760509939822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 1044928033423917192) (lf 6641584558137745408030) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948497) (lf 9150666041026793046100) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 9003056021156922195982) (lf 16577880243) (lf 16577880243))) (node (node (lf 81604190059559036492267526) (lf 810740295393411107) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 8264916056523206393896) (lf 12148170899) (lf 12148170899)) (node (lf 190221820510282) (lf 1130531059885998102) (lf 190221820510282) (lf 190221820510282)) (node (lf 140754200477940) (lf 1044925280483213348) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 30238650327047) (lf 864791194952532022) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524279119913) (lf 7896071249239915102252) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852564517) (lf 138005219033144) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 130857453863016) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 7895918111459421437968) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 954862082686779444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 135249057988616) (lf 16040943787) (lf 16040943787)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 6715398548333900709904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 963870381587365942) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 6051198665889813790732) (lf 7584211047) (lf 7584211047))) (node (node (lf 9740205138888510980100) (lf 878301992559493136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 7084333437505344225310) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206597) (lf 1130531058946473992) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 6125057705276382412822) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 7822284270745919422504) (lf 99517816152213) (lf 99517816152213)) (node (lf 778271) (lf 137999849816102) (lf 778271) (lf 778271)) (node (lf 141303889133760) (lf 114360350015526) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 100615985488007) (lf 1008911880586788928) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 7084360467899201519662) (lf 1400987) (lf 1400987)) (node (lf 7449927719) (lf 1130537660177088582) (lf 7449927719) (lf 7449927719)) (node (lf 3244331) (lf 1107999865461932088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 819734301850910736) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960239304844) (lf 1008911876090298432) (lf 120960239304844) (lf 120960239304844)) (node (lf 62129856946257) (lf 81373390077966) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885804043) (lf 1008913528579162128) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763625100) (lf 7896026205547059920926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164807) (lf 1130512367651176462) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538359) (lf 135249997512726) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3422724115) (lf 1116987276527599660) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 9150548923247225389096) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 13154607172) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 1153055656166457382) (lf 3482023) (lf 3482023))) (node (node (lf 19059081228) (lf 963886881576763476) (lf 19059081228) (lf 19059081228)) (node (lf 21475369016) (lf 7896071250339426730030) (lf 21475369016) (lf 21475369016)) (node (lf 66528037642313) (lf 140754334613612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506485) (lf 1153055658179723332) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 1116971880478736400) (lf 57728185999397) (lf 57728185999397)) (node (lf 130856783495310) (lf 1117009263874179144) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731837160) (lf 8560036925811680657422) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940485) (lf 954852741804097566) (lf 9731940485) (lf 9731940485)) (node (lf 1071952929991475342) (lf 9150539910550412492830) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120967255) (lf 1130493676490096662) (lf 8120967255) (lf 8120967255)) (node (lf 66528440295481) (lf 11006312484) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981059645083369476) (lf 98960878764067) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925283) (lf 2097307) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 127556637229126) (lf 3178773) (lf 3178773))) (node (node (lf 1843345) (lf 1080987063388209187) (lf 1843345) (lf 1843345)) (node (lf 11953940565910847266882) (lf 8855446057362144362542) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136905372803241) (lf 1153011673687425032) (lf 136905372803241) (lf 136905372803241)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7822176178857304195102) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 8121131123) (lf 6125057704176870785044) (lf 8121131123) (lf 8121131123))) (node (node (lf 96216999387275) (lf 864783491727163427) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 783718698971414568) (lf 16308920467) (lf 16308920467)) (node (lf 1810587) (lf 1130538756467507222) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 140748494667812) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044239291965458) (lf 1008906378532012067) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11511308769138242404392) (lf 954857684640268332) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15638241477) (lf 936856485035114564) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 130857722298476) (lf 3408159) (lf 3408159))) (node (node (lf 29139809902597) (lf 6420223621556246741008) (lf 29139809902597) (lf 29139809902597)) (node (lf 14430036103) (lf 1116991671688036404) (lf 14430036103) (lf 14430036103)) (node (lf 7315742765) (lf 1098953083654176776) (lf 7315742765) (lf 7315742765)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 7895990169053459496976) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028745) (lf 7896161326730020814902) (lf 7047028745) (lf 7047028745)) (node (lf 7449927727) (lf 90169349013516) (lf 7449927727) (lf 7449927727))) (node (node (lf 9740205152083120300036) (lf 89619861930000) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1351139264859291660) (lf 8264925058224903012382) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 990909030104334484) (lf 1130538755527983112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117027413064843444) (lf 7305649325995941199894) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1225023080250851340) (lf 94568939323436) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322458773) (lf 9150449844055423057960) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038111) (lf 1130512369261789222) (lf 14967038111) (lf 14967038111)) (node (lf 1157561459784024256) (lf 17181229094) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1237141) (lf 116553870278691) (lf 1237141) (lf 1237141)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 1044949473161969744) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 140753058463800) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 8855256889685120040976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14966988999) (lf 8265096213702441074752) (lf 14966988999) (lf 14966988999)) (node (lf 1657386792662171728) (lf 90169483231246) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 765696608578928779) (lf 756694358199435294) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 61026049810447) (lf 7896071241543333707806) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 747682760227078164) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 9002902903167637831702) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013707411) (lf 95662343831587) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 6641611587432091074604) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 13959913552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 15570108472) (lf 3178761) (lf 3178761))) (node (node (lf 1288081172555022350) (lf 1008922877850550356) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 21475369016) (lf 954858784151896110) (lf 21475369016) (lf 21475369016)) (node (lf 108807751488355205487820872) (lf 140754334679156) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211577) (lf 1153051260267364422) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940888539839889416) (lf 9150539902853831098384) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62127843385361) (lf 1080987063388209224) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011597586640) (lf 9529917454) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1171471) (lf 1008893184392585246) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8855446048566051340318) (lf 1466419) (lf 1466419)) (node (lf 8120868937) (lf 16845553686) (lf 8120868937) (lf 8120868937)) (node (lf 8121131065) (lf 127554355527716) (lf 8121131065) (lf 8121131065))) (node (node (lf 12147925125) (lf 954870335466537012) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 108862053597240) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 17181491270) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 6198817656675055681552) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 8264961099116549947444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 1153012773199069192) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 3154468875) (lf 9150341752166807830558) (lf 3154468875) (lf 3154468875)) (node (lf 16309215443) (lf 1130493675550572552) (lf 16309215443) (lf 16309215443)) (node (lf 8121131061) (lf 8560027921910960783380) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671497359) (lf 107213658587176) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 6715425583125804515368) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056403) (lf 11007123492) (lf 2056403) (lf 2056403)) (node (lf 3113076) (lf 8560181053094384680996) (lf 3113076) (lf 3113076))) (node (node (lf 10671546515) (lf 1080963977066709046) (lf 10671546515) (lf 10671546515)) (node (lf 1564861) (lf 1116987273641525292) (lf 1564861) (lf 1564861)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 135255903092846) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 8264898028930557345808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 8560172030501967134728) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 7084360451406527102992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366541) (lf 8265105215404137693238) (lf 14027366541) (lf 14027366541)) (node (lf 16175194343) (lf 9076536751577721241612) (lf 16175194343) (lf 16175194343))) (node (node (lf 92918464454789) (lf 954852740864573456) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 810734799177547806) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 16845471756) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1153011674626949142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9731956877) (lf 954870334929666092) (lf 9731956877) (lf 9731956877)) (node (lf 1098977826827436180) (lf 1080956277062434856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 193520556818512) (lf 1130534359494672422) (lf 193520556818512) (lf 193520556818512)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847))) (node (node (lf 10067542152) (lf 117653516124195) (lf 10067542152) (lf 10067542152)) (node (lf 12953575607) (lf 819750794525327406) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 1107999867945271376) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 140753863868472) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 7896071233846752313360) (lf 1384489) (lf 1384489)) (node (lf 16040730767) (lf 8855401031261475225664) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957189) (lf 783715955963707422) (lf 1140957189) (lf 1140957189)) (node (lf 1360147563759878158) (lf 954849988058873886) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1108007568553951382) (lf 85222083723284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516011702) (lf 9076897045045469675542) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14161436819) (lf 1008901980485435427) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968695318) (lf 7822203208151649861676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1876163) (lf 15838961772) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 16509747256) (lf 3178765) (lf 3178765))) (node (node (lf 10671546511) (lf 1117009266760155220) (lf 10671546511) (lf 10671546511)) (node (lf 565315) (lf 1116988373153153070) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 8559928836122088685576) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 9076897076931306881104) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 8855446040869469945872) (lf 128104447402121) (lf 128104447402121)) (node (lf 1843409) (lf 8855401042256591503444) (lf 1843409) (lf 1843409)) (node (lf 16577896691) (lf 127552879132686) (lf 16577896691) (lf 16577896691))) (node (node (lf 25839664226311) (lf 1116982328389730334) (lf 25839664226311) (lf 25839664226311)) (node (lf 3691405331) (lf 6715389554328785485864) (lf 3691405331) (lf 3691405331)) (node (lf 1549304248956272724) (lf 1130511268676403222) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956300009) (lf 135250937036836) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087049461892) (lf 1008905279020490804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 8855256905078282829868) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 138004279394360) (lf 7047258149) (lf 7047258149)) (node (lf 3326231) (lf 134154378182736) (lf 3326231) (lf 3326231))) (node (node (lf 1351843) (lf 6715326490739862650896) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 7896071253637961613364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 114358336749576) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 878288798419763216) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 774706002158518302) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 16845438984) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 9932570644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 963877533915988008) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 8264952085320225423400) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843421) (lf 1130512369127571492) (lf 1843421) (lf 1843421)) (node (lf 25636552814) (lf 1153049058962374692) (lf 25636552814) (lf 25636552814))) (node (node (lf 12282224791) (lf 105557948629027) (lf 12282224791) (lf 12282224791)) (node (lf 2056381) (lf 9150539918246993887276) (lf 2056381) (lf 2056381)) (node (lf 9003074085041038983332) (lf 140750642962500) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 17181884534) (lf 3326245) (lf 3326245))) (node (node (lf 125905692598437) (lf 6715389541134645952528) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 9150593965840568942644) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 1153030365385375752) (lf 16175177957) (lf 16175177957)) (lf 3293529))))))
set_option maxRecDepth 524288 in
private def p40164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5209dc43d1a6a34cc02c810b037e0b0c0ca8023027604f408482c71a350226085871b0112074a003c0070d8e00240308f330db21b5c7a78f571ea61674325856d0ba10b0e05a82c3021102262948f56800f127c00480870112042c0308197030e3a0481a8f431c9a0b24161843d01fe001a741c2ed072939f628084329cab1a2c37448358792166c1f9481985ca0d3a004c0090226017c02d8e4708763c3a3fec77b0f6d00262d48e7d1032044c72a8f4500b639742d481e1079200240438089010a0164825823b0592065c7418f350ffa09741f98ed5093e12e41808f610da2305481784871ec61b847af47fd9e6a3d741588d371a720f2441a8f588e4b1c943fe84e09cab16a472a8e7d879201640c383f29cab206408980870112065c82448198b520f2402d8059087632a46538e551032396272ac19720d51ee641c87b88013044c004805d1d521dfe02e806100b6416a004c11300c200243bf8f4c9ca70f1c1ef477f80be0184004877f1e1939461e381df00aa00aa727c47109f5392e188831507291dfe004877f064a042c030805b1c96396c726c1e100b208f42d381bf021210f40098023032a12ec2388f430a8e14e41ef4e4b8012018402d8e5b00c2002469a8d330efe3d0c16482c7058606fc19280870112042c02c843d01fe001c0ca813b027a346e1ca84fb0a4a074c38dc3bb1ead001e79981971d020f1c7a88d351a66078402c817b005601547698301000e3d3c2b7859d083613ec23b8555083a17a2003c0070002160c36c855f20e900263bf83250226021c044810b00be016c042805907920024825871b1e3e34647268d1b037e042422081970026008c73e8f19032a127c25c84b11e4e13ec3688e4f07be15e42b7857d0dd209a4590471b864a412c21d8e4b194a328c21b83c91c921c6c1f985450b4a166c72a86d1083613ec09e847d09161ba43548c54801341c43bf811300be00247874e4f88fe123c81783051e4900261e480870112017c02d80590876392c7248439086e394c38d83f30b4a166c72a8e4f0da2002420e8e508e37328c652871aa0fb140427d50718efe044c043808900b602140cb90711cba0c9402c81e10b5208ec1e480b905860b247a28e831e6a34e469b907d1eb215bc12e83f31daa110424f84b909620c047b084fb0da240bc2438f5f084e3d6c2f482a9052215545bb8683169540be0028001205d1d4642d8750a0fb0b247ae8d371a723cd4192805903c216a411d82b1079216ac41ac6d90b0609b402a844101fe00ac09e84fb084e3d6c2ac862d0bba16f430c882510b220d283dc39703a541e6394884aa0ef10dc25884faa0e31dfc83850758b7a07dc839c77b104d41c602c85a90792016c21d8e591952329c40cc3f3086e1c6e258841b09f500262c58009000e15642ee85bd104a1c6c40c86a30a6d417640587dca06b121481a502f829e40bc270477b90b61dea09bc13707291dfe192905c8e5b1cb43bf506f834a02da836c10b03a54176089805d00c2016c82e8113010e02240cb906f2093017c030805b00b2002400280011cba3d347878e831e6a110c0f085a9090a3d7411d906d1eb209748248ed4a0df065c043808900be018402d805900120014000906b1cb63c347998e81087e07842428f5120da3d3c2ce823b04ba3b4c824c569060241241ea506d801200042ae85830db241b2835c08900be016c02c83c90876391c72b8e2f0b5212141f9849f097241ac730506d8b7a3f6c1ea506b8da240d281dc8390ff91db681d876ca0d313fc22f842ea0cf0c442bd86630d2941960fe802aa0b310ec82c50638c120b42830c1b50e6b1db439a905f901a147a82ecea920b73a9c21d8e32a0b310e416850578b4e08ea82ac1e10479414e13e82d0a0a3041c168504f82a60564015504d8a02125a81ed03d0a3d412e0f085a904791d064278740a093053c3ed875590721d52418c84f1061411e32f868ea08b40c426e502fa05e1d42821c85b0fb141062d4823aa07f1d8c407479790c21e5a81ec85f101d40ee436885ca0731f74405877ca06f0e6480a5035801200041e8903389c240c63ec902f90b61fea816c7ad10ae1d927edc7d910b6209a339c6730cde17dc29b8fdb105d40ae2f18606a0531eb442b8862a04f09f416650258b321742811c27d0c0a07fc15345db8a721af22ecc5d90a72176a810c73110cd407e05c85eb202940762cf86bc908305741ed849c8e5f40042f988650c6e1cbc420501b90d6217280cc85f201d405e0f181e50729405613e82aaa0271e0442c87d6a0230dec166500f8cee1bda806c7cb0ec721843b1500b9ff60ec23c6c71b0f1a09ea804c1fb07360a923d5c7cb10c21eaa803c3cb09f5226e44d889700554016069820505593fa67f48638a007050c3368498a00317cc37c4fff85ca3ff613e839b07293fee42f87ca9ff315e41ef4ff790b21e027fac8770fa70ec4399c7330fa53fce38d88190a6d3fc638188730f3f210c3cf479b90da1e6a09ac13500553fbe23884989fdb08041344feb8df23fa641f885f90c2217a7f3c3b51fcb06ec7f1c7c91fc321b43b64fdf90ea1dd640a877490d721b44354fdd87360a9a7edc85910313f661da8fd790d621b43e44fd5876a3f4e0608fd18fa23f3e0d687318e621da27e6c0c1035a045c7e5c76310c21d2a7e4c5090371) (ReplayFast.packedGroup 6 0xf241f942f183ca0bc223ec3cb08f908260ef8208838b06840e2505780fa415a25cc5a50971412e040904aa2cb3b1c77885890ea143be1c48383069d0f8e2c383c121de0f8a8b1cb2f0dd62cb43848b10a22305dc015475188164442157c751029d0aa6154837b055d45863118650a2bf43b481884e4a2b318b42db50d589ce0dd48ac88068ebb01a40ec91210eba4352873c40b21cd457628a844ca2b700fc8734fff874a3ffa3b4c76906ea456640a87c28f0f1f1c3c35129849244a28abc59f0d7545562f18446a2a7178c2aa5111807e3c947ed90e68f0309243c0475f8d5644443af509584921b3c04b90950b79415e0f0834b20ad454638e87e2a29f145425f514d8a32111a873c3bf0aba439a8a5d00d075d45262528b1aa27b0f0489e50c39ea613ec09e847c827304e427d44918922430a1eac3bf07a908860ec8220a25307642c49128a28f0c943555145821a024211ec07d03c20d2c11e51438b0e0f9a8a0c031012544fe07f802aa27b12941f4511b8b0e43c242dc4b52235110622084fa89730f2403f84b907e521562ee881b8c3214dc41b885b10351e0e03487828eff140424c400b801603aa1efc5070efd00362c5800c84770e7c1a840b7878e15bc02483df0a02078412f8239047602942ea80b710aa44f437384990c8a11d421980c9005544f637086810aaa18742fc865290ab078428086af0aaa04942fc8432909b1594244867e8e8721643a147bd90da1ef41ba400d8bba1aac426885510b61f1c40d875f0a6e00340b8513b8b9a155289cc12d2267121401f814ea263197c35d5117a262445a820c4a50782091c2ca9133065a440a297c3bf0a5d214e03485930f051fee0f090408fb3028c517449d8d6a0d4a24dc49b09d61272297c485007e13843fd87ff10b6202c3ec885307aa14bc355512580da449289bc399054944d635a84c0816f0f1c2b783df02a602da899d0f907d144c607587450fc944be2ce825f221544b601f8485025a0f540b887d70eb321643ac512b8096057a298c5310a5a44a61968220a24f0ac430c5125a1fe43e404bc1d9012d448e2ee85f6a24304b40b843d3877e0f4c39c511f8a8e152401550f9a1f21fa288ec42909f5446e25784faa233145427d51178b1a0f9a88ac85b0fb243b2889c06121fd0d261a28349072944463e38854a21f216c40d8536a0f3078411d47dda0f21f72886c59b221715bc2eb50a783b2017c04bc593214d025604a8001012d44261df803507a9441e3b1876ea12f425c3ec5105806a43b2881c1d90b2a0882880c3c103b2165411083e9064a127c36050ff8782164425183e8a1b3014c0cf482d905a1e1a3c0c32d0daa0c143c090d8a1fb162419686d921b2425487950fba0861f8a87cc80b0f091f863f087d687a7216c3ec83d2a1ef167c80e90f58a9618a2879c5590b7943be87785bca1e30f9c877d06b104943b61df856509060f52844c73d0f8e1fac1f343e587820f92261c3c92111130626084f1098543ae23884be816f03e40158283019202da874c65f0af21552873c48507a93fe61e38ff8a1cb00d404950e386724362416c7c7105a16e2870c3c107d205b486fc3230fcd437686480611056024c39dc80b0e750d562d2807507e50d4e1a9838106a93d460eb8f50a1b71a3c1748692a1b3076486a50d783b20cbc1248221212a16fa3a2c84f0e8943562c4806904411e0e0ec812d065a08840b8875d8f060c8e41c875c82bb08040ae831f86460de418f50d38a0e434638090cf9fbe06e2820c081208143360c08517097d432e2b785d08d2f077c02682088d271a5c29e86928f33210c3cc50c98b0e16f2863c271057d43162be8210a187123427d50c18162035285fc65f0d2142f632f85790d2142ee1818f1ea1730e941a650b78a7242d629d86289ccf1b6436b8e669fe33fc415f47e190b21f841f341f583ae00e414881f49ebb197c80e46c38162042235fc6bf0a8a1b0a7adcf5b1eba18b47ac508186ea420442e50b383c208f62d3823ca1630e8482947c590ee0dd43ea87c4a15f0cfc856c8710f67215c3d950ab8d7a1aec1a584bc908b11cc335472990b6211238dc71b0e5142a60f1827f0055424e0309092a14f0cbc11050a5803e1552851c59507cf0f041f34f9d8da61b647ce484990722122850c2e50729427e0f085a30aa942767fb8736a137144c224509980de3c6284bc85b0e7142567fb8824a1270f041f390918122423e3f088590e6d423613e82caa117358c1808ccaa11301241ef50878aaa1bbc33284faa10b165c2e9508386ea1f24840c86d0f7941fe0eb903903f141d61df83d2a0e30f041f1506b90b21f8282dc4ef085d41260eb81f49ea71bbc7a95035877e157420383d29ea7198427d4f518602157c01e81f69e4b157420585bc9e3f0764034832d043e1e061b6878110b21ed278cc27d016a0422740c1810a2e0712726c51f1a370ed440988150fa11c7e24381aa8e3b003c38f871c8eff147c381875790d62032394cf370da23daa38dc6d90d9a3cfa247c57104ba1752004c55f03e9001e003811300ba0024754443d8e521d5a163c351097e0b94238815e80131dfc003c11300c200247a6800900be01840038f0c8277122c24784fa8113146c0e940078012018402d8e5b00c2002469a8d33000e016408581bf058604ec1a383430112)) (q (ReplayFast.packedGroup 6 0x1cc3c38e311c7e38f42c384a500d60fa43f3906b207620943f28125014a292471c823f08b21b642df47e589c61b6471c47878eba01cc3ec84dd015a010c0cd8ed5024a029411f8ed31d22019c2528a4907ca1f9c8358ed71d9e40ec41286d90b7e1164271475d8fb21374056819b033a04943c38e311c5a38e471f8e350eba38f23c3ced508961e1c7498ee51ce63b9c76190a30b2a129409687e31492208482180e10faa2ee477186230856314c3198ee88f0f1f9403187eb1d8e3b2473784a50b0e04b436c83e514921f9c191903b2242138c192845918a6208407086230f0d1fae031832d0fd6092477b8e77214612943f3832322411fae19690d71dee39d436c880b1df245923f2ce971cda3a6474786d904921624851875120d63a54412842b21e63a6a3f0c32d21ad1f6603a8843106a02b4021812504ca02923c3cb9f02d62ee228ec63f0ba1137626e851c8e8b097c03980a48e37166436e91308a3b45a476a44dd815a04940218ed500ea20d442780a489030bac0a040e99de23b3a05bc7450e4102b6056819b1daa02dc0748e3b1c6221b471e84a5033a38b42428c4902db140421740e981d243740568857085d03a676a819b015a03a42259101016e05b4031819d1da6129452480a30132073c3c385a320f20c943f2416d9c223a6474b8e950b0e019c01d87e1206903a676a80ad016e066c03a8355108606741a9816d00c61374240810f1c36386470f80e91c29137677e8ec906721faa240c4811dc639cc7768ec3077e157419c84dc890312047628e6f1d960efc2ae833109bb129c8964481865a09243ec8b0482db3a647498e951d3a3a3c2ae8065102903a62ae8814816f216403a88351de502b60cd80e91c1602dc02483c71daa02b471f856f21ba1c6c72940ad9c6201244368e3d078201ac2528587133e0fa43f187e7064640ec26e851d033a38b471c812d006e1b640b6871d09c202b40dd84810eee139a26ec4e309ba1b4c23f8e4090db38c403a83551086390c71a8339094e0d4c60740e9809203a42b78e5321ba0f1c38dc19d0e351fae2538c0e8e37140422585970866456c31d85c184be1752074c71b213603a22dfc5c10a5a16fa074c19d0e3602dc0cd8ed508963b4c033878700e6168c07480a320f20c9474887e5894a0f943f38323224239c2074d1011492292c25280671d3203a48a14787833a383c08787e501461e1c7478ec91d8621b48a4478780ce428c3f587871d223b3c8948ed69c1f384470e8e151c1e38643aec249065a12943ae47e59492292c3f284a51d1d1f9685184a501d31f943a280671c2202a425190d301d145ae054871ca2cf15d421947f789263fe238dc07521c201241f98539089a144c28c8e5310860d5405b819b1daa09941a980a5021607343fb8e910e362b1c62a816b18291fde1a9826508fe1b1c37587130c56116c3fb903b1d2213848b584a722ce29b28b5c26509c205ac2538b0522cf3bc4776481f8d9e207a86ec075106902de05b80750136012486e856f1ca6140422585970baa18ec219512f833a126205bc04921ba0f1c8b381e10b3a44bc05b81a5034600aa8b4c3fb1da5459e86e8835009215bc72983c7033a456e280844b2156165c24c84330c76178c2e886290d02155430381e3054a0ddc16550dda1ba3b5267eccfd19fe13ea889c56b0c761752880c10f1c2d3bce20884051de53be62158ef8a1fb3f840dc50e98aba16ea870c5a107e543762088ed6a1af428c87c9102a1871bb432f86eaa15713c4224484f84ca210c427509590be4002720ce530af23902820c3250d893bc676b886d84923b02430c5a30471216620283fb1de1215e274844890a31d54007484f88220fec77b48438b520fca420c06d220120e680390c29047169c855482180d6438240fc58921ad207620190dc902b162484a481380da4102405c24921f914c6034853090130f1c874400983ae0022403c501108107e60eb81f883ef075c0fb43cf877e0f3a1e8c3bf07a10f5e1df83d684470764111421b83b2086a1f4c3c107d1087e0ec821e843b076410e43eb87820faa3eac40b22b51dde3ea87768ed71f543b547ed902a1fb23e3c81510251e4e3e387928e471f1c391472b8f8e1caa3a3c7c70e8d1cf63e3873c8f4f202c3d3472790161c9a3ffc80b0ffd1fa640587e88f17210c3c5474d90861d323d6c8570f591f0e43087c28f4721843d147ef90da1fba3d8c86d0f611e4641c8790900b20e442847c1909e1f023c7c84f0f1d1efe42c87be8f4321643d0471990b21c6229bc8230a6d200e41085368fe7207c29b47f1903a14da273c80909cd1fbe40184e68fdb201c27347c3900a139a20cc7f308311f063f784188f7f1fb420c47a78fe210621bac7c306e91e963e083748f471efc1ba42e38f4a0b8a3d0c7a105c51e4e3d382e28f231e8c171427b8f2209ea3c7c78f04f51c8e3c9827a801f1c8c00747218e42003a38cc719001d1c9e393800e8e571cac007454b8a96181a881c06d22050d561e48354a18b1004889484583be43122b1c6ef108907d62b181f4a14701b48514e8183423a027a8c24f1ea1123e2ce848e858701e4161414183460502335c6ef0cd50a260f182888473078411c423783c208da108c1df0421083e0ef820e8417077c105420d83be083211ac1e1046917a637885e887e7) (q (ReplayFast.packedGroup 6 0x460c0fa8d330ef216540368ff7043e068445d843f08c6329c0708884a4db078468485490a82238c12290971a7549ae0d184ef034a394421a52698346069410681df0a7e00aa8c1c4ef2305499e09181089217068c0d2890b121200aa932c22b04d51c96251872521fd498e112826aa4c3056c0cf525f89a61354527525d8b9e067c028826ca4b717e42ff8554a4b30f2c1e484bca4af145c35a8191097d1f363d987cca4ab1bc427d525383c6078416552518a0e1f0a927c28305a149361e3842ca497089485c826b071218fc1665249a47e40fe81f851ea48f21ac7f0920f0376182406b844ea48b145422752438d320584869524188c2113291fc0c10359101e20484071c093eae7d48df9082a3eaa91ec225059d48ee1158352a473184c7b751fb814647ea8e8c37b06ee089c8e852378af6084291ac22704c548ce115826285a714541f7844e859f0b4c1c182cea46314540bd84bea45f03e4916c62305a148ae03d83f2a4531a4c7be50efa1de0b32913c3b1244b3f5c38052238c12084c1d082cca4431e6c15d521f8b4e08da90ec4790281486e1f78448a43313ac25f41bd8a1e1aa40de521780f208d290ac7fb0895484e25c8843069d4846309920f8a1e1c0a906c2f50f79482e0a88157005548262bb820ca38b050c8e250f58a8a43d2903c69d05b21f1438041bd82d61c147ef81bca0c7035c831420b8aee082a814d0290611481681081aea407184c37f52018a0e46728d9c67d236547fe113802aa3fb119c31180f9089947ee2e7826ca3f303c483751f7845e42e28fac727100547ce30085fb0aa9473e28591cea3e319b437b51ef90d246a28f6c67d0ded479e0fd82e70631033606691e6a3d70d8c1d851e98c261c0a8f3c0c700554796172831ca3c715d472951e18d3205841a951df8a1e46728eec3b11ff61be2856d0ad0e01476e0ad8498a36746cc37b433f8a1a05ac34f81bd067e1dc63d98770a3b3168c11b51d790d61c0a8eac4750281474e1218f10a3a303cc16551cf8d361c028e6c577041d3fa67f486f2a39717ac37c51c983f60c6a8e3c47109794716336831ca38701e401551c1813609b28dfc3ef030a13028dec60301a20aaa3d2c2d9042a1e948ddc79f0579468e35482d92345218e3808fdf03751ebe33e814d06161ebc3d6873110c606bc37d91b9817246de2f582aaa36b1c8c29b51b3a0520c2a8d8d01910dd46be1c482a6a35b11c424a51ab87060a9a8d4c6750ded469e80d86f6a34b1fb443a51a38f8a1c128d0c3a105a1467e3548700a33b1a74380519b85b21ef28ccc14d035d465e80d8700a32b167411b4ea382c2374e34c83509b8b08941654dc38ae2082a02ec05d1b8a01b40358dc29b8b01746e980691b89017602e805f00c23a8a847c05f08021654049908f07d140ce242803f20660f528c9c5712323011c106518f8ade17528c6d16506061ff2873c56d21cd462e0209165207243b28c4c077026939d603c8e74800f001c04951878f3e1e92873c5970c7e1b842e950978c821752018c0312282425c873478789121e1a725c013016a392c1074e7180f239c28c2c5890db23c928c1c43908654606026820ca2ff1f241da516d8afa45b28bec011041d45ee12e820ea2f30e54331c66305e145de11c8fff20f145d639d808ca2e701442bd8317041d45c63e583b2a2df00bc84945e78bce0a228a2c02f00b64512003c007012945b602a8e528fef014c3fb4ee584ba3b928b2c30322c945a62b686e10ba142762c7802f021a42728b2c56703ed456e2b49074a2af16340178113212545460ad831ca293166c2ea513d85ca0d423fec7fd06d944e62c7805f0222427615c8091213a087a896c07d1dc944a62d48238811f0f9c847808e8e7f1c6439f80c4a1f70f9c87d9074a06300fc18081f6844301a419682209fb715ec1074efd85ca0e941a84ef989d212fa77bc39b20293bce06884309de305ec0a04eed8ae20832774c47122313b9e02085691dce0c043ef872d03ed3b9e24283d486e31ff41b8451d8b2e1472772c59d0ae241e411c820f1ffe0832771c57d041d3b2e1c182aa9d9315f41064ec79c861294392c7250fcd0f0609680a9006e0f048a88e429d8b011c1044e9d807e0efc096885122713a6e03a80a49d330124052452f894a1644198852e9d2f297453084c714ad3a5630186509d1f10bc73bc4e9088d39d61648e738b464152738c2c910c139be1d383509cdb11ec33381409c2338448384e4380d644f2297c6d10a5d39061cf83bc9c7f1e643d24e3d85ca0c6271dc5a7047138e617685629c6321bc3814e2d850a155270fc4f10899387627a84489c3714640e24e198bce02cc14445b79fb616da70ac6df1dc10f46821803f090a0f42708d03b0fcd138e87f84a309c5383e3b181aa9c170ed47eb870289c71f9c81d84e290db01a4894485989fa125a427c1650e39208632f86db22ad205681883ce901713fc21647eb82aa05023f2c55b0daa16f23ecc03b20691e1e2b283d48ebb14641d381c489bb1ee400740b7806e02b605b80ea80cf1f6426e80ad0086066c3ae80671c6238f4252806b033a049471687451c7238d419685952242437c1f440678eba1f6426e80ad0086066c0ce81250e8a3b4c7488067094a0f943f383231d9e3b04738832d22411d763ec84dd015a010c0cd8ed50eba) (ReplayFast.packedGroup 6 0x352c4048d470ab616ec3158628990340f437c43c19a7e32041e08c7c9903023c2fdcd3b04a634aa047c23f0bf616648898d43078208fc6408cbf18fa001c68e80811a66023c247864724d5023e2c683c1047e320465f8c7d193a00bc00380591b0e023a2fdc5fb078208fc6408cbf18fa001c03e8d1c8bf717ec1e08c7d0b3a34722fdc23f0ad6320465f80070022083c01083c118fa077c1c78385071613e41a885fb1a3a01e411b82d10bc61554341866a9a3b34241238d2a8bf70e2c27c8c81047e32fc00380111dda15ac01083c103be174c2fd85550cd645cc0cf4cbf809a32fa640c3c118fa49cc67b4c798c12113a005c00b02e1213668e8c8d18f2092464047dd8fba213268ecd1d1aba092c6864d1d84a6091c68e4cbf8aee0a8c10643c18336067494f823f25420f046558745014a01bc03a8d0919aa13d427c84bd07160e141a6838f065a0b2c6998ca7094a4a1451943c187821d140398125000d0f0668683c11957049404c80068783336403481d9197e13d427c80a500de01d465584bd1aae12942ca8d53083a10ac6ad8ca107f60f026a9ccbf09de13e424b8d53090a0fd4624529fa53e4a860088043000d4a7e69d823f253e34241248d2aa53f01cc003812501494a3e30180d4a1ab13d4037928e836706cc86a47258da21c92093c1270086029294ec1a3034a0784040802aa53713bc0d280d5009e10b294cc253012914d605c843281cf07643a18ff7043e086c073853502c61c6294bc50f037549a60289268a52b156412585baa52705ac3548ceca253020489452918342074a945c09925154a3e03a8448a51b0eb40e9528b81ea04aa944c3fd22ad2146428814ea50f15ac2ea48138802204a6c3c007071e13d41c284f9193a361c653810d18fa01c4039807519aa0b2c69984bd094a4a166848cd5070a0e2c0d08d2b069a0cb455780e11745361e037807b00f201dc63e8d331a12335420088131a5535ce6b9840b1b0d35ce6b583ff1ae5361e1fa8d86a5070f2422452818792111a93fc1870d6a0d4293ec1a3034a0f1c024802aa4f7188c1665279871e0e140d281a10212110c166527781f204aa937c52b077a074a431c50f10c5499e25c819ea2a7061c0cf511f89ea113a848c0612122431288bc15f033d1cf627a844687a301841f443cd8bc6427a003c3cd193a0f4469d8d2b0db2445c63e802f04a6105c00387390e76410c3bd882b0e7a0f1c1e48d2f1a66161c792473d8db21cf4697855d21da4614792889b1a8e34242c085831a9615cc32f81e122a6350a39ec1a3034a394439e8cf70056157c0f085bd0b12342288bc3d11a7634ac1e69117223e077c0f08cf704ca093c47a511f87a234ec69583cd222e447c36c81a3034a00ac1e383c91a5e34cc2ae819d033632ec66a84a52065447e0248047008a34bc67b8cbb049e3b9a88bc40b08222466697841d1a6d242e1ed84969137161436685bc8ef315742af8d2f00aa33da39ec05500a633dc7a88cba87a3068c27781a507a21de401583c7085e32740d281a307a21de401583c71a5e00ec1e48d330b820f342b5838f06fa191c1fa890b054a33dc2b490750fbe1cf444d8c7d21fe34aa44dc1a3034a24640608129113543fe030824d0125242e1e48d33078e34bc01d890aa11f091c049490b87ea17542e8848f047e09846848c7d00da40c40494779879a077c1be838f054a153c2b587790c0d17060d181a5223d0f461e68c9d211e0f4411f85c124ee31f4697840d121540c620687390e6e410c8359105218a351c36e8d4a9217191c2b585d5071e0e142cb859d0b36350c68482cd1a66017c937890b194e02a415c91168b830f3484783d1047e34bc0228cbb09de13e4242849720b615ac27a84f90c8e17542cd85991a66352c25d83f5094631221e8d08f1a5e00b41e88c7d008e011467b8cbb0ad212141eb87df0e5a40c469543d187a2165c1e6856b002e00642f18555211e34bc0168c9d081a416c21c8d33000e0f4e030840d0e721cdc821906b220a43fc6a3865f1a950f468478d2f0b8231f4206802d193a0f440288cf70ad20f4c00343d1a11e34bc2e08c7d081a00b464e8cbb000e0f4439c45c1a11e34bc1e6856b193a0e3c1be84ef09f2011c02282a51976125c24292770c8e499c2ce85c0a4cf350c1c783851a120b349338ca705722bc459f809f0182285293bd05b211f0f3464e8055009233dc63e9273211d49d63c287e907d549be0d281a1021604340848ca6a2eb0cbc57b508f809231f401691750b3a166c2cc8d091a66352c251908ea2eb012463e805519ee10740168d370226104c04a87390ef6353c32291691a8e459469547798c8a353a1e6c7791a7e32741e68d2f009231f402a8cf7005a0e3c1c2926f0802104c20b8d331a6e34ec21d859b20b2329c02d810d22ea08fc12182391a1149be0248c7d00aa33dc016927324de07d2939c24d1a550f3627783cd086949c683f9074a2eb07d48ba877ca4df1df439d8006a4db0184046526b8802104c6c15267834a068493351838b3a08e23bcd26b0ef1242e0d281a123051de63bc837d071e0aac0d1838509de06940d08d3f193a350c67b8291086610d41e3802b03c20b34684890b0572329c8c1c46302111de61be838f0556068c27781a51a7e32749358cf7052210cc21a83c700560784684926d047e)))) (q (q (ReplayFast.packedGroup 6 0x34de28c8d36914f15dc4534ec987924a72727c0551d913716130919290870204421484580aa21126cfcfe110d6143c38081b90d32058425f4d9b90d2360e39983b49ad71d8c42f81ab238a1bda6b2c66d0db61bdc1a8885d02c243f26aec2252171356e285919e9aaf1abc359925a9a8f117c2264d4389fe328269fc50f1fc221ac0dc8d3b86621c0269bc3a9020e0712699c68b093134be8b3842e9a47155437782e91ff934661738cd88ebb06443ae4cab89fe32aa428c0a9006e214268ad01107793446284851f07be20343048fe12162035c0dd4d0d8eae1c0267ac3a51b8933b627484f119cb1a2c8ed4ce182fe0e9c1a64cdd87120de40fd82a699b30b3416880b1238533561cd91af063533461c183771977180c1554cb788be10ca655c45f0a55329e0d68ca38ed621a437c4ca188ca14aa64ec0792165246648c844c8e6b1cd40dd49c98c0625e6230843292331b0c03d844691bb0c9c15d48a7809a0a8c108489989f6106c226488f884e13ea265c5730799024e01a855d0b0e024c40e87390e6e410c83583d509960f422dbc55d220a1b4c2db487f8ab24562420c325065a0cc47238e610b4e41e23ecd0dd0a2a15bc26187798a02393a39ec56f0102394c41a85918a023ba22c6c59d04be1d1423585d48063068c0d280308a5f16a422343e7904e410c6a9409580821de2004c009012a31f21e9c3d31b0610146b543d387ea0fec6b74095995634fc27a84f907a6001c6c3807500e212f404a8d3b1a6633541f384a514910f9e6b9841d082234da04ac3d3000e01d469f809500ea0f9a1e9d2a11a7e10ac1e985c100ea01bc2978d730b2e447a297c9191a7d0f4e69f92a1085621041e9852f014a16341e4929d04c9163669f88411ae616322b4c5690fb114be69f842521a90f4e9508d3f034a03542fe83d3084a226429780950e7914be69f92a1084a0f4c0d280d50bfa18142e888990e8a068c297802b0b221b7c0d081a309f213d425d838507160d3c0ca8d3f07a6327446e887f08ae34da43fc1a110fe229c949888e91bb068446e89c9252625e264ecd3f08562466420858c8b230df427a838509de0684937452f86fa13d41c284ef034249bc69f81a501aa18141e985d10d8e10ac42083c103460df427a838509de0e2c27c81a10dc21b7c24a831b09760d3c0af81951c3a1b0c1588591193a14bc6708cdd19a233b466c83f5224914be48c852e993b25a4446845712ed246619683391ac914be68a8d111a1a348c65b83fb0a5d22669508745071e13d41c2807524f20b2c314844c909f066c25f4841834a0a8c06a47d980821f622c6ccf71a5e01042c6472d8082456a2c8cd191daa367c6ad8ce51b06366c2c890ba8d8301042b4904887cf13d4037844e87a70694947421f8042429204ac56b071e0e142f1863b0b2e17543148091087e089c165409189ea0f4c3144009801234fc04a809107ce350c10f86c1000d087e69f88410e5a0254699821f012213d42158d2f0b1a047c224458d878234fc0d280d505160a8c67b85690fb10f9e69f8841012234dc39680951a66087c03083c1034a16348ab909307ce327408587e3085603548218d2f0546456c67b4841805e328464e47d9a0ea40e482446c18b2e353c27a8d4707a7041422440919a7e0254699821f001215ac1e08647083a34bc21280351a66018427a84f9000e361c04890910e6e40c41e98d4b1fee41ac2cc88410ba63424115807d097a1b0210fc3f907fa246204acd3f012a104c2068918812b1f6403d8ca707921cb494e807f19aa342402f81d9010a0f040d0821f1b0e327404a802f0152427439c8d43087204ac1f78a4913c62264427421f8fb20e141e4872d253a0e3c03d82cb1a12017c004859b1a7e0f0465080930e6e3fdc10f8d430bc61f7e31d86288fb30f24396929d1a12017c1e08d3f03460694003802b194210ac0ef8d2f19ee103404987390ef3410c8ad472d8022001c0278d2f081a0044003804b1976013467b804f1a5e0f047738d2a882b034c30340099a7e1054004842b0fb100260048d3a8063077c026802a8013002420a8d37084a34fa004c4150e5a4224004804f00960f046978cbb0ef2329c02d80308ef30f0469f84431a86160c31890e90fbe209a004d0890e5a0f2420a83c11a7e4a7400487791aba068c0d2805900be00ac0ef8cf48ef3105484480090e5a0f2494e80850782079c1338d570122016c65140099a7e069408580d5001240e43bc4ca3994602426abcd571a7d328e0d181a500b2017c0158ca3023e2202844c415194234fa396c72d082940f687887e48e5b0f0469f8d3300c21cb46508d5d8122355e39c87dfa0861de6212842b1a6e40d46974009878234fc14582a3001233da396c0611a7e328408583c11a7e06943bc842501aa10ac69b828b054634bc81a8cf70fbe1cb40044779809e34bc3bc858721f5328601a842b1a5d105620a8d33000e01646c383c11a76100c2c3916f0b0e100c84492991941354e2ae90749a8f178c31e86288fb334ec2078d2e843f163c10f82b9194d1056003807b010201641e08d3f082a10e420e8d431a5e34246538d3b193a103c84e4415870a001c03d838f01020b2c03f801f078234fc6848ca71a76327466a8d370b1200bc20a9139228a350c39c87370e76178c2d090431fee20ac3ec90e31a5e) (q (ReplayFast.packedGroup 6 0x4cae05c8ca6a5ab40840d652d390be1d8c0d686f9017217ac77b52af89d210ca910c381063102ae05592af24424b2e9658bcea44302ac1da87cb10be1d8c3e4886b0e264abc967861324421bfc98c91f10d321b9c99552af876a1f2c96983b50f96217c3b1839b071206b48dc86f8815702ac96a92aea65f084c15d80d71c354abe1da87cb0ec64c6c910c3b50f923f8419987cb0ec64c741da87c910d60b941d38ce102fe084c0f083510d32169c38086ff0a06142c30481c501ae01e4910823917021adc95752d5a5aa02aa989c6f105020e52953c39b040e1a2418d41d99fc21e6c95387bc815702ac1da87cb0ec6076498d52ef8a2a4902960cb8923be2a120ecc0ab076a1f2c3b187c91fc207646ead31d0667143c94241d981560ed43e5876326321f244358d5b10be37540ec80d723e206ac0a1831f0406146491f81ad0df22e0405c85eb08c2060421984490862067c28084c283b3375405583b50f961d8c98c862b03b2447c1da87cb10be47c43e4886b1ab61f3c3a687630b9e48fc37c8b810bd606040cf86e9010a1a6408c86ff08a2182432841d9876a1f2c3b193190f921ec43cd871125de0d7c0ec869d1cca4c3c0df87bd05760ccc7594dd581560ed43e587632632217c8f88dd5223e035c18f81e7265e3a041c08377063937561da87cb0ec64c6491f8ae706ba4b0490b8e568bef21744348d3f0fa502ae83685f701551bd60be9110815718ac05545f7876a1f2c3b1911f076a1f2c42f87630bee035c1cd86f523e20c741c085191c364c4c0d6924108c2066c159810f021a47646ea532f876a1f3c3c587cb0ec61f244358d5b165606b41ae8215021a09522fbc62b265e02ae1da839b05161f2c989876310be06b437b86f9015615842fb532f876a1f2c3b1911f076a1f3c3c5874d0f96217c3e4886b0736042c37a91f125fe0c7418f81e507020b9c0f393352662307c6088975160e142c0458703023218242288519265d4cc66ad8b2b042a4cc299ace810302067c999c06f01494cc66288b2b06ba022c12a46f5873607ec37a532fa5a21132996c5f304e20a52995c71725de0d7c7a052d7a5ae2f3a994d2e7035519ce0ce831e83b30ed43e487cb0f361d8c42f82c1057e4c640ec821904e209e449486f70ce61be2993c39b072a0c6410290a8a64b1a242e486eca647081c344831ea55f0ed43e487cb0f361d8c42f8d6b057606ac37b86f906f6050c33685eb0bd20c7c10192aea64317ac37d531fa47e2e0298ed23f15094c6e91f8b42a63348fc5ae531782ee4752968c10325a11bd618c831f0dea337298ac16b0a1a3f8e1d78fe3037120ce53991c516551c8e05c8e7c8bef178439188330bed4c4e3e587c91ad64c4616b87bca61f0dcc15a833ca61b2da48a28c42a27f041489f530b83460b9c7fe5309a1224c1e18c93058cda050c981d2fb03554c0615d837306814ae608092b8a5ff08140ab831ea5fb395c90b8f08a38b03848e252fba0421bda97cc7990ecd1bd62f586f4a5d74be49758b32a5f30da41ae8c26a55f4abc2aa827112894b5617292d4a5ef0ed497acd6b0f954bce6b5876ea5e301f411c5221876a09c491087c8a5df3f545c452ed8d1e0c72975c35f160d4ba697281d2a5cf40341da52e582fe34da971cfe307694b8618f8e4f09354b7e2f48554a5bb05840cf52db8302074a96cc39b07120c3c15252d781c22b5a96ac3b50f964b4e1cd8d6aa5832d0c9608b5ca5a303f401552cfa47e2e1a966c6890dd14b2e8a28b42a3934724964c3891ad547268e482aaa58f47c437452c585ca35aa961c26f07294b0610a835d1e114afe637914517114af61c4837b071e38b295dc38906f60c6a95cc0fb00554ade2a0853f07120dec141831d063601440a8802aa56b065c18e52b3a53a0e241bd92b08fbb0ba433547878fba1e1a958c31b063a014410652af924e24ac2aa52ad9b361be2955c2e700554aa61cd8ffd202e0ba42aa52a785760ccc0da52a3a5461d82952cca3247d4a8e7f081baa54302e494fc76303594a76166929305a14a66277929b086538b680b8e2d07294a5602690c0a52701e483c46f58cda1bd2947c2e907294a1607081baa4f32f440708ad8864344b41905273840e0aa2332c6650aa949be10a8f16a4d701cc11a5233a0923db2918c10f1c51476e069802aa39302e40d651c58a1a06ea8e1c6090c6d46be1d38394a33f0a042f4519385ca33828c7c16b0a1a06e28c2c15b093545ee3b1923ea2df080c13651678d321ba28adc61d0c9d4566172915782fe0d428a2d001204248fa89cc555220a08c41a7512d87120ab288fc1430355441635786b30aa943fe2288085023543f630d861f0aa939be1728e6ea1f707ec1364e4b8736081c310c27d054d187630e86210aa934560d28e4a87ef0e8468a409387ee024a2dbc4170b6d43c62c49294a11f017c84750e3880243fa86ac25d225921fe2c1887e8e7b3b2439e50bb88f248c2852c09b246542761249184a1230e6c8e447a183ba1e82171c1dd05c51e4e0ee87928f2307743c8427b83b609ea391c1db0e451e360ed878c8f1f076c3c747c187861f0220cc3c308311e9e1e187a68f7f0f0c3df50898a1e1c026a3c5131a8d32ae2898caa996f13fc65b412780ea049a824c59b231d40c620691048f0f00fc3c350118ae245ea7cec6cd1f39) (ReplayFast.packedGroup 6 0x42c95a8d1526c63424723932701c223629b1c2471b7a0ae46f14d159a2a042295acd0b048e31fa72dd2f326c520ce9798832855f0b941cd86db2569021e15781c9010e2e9454b850f0c1a3f844358d3f0372422419c8f088c1b0e6c3b0885d035606b48f886f9028602e419fc31d0bd60e24155408783920e6c1de833f010e2c1c55880e127ca0e6c1de8787184e2ac458380771cb63c24306819e9cb7309c365c0e10666218c3b786cb27ed021e1798087282e396c10a8f091c8e0d8403b8f0da7e22b6272dca7316663c3472b8e47065a396a9fbc85f0ded3c3653980771e1a3c24752833910c53c3678693f19d420cc44314f0d865e218a19fc1c90736042c19f8b0715620384786933727cb391c6de82471cad4cde78c86c305553c3607085eb0df221744338fe10e6206d4420c1ab02c24f923c3c70927e10cfe0e4839b077a0bcc043833f042a3744784808b06c2316219fd4170736042c5398b330f0e34ac6968e571e321b0c1ca82a505ae0c4419f8f3d165619d42c88b248f0f29cc3c388411cb706d43b7885f1c5f1b5c37b47878736042c78c86c3055617ac37c933710b9021e363870927de4fdc6e88f09010e022c1298f110dbe1b8478a8f130662138c32c8ea11e1a065c8248e790f0e3c2a157c1c9010a0e6c1de82f303360674a00805900de01d41578bbb174a2bcc7178bd106c216d47998f3707f617643258f349c5f2e943848bcf27ea16cc26086df1e6e3c441968eaa91a7395c719832d1c8d0abe46994171cae38cc7238e2f1cb60cb409684a5184e30440b88fcb09ae1d6c01b82aea80306740cd81c907360ef4a098ba507362a5ca008af327ea1454287941517a21c3434e836127ae3cfc174901d24815056579870926462f3ca0a84c107da2eec2ea85b31ed63c441978f36a82b042c36d92ff014950060859400a82706740cd81c907360ef4a099414a8372ccca0cc69d10c5505617988d3282a505e9a880e124f22ac410a83611e11505672b8e33282a21043688c26a82b395c719884110c62ac2469c70927de4fc49fb8f091c8e3a8473c80df01c24b5c198812d11ae234c3098f150dfe1b6c4378f130ec64fec0d6541382160724a0054118632503e1c482a4a75307ec1cd804500864ea29ced39d1bad4f6628a84469f8f081c2b6831a9b570b949ec4d699ad236ac1278d069cd3169c03c82389b83370492293f49b8337049f892d701c249143098ad10d523f1a6e0cdc11cd2094c732540d8c12112aa05ca972813143c9eb540782860c62a02c5990d7918360a1815b0c1a47be0d5876b23dd500e0379401814a004c08453ff8b2206529fed3f117493f2e0d68fcb02294fee2438850a7f34d3c84453f7842a4fc29facba517922a5c9f9c50d1ab605ac86753f1984a4ee455853ef95e62cc49dc8a72a7db16445e153eb861e0e529f4c2390b4e066c1a853e78cda1ba29f2c143033d4f8e78e8dd7049a3b329f0c1a10336067470d92d105ce050427b8394a7bf02e496a53dd988a1c441b08f1ca7b701f470d53d9a54e44129ebc7011ad621ba9eac04305494f4e08382caa3b73ffc98581a523b6361a9e8c0e110c54f3e69593cf1cad4c9e1cd8395264e055c85453cf872a01dc78c4415840a0a9c20a82a4a79b09f4165902701ae18249dbd3b7252d4f2e06b922ca7933c5c90b8e62a78f08c416653c585a20b2c2d193c380e641e29e0c19d06311dc63b88340a77f032c01553bd84da099403990b29ce701cc73953bb875a02aa9dcc61306664ede7ef920ea76b4c4c2aa9105045a0d3a9d9c4831f0d4ec628591e8a75f09f48284e4b8c02392a828c3a920a14eb635a819106a14eae0f38254a75340241c48318a73f47649cf53a784f2185415e53a5a15612f29d1d21f209608d49d0c07d09814e7e825921708954e766e782451c094dfe17292a71ffe1bbc9bf539b95a2164456553998a023fba9cbca8506662d0a9cac7c9076d4e4e5e8833315b14e4606b92969ba705fc1d38dd2a0a3188c828538f84b6067a9c6c08b01822dca9c5c69d243e3cfa9a0c609268114d62308534a713383c3e55387832e34da9c2ce29021a398a9c1d10706654e0634e9202a61f4c3c37f537f85ca3ffc1d286f122714df628a8842a6e34dc4327515b8bd6456a9bdc68b25c14de6345937782b60c7a9bac59f0d894dce34c93718c121c12896c39b225a0c629b7c4610ca54db63448203063d4dae30182a8a6d30a142f4536781c207629b2c04f01a94d8e5e88ad9238a31aa419c83315e54d8634c833ca6bf080418c535d84020c7a306cbc3042a306215fc2790c1a0afa9add10d08614d661128ce0a6af055c18c53558c060a9a9a9c1ad0e47180c23087228f831f043f8535195e60384539534f8d321b9a9a6d0bb00554d2e0ca819ea6934d2454252e982164ba29a4d14515ad4ce699a81d2a63f451461252638336498a960d2c116b934661c083891a3102ae99c80ab263e0b941da83a50f921f2c7f0886b0ec64b9498e850f1d47422475181b8a67b1464311933ca68f45b49a2c4eb08694c7e99c80ab0216074c1da87cb0ec61f2443593191ab64cd498f53438b9e193a98bc15b05ce4c5a9a0c0d724814cfe3e583b4a67b041c920533b83ca4aaa99cc3b50f964b4c0555337960e34fc5395063a41e418c94b5335830234da998c85f2395))) (q (ReplayFast.packedGroup 6 0x3d9a0e0c69902c24342043c08703820e841d4906c8387182490741c1810e0e041cd81c103f64c220e0d3bb18f22c4c0e19129010e35a41d381c1181208dc90f926b0b3a130461e86a91e7e379c1298f6a9cf31a6c4314e6788c210c20e1cc792776021c6b483a7181207040e183811cce2ec4589821511a64f7406d80df162608544c68e792326022c6174dc18db60c726b4cc7920d9348e2e186ea98f3021c1cf838307020e6c63c8d231ad207ec84882a7063215cc0fd85fd033a09b42ce90550ba21a0c10f4d699a46021c1cf8c7920960e8c9f7823723b2487c90b926b0b3a0ee46e04d23810e0e0c1cd8d2303f64d52691c087073e31e411b91d90b3a0ee4301864e98f3021c1c0839b1a4631e404383a3073e0e0c1cd8d69174a4ea6558938586661dbc3b18eaca657180c9b752d388ee1ab434187dca3b747cc96f4e9d8f1e1c8273cd2a707360bcc0cd819d1d420c6418e8e79040a1a2c74e8e531e153ab60d680b9197535a604383a307020e6c6b4808707723c5c04383a307020e6c10a8a970a1e4f5c6b583391d5935a65798a7325e60cca63cc087070231e41cd8d2383f64f041314d098dc21c3263cc08707460e7c9f793fd07723d0478b8247065a37a42a6c19b1d6102460cd84c0810f02449dd854d1572143c043827d18f20b4430490cf241d31e655c80d718f206ea2a6c0912776348c4c78993010e06842a682e5045e08c411291db26fe4e145898711040e396c6b4454d81224eec604808704fa342416886090a9a311434e86ff219f4b4c437454d810e09f404893bb1a1215341684d23a776024404393a9279a2ae268ec50f219e483a2a6c98f1326068469b86250c4e065c9918d2281234cac04842af984e1a6c60f4091855e021c2a68231045e07240f080911c96188c85880d7270a347446c5385a3b61bbc3788554812302441cd8dab8e1a0ef22a6c2af010e02440e4839b077a09f4386862321624a7406b85a70a9a347694b8c79a5a61dba2a6ca7315622b641b0869d1e7d105663c86f681230e6c04383bd03920abc0f08091045e08c420a86f10a9a476a20ac2e5254e0e6c20a8351032e0c74341855511b2143c6b2441585ca0e6c34c8dab28122362048c08707360ef438481c9055e09f43fd841505a2168c83c827d1a3a00841cd8625043e1bbc1748683255213e46c380910fba107c34c86df1ae650245614415855e021c1cd83bd0e12072413e9293082a4e129edc19f062e1ba29c2d2930b3a169c2a380d703c244fc1738151261642ec27b8141033639845398b0716561aa44314d09820e021a20ac5430a720e6c20a42af87360ef4684839b010e0ef49d49027055e183268ec39b040e1814153460d8c461c32157c39b077a0abc9f4860c855f0b941a782af27a51836813860927b61834435920f11b22ac437f8d150d324e14312862727c234740cb932325514fa60cd93d327c3409c304827d05961834435920f1562356c37f8ad10d32110c26053dba79a29ca9e9c2e506994ea6043827d27a54e166ec8dd1065e379a7e7c0b91f9d4d8e78c8394a32708546e85157a5f606b27e3c8690df533769c28de898f32174255c86b1ab5021e9dd810b010e31e47e384ab045a074c1cd82e503424c4c84881fb2776263c4c98cdd02fe09b49b183508957021c08581d32776021c63c8fc703f633742554fc782164fa47e381d327b60b9411c85a722ad3f1e5d88b13046e08d490b859d00fa3ddc0708e1b157131e69dd808718f23f1c60451318336098a7e3c10b2326074a63ccc791ccf07ec1318cdd83f60e6c0ce8cdd063131e6043810b03a64eec0438b131762085463c8f169b7b4b4470d4c79a7762c4c10a8f0906c23114306886b1b7a3a8419483310f7a3c541378c789b7b06046ad8c3c98f34eec5898f09131e264c1cd86df0db63c4497f825327c23742043d32b010d12ae136859d27b64152043c087039212aa419cdbd1c1a044c72e45c189d2113a255d3e907360ef425582e50b820d4434c940b07360ef49f484ab05ca17041a885a7047201e4010912903c220cc63c8e5b0ba6192c31f844a9cb70e6c7e34c798d320b946b5886f1cb6145463c86fe9cb7396c8988e669eef36f49d48e569ccf0c740a1815b1cce03848f78aca9ccf399c72b4c7d8d324d444318a7290670b941cd8dab0d6a1b7c98988330bf717ec63e45c185ca4fa41cd807d032e061c0bc8239063220cc2a3859d040a42a42e08e6107293ab63b781b89cc331fc34fcd2d04a634f2255d129042608dc8ec921f046a485c2ce807d09564e8c9fa44ab895638cc9df80e124f22ac4922836115a21a7c79f4e33960e4d4471992fd06623982255c70927de4efc07092d7248a18343098ad110d63ab47bb84ab0e054fa6935807305ca4fa29edc07927b54fc66de8dbb021e377a9e7c68f06354efe6de92fd2753094c72f408787360ef40438d0983f6098c6848264a6c7197c2b68554a65707ec1cd930919bb0e2466e9009264f17ac9954d09a75207ec1cd809b033a0c6418f81e507120b9c66e86e10ada402432285d10a8e4efa043c08705ca0d3c34c8d0903922a5c172839b281134266848086a56b3744723810d1c45345695a8d2c9a13072408582e5069a066c1a7839b077a060c0cb818702f20c6418e8821106634246968f091e760ae49e74d09840e) (q (ReplayFast.packedGroup 6 0xdd2a0fc28f0f45507618d85772561506e132826d00e64152a03c69d27a14b0e230865691bb4b0c46e53f790d6422297cd2f9052d4f96109834ea6bb055c9ae53bb83224f4a053d3bb014d4efe2f5821988c239f210bc219042e47d2987c86b0f624c3c3de53a781824bee1388292a3a7167482a498f885a013c86042898a2e0712053c0a7010e0a245d88b69247e030413887610ece1e6414981e7063e055c0a8931106360ddc4c789930216474a8c9c59116f5391e0a1815b23de2dea144c08705124b2c0e48e4685130e5c97d91930392029c1448271195a0b5c9c6c27126cf1ef498fc761247d32b606088dd86360c740f38cad223d0a26043828905ca237297dc397014e021c98d87610ed621ac434919317a246a45e1815b063a0b945d291df03922a5a8c9c709010e0e5c053919307020ef28c9c31b063a055c37685cf1dd9029e0539192a5e71b0c00890c0a56b3fec37b51938cda021c05580df16d13f7e280842c9f8f1a2434190fc9eef14649204f0d8a2e06440e24e678b4a1af272fc3ed088d08ee172823a814f07240534dd58e6221d2053c66d010e029c7238dd49c9319b406f4e47810e0af60ec83112691076654293b9170d029e1cb866d014e0b9414480dfa5f648fa053c0a701be0e5c336808728160af41de870911ba076413893671c6b21748f848dda72e3f7c96042bd810e0af4a05839702160e041448e471c6a0c640ab90c104e23924426931d1c4a1d843cd88dd0f79392613883330ee61e7c15d819d0426098a71ac08703ce0ee471a8f409c8f021c15e83b91cc5234e46983329c6b09c44698333109a4c74656d2f90525234e3b787730f461e7c46e4289810e4bcc9cb40df8cda021c06d40a783920a2446980df014d07b698f8b5c83d708541b092fc81bf0e5c172839f01be065c18c40a7810e19b40538dd5195a234c06b8289072e485ca05821503da07ac97e8ec1077a1b84719c24f1e2137565a18bcf263617cc6dfc76b1f8d234e04380a705120e5c33680db195a234c1de839f010e19b406d8cad051207b4a0548d39a124d240708e571c6e093c72f41ed872e0e041dc831902b607b411b921f0a8a14e42ce88d2814f0724053411981823f2a06dd2fb2635029e144839701b60b941cf8319014e065c06fc2e527a639a41a840a7810e19b405380db073e046406f8cad95ce29cc188d383247d037e33680a701b60e7c08c8cad05120e5c17283190cda0464043819d0622037c4194cad810e19b415ec0e103b34bec98e4119810e2a5c98d850f0ec21dac7f0886903721bec0b085eb27a61184219912910ad037e2288117271a046206dc289010e036c06b82bd2816076490b80df03d532962b9856d0c9907ae10a81eb1e12066c1b08f0c81bf0e5c06f9416909b030454240db810e036c15e940b03b2213411b859d24d63dda469c6eb0d1d213610a8e4681bf0a24043839707020c6406f80d7242e0af4a0581d903db06740f541d995ce29cc13881d9247d07ae10a91931d82093478440df85120e5c1c08319014e021c06d80df042608dc11a859d243e01f493593bf1c65037e0ce92b481b7021c9a881ed280e502c07080df01b607aa0f6c941128a2a5c06c81ec814f0724085808705120e5c42680a705ca0c640ab80d50036065c9e98e3b06a11da62bc842c814f0e5c14480a7109a042c04380b9057a502c188811511a6004c00881090ed1234e05c8087057a502c18881150216430406a801b0ed308d43b4941b27b91da610a8e49049a38d2188c74b0ec61d247f08dd4814f042c04380d708c2029c06a8019002e055c18c82d706220384542931d04e21da2053c0d7004a009c05381ec909b042c0438289072e0e041cf831902ae430406a801b004a009c053823503da0af4043839f2816065c46942bd952e4c6c883929683db021c9a884610622501ca0580e101be07ae0eb8215150a235c98e827103d607b43b087bd0f360b7c17093a7057a1cac30b85368623021c5d28a972636143c3b08fe110d606e48ef816b17a22f24344868321fa4572144c1c927ca042c2bd8087041a004c0088109008e01349fb8311072e21346c383bd0e1a342436d834f0472150c144941d072a39849a8484da7ca042c2bd8087041a004c0088109062e011c02693f70622393c0f383971cce501ca0d884d047215142a1868f051231f41ca84f909de125a63ec4f709da125a426c08727a60d3c0c3865f0d761c6c2a1828918fa21346528cad072932964268dbf194a0e52a0ecd8719520e52a0dc397282f1c241de4dbf8492091c6df4e679cce17aca0a53e58216021c2bd820d008e0134009801127c950565a1931b2827030414cc7670f320a62a05d31927062ac2a04cfe1066507660ec8760a80f038498e8a8528031d9c06082710f320a4a9fbc10b073e0e8c9f2c23502124ad29eecb0714e64d44a0d52b5a56a4f745798b43018238941238dbaa7bb4ad49ee821515ce4d440608e0ca7bb2c1c55880e127c9474e9ee81d29bcf379c76b91d31bc14fa606b81169bcf379c12582511d8108ce8378627005608cc16a53e183ce501a9eec1971b794f06037807305954d560c191f6a6130e2418882a6a35704346ec50d1a3560ef27b5cde91e2e090c7704de79b9209146e84de3a62618a26b4c59d0ba531e611b91d924d616746f18f3b04a6) (ReplayFast.packedGroup 6 0x2c4aa47d443055a52361ed83d9041d522e46981c928e329cc579947f077a0e0c9c293ee91a7021c4699470a91309f4a43c3a90b59234ea2288d2a82b1664362429981820a6491f53c9810e4f22a00d4012827021c5eb8c2516ba4c642f981e928255006043835927932d448a28bfca753021c9e48b9691a7021c46994709cf70c1c73d4ee380aa3b8a71fce3f0525234e04393a911a62f5c5ae8ba528024c62469d3a9077a0e8c4698f40a7932d0c0f49414a7534f249d45203a4063092a42c76f29071d8c42f948183560c1437b53a9974a0ef41c183a327524ff29e4cf41010e0d640e48b97154a08540438b9701c24f223d5c3af0f560c22a3fc08715fe2b9c5798b0728fb0b649c6540183d25002a3dc087172e2a941888b50a8f30724469940ba8162e92469c08706b22e5c5528b5101c209c446954778ada1a42a3acbb1256b4ad41d75473810e51c6a358f40a8df2bfc5898b0728db0d5c7a0546ba8d62f5c1b18c08a8d70d641ae8be0a8d308541ac82d91cae3c2463c82b70f79461e5cb8bb1205b0d8c7a0430ba05a0c2a3d2c08727fa51a410a9187154a2b5c30987a4a30f0384a3382bb05b2461aa34cb9705b2420684086f6a8cf021c9dc8bfca8cb1a1c2aa4dbf9b7e06b2a31c60328c30aac15380d31fb5517e1e583c709295176026804b06310abe157945b8d3a1aa4635545981822da2a2bd3f70f91515628c906f200e00aaa29ce25235746ac72b54518b9e1bb2a27c0c11c51513618e80510635384e711832d1c25512e013801901a94d5e1009356a893143c0dc5447833a5102a22c3a10779510e2808434a88308340238318a87f21ac8ef543da28a2cc2a1dcc69287345145c054358c464902a0ec2491bad4f5e25c844ea74b14549d252bf820e4afa9afc60901ae0b3a95fc623059d485690a82cea56f1c4c7a052698ae6181a927cff50e05492e141906ea3ff078c0f082cca3ef44fc92751399e723b3c1488e249c8f09446ec420d86325094106416788c21942055d13f059641bc8ff40a7984a237456b408782ce021c08580ab16d2029c0e99145267a310a71ac6a90e0935966ea87028e430b9434486832271059e6b28e350e420b940b38397010e4afc723866d0cea0c740ad914518c5391e06f81669c6b1c841728167014e0e841cb8087249608fc724831d06364ac40cb819d0ae247dc7309269256e0e526b2c72105ca059c05383a1072e0ef404387091c920c7418d8157032e06748fb8d5d21720d44a0e92b124d23bb495b83491cc235042f98b308e4307243904cad8c4a189c2aa49d5871a1642492d4372181150e2a186068e43021c3909349124a059a46ec86b03863f844359297066e035c46e87bc924b021c0f6892513aa1824a1c923e93ab029c724935d010e042c4ea83a1072e43049af82d0924b029c1d0808703da3924085892513ab030491f8e251a7e1d8246ec26f05a11c8605381670e42188c1cb80a707420ef438480df0cda4d7411f80870216275406b90c11b0e19b405380c1247e4a9464f87311f9a17ac46e845105ae0e2432882cd04ba385c14683748e430e5c05383a102ce3924311923f254a1d9c2f5874d0e412496a1b94328e430304053872107120b34168929d01ae167408b84510ca11c860538087195a4ac413785392539059e0e481668313063c0c4802a82cf021c05381670e4250f41d08397077a4d2438682e5072e143c6b294408e43029c1d08397077a021c0b38709171207241728a851c8e3a8c71a831c82cf07240b345ad820e34dc9f8807d0595059ea1a80a707420e5c1de870d010e029c1d08397077a50d49a4892712561c840b385ad07120b9c9ae913f05960b441138609005650ec05c906e8b5b0e5c2878927125635ac18e831b27ae21bc0288197033a054434c920f227e4f6c304848f059d059e04393490a1e2d745c38925125219b468491f122ae217405f80bb1fc221ac69f81b90e02483c79b8b7302ce058c35186a70c1616b48fa4721810e029c1d08397077a50d49a4850f16ba249449482b115ce50fca2082d70712510c304943b241e02fc05d886f10ea1d8c42f87a30eea06ac37c85e10f1e06e409681670e41510e166929d0b4e16743745441863a0c6c9eb92b1032e067434c857127b550fe043934916ba2e1c68491f110ba34fc79b85b316e550d60e48087014e0e841cb83bd0e122e245ae869d150a50d4287862301ae4f5c1c482d0a6b30b949ac543d87420e5c1de870d07420b94112834f1aba0e5c1de86db0dbe0c740cc826aa4970e5c05383a124960ef2927c2cf249e08bc015524b8e120b9405383a1072e037c336831d032e06740ad924b28790cde2879089066e06e24eac3970742494c16882cf249e0e2418e814302ae05440ad943d044e00ac4ea91ef136d50f65928675166550ee0d694399baa483a947c6ef251d50de025804d063d4d7e1c4828301aa012c9af5435971250645ae53f1a7e20b42a19d0c101aa006c141924f27e30b2c2d190789c4f03045c445e7816a179a419d3f1106604340888e26a863197c2ed868ea85f11e427d542d9fc21e6c0da82bb02c250ae109834ca853077c0f2831aa75b0e9c9d6542788c211228c0d42523020c62751c50f1fc221ac7515425863215ec18e47938f2614da8d7c2e5235d508ea10833283b307645a154218eea))))) (q (q (q (ReplayFast.packedGroup 6 0x139494b88630ede1a9435084a110be1f0c37c85df0be21f02272c6c701ae0374a29871903361fe475284e5094e16cc79f86df1e6d003628786c7128606b48ab87610ed619c433d8fe110d621a40dd81b92112483c37c80dd094e00328dbc50f179e250c49f828b015e02e405f80bb0bc23a760d5814505ee0c1437b885d1fc221ac3de81bb241e03743058e9c8bc31d843b58ea310d20e2417cd1b70df102be2878943127e06b48ab87610ed619c433d82f91fc221ac43487bd0376422490786f90bc202bc3c7858b0fe151a62b882a8a86718bc37c54138bd610c298dcb89274e4e5a14cc1c9053116b63b58869201d0a662d682991e821c24a3d80db26364c7491f833317124e9e80c876e81b72f4433b80daa4f319b437342998b5a07ac93c8709053149e61cf83bd06f251ec1b393a724f22f429d3d31b263a48fc0d581ad03da0ccc18280b916f61dbc280885f264225e298dc7610ece3f843cc939703d24e9a93cc941128a4c6c54b93a90ec2143c2f58fe1037211840b086530cae0d4430d85c922093f4e0c389c98a2a43aa2d6c5ad073207ac1cf83bd0e120a640e4839f07320ef43848087139219dc8078f3d10ce1cc40d680b90c06042c15582a904fe3f6c00880470212514a4e4d3930ede1d8c0d681ed01723194365c603043116b61cc81eb073e0ef4384808717fe07240438b97154a038494b88630ede1a6434d885f17ee46a40c3851521d62fca14cc1c905320d9c93c8ad9290a4a5a14cc087172e2ffc3658aa483d716b414c808703d60e745838b13010e2bfc1ab83af0f961d8c0d681ed01722c9428089c9256d1e1e338867b042d0a662d6808715fe07ac1bd837702160e64573947f01821e1c59885f31b7e0a6418383031cfe389402594328f0f2b9c91f87611fc24b1c0e48a728b5b07ac7e9810b03a61e1c1bd83770b590cee19d833d02c21a643548c3d0a2e433487586e70dd61984949c56d0d293f4e0f583bb07321e1c1bd837725263f4c5ae81e928260a64a1dc5eb2803188c9b74fd383d60ddc1bd878707320eec7e99292a7df11c428090038356400c37b5293810e042c5a880c1247e1d847f093ef1c4a1a5ca198ecf0022010c9f88dd904a2090c79b8f090b3a4a4a9f7c0872802072455292c78c464e4416848d38a3243aa3c3c1eb010e234c1ce878727dd1e9634c92c68f0f021ca3587870f4a30241d787cb0ec6217c0d681ed0df202e460c85eb28865234154521f8bc23a723d2c08728d61e1c16c91b30e2250ec10a8f090f4a487c11b885d0b3a4b1aa1dcbb1178651d41d7866d0f921f2c43587631ab606ac5e4850102863fba3c3c0870f0e2f5a9f7c8d328e54f760d58eef26330c1c37b52d78d0e1bb27e9c3591e81234e0f58399077651e47a041eb810e234c0f58aff160e0b647e992d716260d5c1d791b30f921f2c59287bd0ec6217c137923f035a1be498c8ae6a5af0e8498f8ae704fa4b5c2d68a72a63f021c57f80df287a19dc3848b32a5af4b5c5834fd383d62c1c0438aff05b2234ca3f8fd316260d5c1d891b30f921f2c59287bd0ec6217c13781ad0df24c6605c931e9fa707249f7870927b907b60a681aa83d7021c0f6946b03d63f4c5eb8c09076e1f2c3b1885f263206b48f686f904fa02e460c931f8bd6523a960c76310be522a8d9c14d23653f4e0f6810b03a607aca448fd2a3272da4a368c449fa7021ca358fd305b24b0413787a30f7a1f2c8c952c18216521c0e95193a63e0ecc5b44fd3810e2f845a88ead9fa60eba60fc517030211c48c947af8ec6217c60f41ed91a607ac1d087af18f207b413e91ab1fc221ac83181c9156131e60438bd70e12309c33b900f01be219c5ae873104fa3ab23d7c8d303d631e40e487aea3271a6425f47afa5820d641d087af269234ac69688dd27e61d8442e943b247e47b48c947af86b20b641d0827d23561ebc6958d2d27d94b061d0870906b234ac696946925821d8442e948ba47e403c5c4546d8cee037a960c86b11ba4b049f68ad90cea037aa34cd2d1a560b6413e91ab0f5e4fb643588dd1ab64e6a80fc85d201d31e60438c79203e0724552501f8742021c80f8bfd228a2d4496bc8dd23571d8442e8c1ea03f0e84043870917fe237434e876110c606b408784611e6931e6043836103922ffc552870917fa34fc8a2876110ba2d4460fc1ad203e1be23d2d2fd01ae51a20f5c1eb010e51ac3d28bd718120ecc7ea87c90f962d743b1885f035606b437b86f905fe02e42f587bd04de0aaa3d2c08728d64adc3c382d9010e51ac3d2821525fa3c2406b926b28d237643e4808b076a30ba3d2cbb107661f243e587bd0ec609bc756931a8f0f021ca358be1172e0ecc10a87cb25fa3c243b180d724d646ac0d641eb91a651b40f581c91a5634b40438bd7174a1e1c5588c270cee403c79e885d0d263f848e28591183d07ae0e488d328da0ee404381eb27161e9410a92fd1e124b5c3098c788f4b34ac69693f50f4a3cf433e93eca2f3367c3b047a58e1a021c33686db0f4a42ec1379178a717021c5cb9467154907ae38481eb2916085497e8f09271649e2a45ca9717a251be8d891de83d72e5c5528bff01c207aaa36c087039251b45eb8ba50f0e0d9c613546d810e0d641b08b97154a2ffc384946691a7234ca369445010e51baa36c8d3010e2bfc583948b28da) (q (ReplayFast.packedGroup 6 0x36c0ec94730e122e24a3a901e83b32e1c0438b512692275206dd20d2326029c06d8a85124e24ac0438b512636143c9cb85cf0e121dd443a86eb0d32355c9b840db814e464c0ec40a7a326029c085928c814f464c90682970216029c0e9923f0ed621a404380db07420af4a42915b06f651141d0876111ba31e28adc087247e1dac43491b729090af61d0923f0ec21c24a22837b270646d491f876b10d2030446a88d9057a47b456542bd8b9e1bac376866d0cbe1a1c8ad8dbe81b748fc3b0886b018251eca0582d9271a036c54b85cf0e12143c37586ed0d3219b43828dbf0c1217ac32740a7857a4c3496583a1247e1d848a280a6a47b0e246ae4297a47e1d847f09193241a4d2414b8ab9252e035c0708bb10c4648f214bd193247e1d849a4876b10d21d9c3cc874d10d63f840608087073e0a5c9f4947d201e51d456c547da8ea2a92a39c2250c460fda9f4d23f22ae51ea14bd20d073e464c2e78709052e0ef41bc93e924c7498c6ae53e9952e143c0dc816106a21a64382860908c219529a4c2bd26924b2c98fc3a528e9464e0e4920d23264fa2960c27105761e8c10982d719c1464e0439473263e464c960933ea63f021c98f947397c250f67ea8b50a63f4c7ca1e947316ba0d5c5b45473a47e1d8c3e583b5267a3024a3e8bb0a87b4c7ca3987cb076e50f4a3f933d176151fe13883af26ce0b64604531f8b9e4c7ca39c76310be48fc0d681ed0df22deca29c0b9277d50261758d5ca63f1f2ca04931f287b0ed45b45409876a5022a16c85f0dee19b4376540996d22ec491f87610f3605fc1d3932f84e24d9c16b932f19c14fa60e493e88bcf11d423982f0858b0b142f353e9a7924c349d5c3b50f961d8c42f81ab0dee0c1495b51a38c26142c8d150ff8ec21d9c3de879921fd4c7e112923f0ece1e64060826504d6079c0428293023209bc06b8cf4a46f011c91b50ff86e60bd4149429784e20a4c87f82968f0f02fc0a28786a15f1aa48578d5a8e5705140a4872aa1ff17ac0f3865721fe09b2906c10b241a4c7c0e9520d83d62b9c91f87630f961d9c3cc87610182021c57f81c916264b945798271075e4834149531f801a07ac9d58ae7263e2b9c91f87611fc20e7c1de837906f64fa4a1e8a73073e4b1a9f4ca7315ce2bcc9a8827128594eae0e493a994e60e641cf83bd287629cc0438aff15e64ee41998b310ede1c2442f900f166500360e4800ca71708bc165531d84fa4054967c2a7009a470e2b8820e87830bb412ac6810ac5003612a800d03d60e7c1e09349279251d43b092cf13ab21748f68761010e4514a3981ab035a1bdc37c8b7b01720c1c2f59443108a3b3a1e0c00d04fa27541dd825503d60e7c043870d263a4e2c55287af107e4ea41e086f910ce1cc40d581ad03da050c05c8acb202a0a942808605041e0f6c0238c7d033e0e54217834308a2470c81353a98f5e1d2c0438aa504fa17aca309015054e02e402681ad041e1dac2b8857d10d247b45658501092a1ba427b84f9085a0d2422893e905954e2e1cf943aa63b50ec56b501983d238a434b8ee093ab09540f5839f077a0de41cc8f4103d64d247519472909b0e2c4ea425583d600349c5808728fe1c249d5825501162134a048e278ec21dac7f088692911213604280d70222514c79a86970c964ea212ac1eb001a4e2ca3f93ab0e120e7c6ec819d033639fc12a838927064f2c4268fcb0ede40647134255810e42e41098255247e4c745a842558ece1dac3c5886904aa096437b86d3060e2ffa9d5c7090776021c3d7876f2756522ca4488670e6206b405c8113202a192479a548b81ae044485886431e694eae1dd87af0f1209f41cf80871bb24eac06b8fcb01724054152860129154eae13e90b1059618f410993ab054d522e023820ea9134a5ca42caa5201e2b62a3fc1eb001a4e2c7a0531da47e4c745c494799d46407a9d4cf3704a23b3a9c5c39f010e4e2c1dd8709275250eca3994759fc221ac751838920c551ce043876110ba48fc0d586f7060a2d42a1dc27d0f5e21bc3b79062a7532a941b38ad8a7170e7c1de837b07324e2c04593a9281348fc5b953a981161d847f0922d01ae4a5c561538ba7064e2c0d58305245a035c426876f10be50ec37d538b8ec23f849e5884da52e21347e55383810e2d44552923f236f1d848dacfe1258d455e3b0876b1fc221a480793929d3b403c80d91ce89cb1d842728fe101b24a5a3fcc6b5030e127489484c0815f24fc4a18a97179e02bc28780bf01763a74272c7610ed621ac7518869241e0b5c37c86f70c1e182c3de85f10ce246d2006c1c900190a6677182a8801b0a6400682bd16864ea42f98bce801b07ac1cf839905324e2c272800c85f309bc17c44e589ca34ac69685df035606b40f680b90f820ccc56b939b276221bc42f86f90dee17ac17f82ab04de1e8a3e0c76f0eea217c37c86f70bd60bfc155826f06e9177e3b08fe106661f0456b44e58bc2139405c85de8bc32b5c30987c1035607b41828acb0dee217443591e927621bfc2818ad10d3217823e0c6130ec21dac435886923d24ec437f91ed0a062b4434c8acb0bc3061c87545df8bc206ac18286f728122172272d383035900360f5829927160e7c1cc83bd152e2f3c4a1893f064a1c3428791b71a5634b400680b9017e02ec2f081ab03da05145e185911792) (ReplayFast.packedGroup 6 0x4fb41c585628bbf11c4280810501fe413c7f7904d0db60f6c9a644e5a8762ac20b3c3a1073209f40438225052e33d48138aa511aa236410b8acb2046140408280ff195a413c3408473093102be0b380af26a229cc94b8fe10f9213941da8b1289cb029c1cc8a7326a24a5c3b7885f15e6021c57f93b9201e2cc45998709275251c210dc50b1c6902be0b380a7015e021c10d8b9717a22a5c80782170a1e21745e18fe110d606e48e7908902c22f2434c89c88437042c272928d043513960438aa517fe038419994670ede389c42f81ad23521be405c93bf17e5086e10d8ab9188a0be69d3833284370e6417c84e506661dbc3b1821a89cb021ca4288670e62085c0d6872315950be61cc80870e1a455c72081ad03564ff405c87c106664e4ca42835b128a2172057c16702164a34057421b835a06ac05c87c0815f059c0538087015e2f845528b9707320ccca33876f282e1d8c0d680b919a102be0b380a705f22ec40578a9727ea085c28a8bc308e2367c3b0885d27dd02be0b38a970a1e029c1cc8943127e1b1c1458325073e505c0578bcf042e13945e181ad035602e405d80bf028a361c3e092970372037439587271a5a20043c2859109be086c2528f0910863cca17cc10b0bbe074c1cc82f90b9e1c243c342f9a7fa085c16c85e1035a06ac05c8d870f820ccc85e886f10be0be43d150bd95ae184c5658d5b23d21bfc56885030d324e6c23884bb0de235141f686288bc31d843b58fe110d61ef443483331ab609bc37b86f911aa236456b8acb15a219b42f586130a0214542388fef05561bfc0658699097e12ec03f904e8bbf042c0e98399073e505c2ef8217035a06ac05c8d870f820ccc46a88d915ae17843098d2d1e764e6c9c193b1071221bc99882aa82cf07240b38af31626021c57f93e9042e0ed459287cb0ec6217c0d686f90a0202e42f581d912f22cac9d88b30928b0b64986416782ce072438889449ff7195c21f864e928b059c0e48944983f403c7fd92ca928b05bc04383b50f921f2c435876310be25145ff86f70356473c8d4866d02862fdc9cc8bf2928b4f2c0b74277a9063d020b7c08717c23114807821710ba219c61b886b0e62473c0d58c3d028611c42808499092e42f486641678392021c0b78167172e2e945d8835707661f243e5886b0ec6217c6ad81ed17924fbc5e141d983561bdc0a181d882cf05bc0e4816704ee1c4c2e780a7010e0ed43e487cb10d61d8c4a28bd7035a356c301851908c202e45fb8e95086633440c084eb1d02110c25e4945814e1d8c0f6886b0c061eac60c9483035a356c16c851908c202e462e930f0866060434c92188f57140429a81ac86770b641ab87aa84f31d8c0f6427782ce05bc0e482770b9e0ed4a1687ca84ef021c1da87c90f9621ac42f827717fa1bdc309866d269e1bfa13bc3b50f96217c3e4886b04ee0d5c95b4277a4061bdc34c927882cf05bc0e480a70676302438985cf010e2f8410b8c370c06059a10bc1ed204247b20b3c08717c20b644c8898d02ce21bc438876310be1e8ca4187b3035a06ac37c86f704ee09e405f81450ac219b4338821726c21ba20b3c16712890cee19d85cf0f0f180c961433b810e302462186130676356c8f486ff187a140c34c8181219a1bac37390eb08ee173434a433b810e2f8416c8991131a21bc438876310be1e8ca4187b3035a06ac37b827704f21e1c19d49459ab61bfc60f8c3c82e705fc70d416f874e0724053808702e61c4c2e790df02de2e5c4a28bb102fe1e949f4947528e60d42a3ac6990d6a1c042858bc882df05bc389547385d636f23d2c1fd014209b20b7c5cf28e605fc1d38325010e05bc1f283b50f921f2c435885f0f4a1bfa786c69927cd0f961d38be107ca520c786849d0f3a4d2606b934882df1b1c0d88ea51e6e3cec31e864328ea0ed43e487cb10d61d8c42f87030dfe06ac37b850b0b0a04b432c875f02dd51d60438be128ea21bc3b181ad03da02e473e8c36a8eb1c0c37f850b0d32386c22184c1187951ce2e780a70c12502e2308e9487cb2f8461e94830a1638c20b9c0a707ca05ca9f4c86f10ee1f4ea4187d2a7974ed47a043e58b9e05fc1d3860307c9437e0ef81e104c90f9632b83e50c9d435e0ff869487cb10fc70d42c18d6a1baa0b9c3a7064a0724043817f02e62e5c9d58bb082e707240d88087256e3ac49e586131ef2386c06b8443087e3d5c7b1806b08ae435c160879f10e64ec41f290df02e54f2e5fe8c43276b520c99f430b829a0c2a9cbc1fd01a60aa29c1d0f526264e0a9c6c2eb06a1059e3048166a70718a429c93b4a6e321743b081ab05fe1bda9a4c21305814c6e3098f78a61b1a7498752cb86ca0eca91ec35706be2ffa91bc365184d483614787bca36f11cc36251b5a18206fc495519384ca48dc135515b8cbe1af2877c84310ad3f462cd85549c7f3f441da4c7988a217ac32949d58086067a495c0430096067a17bc30105ee38fa15ed29727960deca224297874a089414b877510ea422490786990c1243ba14bc50f252e06e406b816101b748f467a40a7a326029c54280db16ba021c5a882d90a1e4fcc5c08515052e3f844358d3f037242248d981610d3243ac5bd4297810e2d443b0885d035607b437b814316f614040ecc66d1fdd036e8c9810b251a464c0538a85010e2d449068b69073e))) (q (ReplayFast.packedGroup 6 0x497c4fa54db830e4f4aa6cc2390a8a01e411c92170a720b9434792b0a9af0b949e9835104ba411c18d54d5a91e4302a69cf351bbe091c78754d18b8a4152a67c56d0ae20c6aa66c645085a532e2b78e52a15b1a743548c40868342b41a054c9a94a529aa63d4c7099e135456454c7959e131c56a530987364c22a62c079266d530e1e481d3020e529c89494a51bce220495288e2a983146c38854bf847a12eaa5ec3db218152ee0ef81e104d152b60ef94aca0c3142483054b9985a136462054b7819e00aa3f5c2e70fd552d62bb91909de30b9c77854b38d1a0c6a2b1c6850ac50c5e7278497062e1252a58c01300220422a57c15b294d4d6e9ad8650a95b0784131405782ae015aa55c075008e0292a54c0472665529e0df819ea94b055c0a892d0a947081c2b68cd4a94319142e5949f9ca610c2a4ec8e311023f544784f11a93a3c2478882531ba15276a4e8de104923762a4ec24b048e3cdaa38d4711882135461a549b8aaa47fc9d5549982a2055c89f549785ce05440a04e139c263892a4ac07700f24f4a955d01725560e52a49c7c70a3d524692f8a5709b2291aa47d45d286e436c2b9856d0ca14f3e0ef81e5279d523603b806f033d522e33694899b361bdaa42c1fb04c54f3e2a98541279d51fe80591a89fcf14247f3547ba8f630ec2698c32a8fb29941ae8a8ca8f7136426a8c2a95d32b8457184d715d151d6284850515822b2426b8ad4a8e73f849ca5471899e131c61d52ed863a197ca1292eca8d7133c26c8b1aa0c721ac7f0827d074a418aa33c01d0022057aa32c68128c9516e06884631cf93fd67fa91cea8b301f425e545583d23b8285ac463085d42168428597216927263b1885f035a1be405c89c88cf3403c635430b8cf20c2aa1ec22501f20b2aa1dd01b0df150b616c92d4a857060c1178352a05715ac81553a78cee4e9a735ce650dae39aa9d5d051275615529fec57704214fd603e90548a9b0cb42a653ed865a3ac29f2c845042215dc21653cba8d62c1c57f835716254f26011801d02111996803866509f54efe1b1836718894eae10f802702114e6e2bc8694a56f174413251f586060c0474251878402028413150ff8cce0bc2857c1e9162540662b9869487cb0c0477042f782f250220f5cff51ab506be345915082df05ac85740a7a1fe0bdc0d7400d810e40640068bfd014e021c552808727722e5c287895f12b625d45f08fe7076a037406c87c90f963f84435876310be06e4844920f035a06ac37b86f9025a1964305860f017e17c48fa40a7810e00340d0939b0392029c97281ea814f2f841da87cb10be1bdc3b181ab0f9221ac5fe8b97276235445fb8591090e2fca006c00d0216074c9cd81eb25ca4e6c0b780a703d505be00693ab1885029e053800d010e05fc95b918706c6184c1f2816ea05b0fb42605019810e4064816943ca753082c34b8845288540b680c902d014d406680c93c8a74f19d45f95019a736021c053800d16d2516480c400d814e00349cdc23f014d4e4e15c8f16a707014415253618a2a367a2c9c58f0b261bfa9a8d3310d294d361f78082a61f1ab4987534988ee13ea998c6ad08ee12ea98cc6ad0d6247ca987c6b124b54c3623c8141071a13ea843c5a5210d4afe11292bea5ab09c43d1523d8a7215dca0d52378cfa3e7a0e0c3a5044a143c6ae81c1069d0bf63cb87a305fa0a5290cc76f0ee61e8c3cf82d727ca0aea901cf530d291f3616c83af0f9a0cf24c9c1fd132546ae21f8432a2af4c640d5511183fe099285ec5cf04d50c2e18581eca0a3009400f81088bcf179c1ca437386e60b5ca1582ba9c6b05fc1a94e27a6920d4a668c399077927262f582a89327034c15241678f5e1f2a057c66908f20bc2055c357075d029e05580af014e042c0b381d314e625d61d083992875059e05580af0392021c57f8217164a2c4c9f492e5160e0d5c6ad83af16561f2c3b1885f27dd02ae0b380ab20d9236646c8be1247a2f5a46cc8d9247a48da46ccc4506b63022400c2ed069d0c2616c83088f8313a42264787844a1c8e1d290268aa311ec33540ab815e029c13e9051015513969f48702815702ac05780a702ce041c13e8cf50e260ea474087c10d7e1c8a055c0af014e25d40b380ab075209f4400899303fa4b943c382cb0452097446c855120de13924c9c0a7015e02ac400897506fe0ea40d0827d05521e1c16582270a3234dc0cd8e8102ee065c4218449083a108402b9454900325d41bf880092eb0ea408392529003041c40048d98e263a0436286ea900309f41d482cb044e068428c8d371d0205dc42180cb01a600ac2248423200d1f060438bd727963022391d45b1efd02ae05380af02ce021c97287c10e46029c057827d054a07f40ff81df202a0ea40d0878720a60b2c1e685e101551e1e08380ae8e47029c057816725ca4ebc05783a90342029c04387130f0e1c8c3e0c961132625d43d7835722e11e1e6a890168e4702bc053827d01a6032c27245e18dde0bbc1ca44e5875234dc08382cb044e44420b3c0af014e07240b3839909ca51122efcfe110d6418a272c3990742021c38684e50172180c80a44e5a8764b54a4241a79baa069a0b3c3990742021c0b3943b1549059e1d08399288a059c272902307320e84a1d91ab042e235446c886b1596356c56885df216232b437786ad0d02) (q (ReplayFast.packedGroup 6 0x10b4219804f249a186c30f819f0352087c3b48e52a4c720841cd863d041a188c87d83c922523c44931815702b6054459183ef215200ac06582aaa4c70f241cd820d0c36187c0cf81a9293e01fc70c93091de25094854802b0aaa0694947525fa1de3a544105181873608347e381a8a1df20841cd8057004e146c31f864508961f0410683c90b36074c38494a323b64a542eb86ef26ae521439e842c904311844104ae989e2113a410c0570a36526c574851b004e015c877863d0c36187c311863f02b6067c38883970772087c7788185030e41541358501253210cc9ff9180843f386442b90ab0932125c346868510420f1c10f909f0aaa20640148194a1df056c0cf844b0f82387c03f84990d161c441cb83b921de457425c807f108609ac40c9262a1df112c8ae883495d3015c28d949b15d1386603f83f295d3530c30f86230c8618f4304946b00ae009c28d81d3072e0ee49e7929921de145422483c907de512c70c928f21fa45bc11c8f1124be2ba42838d64a89710c48b6826d04723c44419925ea1df18f432192990c3e188c01390ef28963864947801b21fa45bc11c94c19e222c8a00dc01b00220352877c43321de5302a61c46129852ba691f8ae8a98751ac013844b22ba210ca60cf1104d62c8aa57c5a90aa952765ab93f316cd523e55b9475898e2ad2a35c057004e146c325863f0c8a1f040e983970e1225e4a4794cca52b079494a52dfa2ba0fca94ac38905d24b7a725c0570111220e14385e883530e6c1068cd5063a081c72540578352190c31f8519004e015c4418e55252a1122441c0270352190c28c8449035218fc01386230c3e220c87d818f1e22015c1cd863d041a0f247e38cd5040e43f49698b22a86323d426988f896472c8c58c84c716352c8e26984cd16454eae34482070afd476e2aa828123b54a5625c92609a1b14e41f94883804e220c31e85190c921132441c46111052496686851e9107015c44185cf04d614640139161124a112270dc5070e01220e230888282e70e9c0b9488380ae1c2401392950ca24584304861f031e3c44a4e88831f8e146437484490972386c1c08377236a393c21880b9063a050c28381a70e054a5628c863f089946d61c083770635063e8ec8239074e063c70d4e4b85d243f2492d04b0eba210a0decfd516ed06a60138f76816b141c7264027804e18f4311861f0c3602d41cd81a9037a392c66a820727560ba48a841bda95e06a6013863d0c86188c30f861b016a06f4384839b088a110c1dc81c9266e01dca4a892519aa0aa4984943101720c640a184c128ea531c0d492470ec124961cd820722da4eac216843109de0a6c94741bda982009c31f80b521f639c4788863d07360834304851b03a603f408188831f8e529497f81bc9107220c47b82c588aa0f7a106c1df124902d605a80270c36187c31186430c7a146c1068709295e074a106c2c50a361c441cb83b903924a647ef83d90419392e3468685275506f699d831c816b146c05a870903a602d438480270c8618fc31e929504da39c48da94a71e2210c40ab8151293a0f1c96840b5804e0b14222861b0c3e110c31186430c7e18f430480d729820e5c1dc805725e64a64219928f09d613b49d580b522de39d480e8f11097651aca638b0b037a2cba106d28f2755015e0e494c0804f118410680270736146c388805704fa392c1d082cd0c06530c74a4057804e180c02b51af80f2537202bc02700ae46bc1cd933702b65232a5ec4f3088d009e2308026a9371c240e9535b83c2526218bc3772561083638491af011102d617294950212069405a8394804f46bc02b851b297a009c0e983970772056c08286510bd600240cf85010bfe17e4106831705ce4ffa18bc31d06321a149ad84f109e60c5c1ca82c304d54d6e9408447293616a41f6826b24c74d6c0ca420d85ca498c18c91811c9e10ba013c51b00ae52f48d781d3072e0ee40ad905129624f2432885eb0012067ca468109004e02d4947925b27fe08341ca826b0a5f13cc29753ff871a0b949ff54bd80ae19142808979297a3f7a9adc01505ce055410651afa95e015a3f5c4750fd5158e17485629cb706848d740579cb61c2428d81d31cb6015c28c846125023a54370864519aa077ca644e5b80ae530423086031d2a0e6c1dc8e5b29464d6c13e902729870a9c2ce81fb0bad4d6e2308e950c0652c499b94cd00f639da72dc4611d2a0e6c28c810701fa040c0df9281088e396c0fd85cb04c6535c8254e5b9d2a166c301839b26b6175ca47933b1cb5527e1cd820525fe4c2418c492583c60a9a02bc46100ae1c2449286450bd6022428c9281088e146ca6481df2976530a492c651252a1724370831f124a055ca4f5295a2da4a5421854a1a2da10c2a4cc3c90b52210c9698554a56745b421745478b8617243708645256207941c492de80af146c2a38711072e072423083b929aa015ca5092b30ca2436e2f5800880af08049ab935d00ae15e486d52b3a95a1184a50865104d6478c1618e8f251e0f24a714ef188f23bc22a3c51b0e220e5c23083b903925354a6f85eb0c8a17fc00480d70a8e2ba492f94e11f99151e9e78e611e2201e4a6c82c3251e0e5434782e525661fec2a38e8f293253968b6831ea9c716a492d54e188aa4a9457054df88c210cc9ad8e76a9bb485c71d913ca4bf) (ReplayFast.packedGroup 6 0x37be7c283f5081a14047ef8f891bde049c21a4e89962a1b7c36e83631f3e1b7c2b585710ade173458a83631d112c562b786df0ae217242b585cd06e22c548cb948f16120d5c744cf8728d63a22a47c5cd0dbe15c42b786b526f60c0c7c39437880a3a261fa840d1d114dee2b785711dea3bec20690dd1b9d465e2e685c906e22c5434c936906ae2c2435a8b2d0a16465c37b4ded8b9217341b88ded162a2c9c33e937b16120d5c9b4537b8d6a13245964ded8dbe17241b88ded1872134c6558c429bdb1b7c36e85c90ade0dc42b885cd1bda0d8c20283f5081a3a249b4c6df0dba3e7a744cdf11f223bbc7c5830700ea3a249abc0452567118c0524ded9bda30e41b18f869bdb19f47c284c906c60d6461f86b5181537ae1bb83790972210c1a64dcd9bd60fd46f647578a12147c3ab90889b97372c1fa8dcc86e307341b886df0b924acc9bd84d3286d0dc636f86dd0ae217242b5856f06e24acc9bd948f26ae4da4339867d17d94d5e0949356a6d31b7c36e85710b9215bc1b892b326f6523c3398bed03a24da42638c531f3e1ad41ac8c12a91f4a042418e091e0e09347cf537ba56615bc2b585c90dba1b7c0e6937aa5034a046fc537ba6f6126c0a181d126d206ac3b1880f28d651ce283851ea8d711447ef5179a2f206aaa25d44b1b9e09046f8544ba7c637e442183f51bfd4dee34c81d126f64da2a1bc1d126d150c628891c6a7ff13c4295537b989a295422a92c8a307460c7e25369801a297a9abc12508614ace36f856b25663dca0fcc041048207e4797934b8efa120c82e83d6a5671b7c2e485710ad6073486892b283f307e412083031e5d4c2677d8f2304823e2a96fc19d1c11205640a84e0a23f447c24d52b38be6074495992df1406116434c92c8a5bf17cc959869908a64b262838924a567003450452838a02125283fc04109060c0c83f52819dea09347c3525d9daa3ea47e0924b0082120c83fd07f07ad492e76a8fc106063e42909c07304713cb67cc8f0104823cb28d6c84323031ad43fd515f8906457a1b8c6df19561b7c36e85710b9215ac2b785cd075a1b1c8c083710be6484c8d684d315c207249058a6d13e64ee422c8d1115dd46b636383ad06e217cc90991ad21a30e64868524787060ef28d6cae115c6133428091ad15c9484e0068ae713ee482e06882a8a3031b742e4856f0b9a2c7c8c08b30a41301048b29039a0720f5a8c0c4d3099a2c9c8c08b2c86e33f147cc8f011f5a0c0c020837122c9460e2418faca30314048d64efb9df60fd477a4321873607ec190517d8356441c0dc515185ca454268cc2e9195a34628b7c5f325593fd61b28ff48f8b09c43e291e8a26b01e48c150e3a5be112a11bc237046a14e48be409380c2024a7e3c03321c53d7636d8f5c9e1703fc925455185de1542779c62526d133661c780090bd60df41554b23a3fe3362073c06301cd22e6287924690af028492e45e180fe484a222c1a30bc1033e18d80278fee0c6200ac0150c7a009c233885701ea03c40678f0b088a0f1c7794445873608349059180819f009c23380150c7e215c07880f50c7a033c135826d1cea4d5c72892c881ef061c89a40cf804e005431f8857088a03c407a80f71ce23c2c7888e8f164650c47788fc7019e02e401581ad079645e445c4fc7804e005431f88571ce23c447858e8f08ce03c407a861b0c3e18f459192d31de250c421883c70aaa0f740154857802a186c31f863d004e119c28d81cd1f8e52ec135916f04da0804388949910ae42ac6728e5308593f1e01384671f8e03440954fc7802a009c233812b1e16482431f8e8f01923f1c7888b230a2a3bc4224928307de50c40154fc79e16009c00a84670256188c05c861f0c7e18240f0823925e200840cf8fc702861ba434c8507034e1bf2904c019002e3f1ca1b4e8f82b64dea554c1cd0e210c5e1bb8350802b3c2c0138467036e00542e794bb217a47ec100831701ea03c408f8e8f26ae2aa2747c02b1ca20f247474aa981f2412c64e8e771caa047c95945479ab62aa218bd34b089506de23380d10c0610c4154945b22d90056785802708ce06dc32285c30b921b7c370920901ee03e407a82390a8e0c5c00a45478b86009c2e4864508ce145496992810a8e0dec1be837f0bd216442aa80171ca64b2608f8430802b20d400a8e7725925332904c7c11c3e04ac2168ce5019e394a0dbc02708ce3c2c384865127fe03c407a80f901ee047c0db8f1124121fe49848b22a413009c2f58f0b0e12119c904851525a64a0422383ed24b64ab44785209804e03d407b801524124de459141b781ae17ac7349129242e1ba472a8e8f088e1fe433687f70a06067c0b086f310ba21a47f08733036e0ed4a4753ff804e119c785844b0f82387c8ae934b19ca53029e7c9af1342131c4ce535782a205e40cf534ba2ba210a984c15b0d1649849bc849b02f2394218bc2e5062e20624d7c4cd09a626ba00ac01502ae4d2a964cced088d4a568a581ac9e17146c7858710a4c751cc94b4ef182a23bc292fcddf04863c3a877c86b24013c2e0e680269c97376c78582471e6120863b181ad01720e6c96482aa8ed32e749f98bae843f210c22541a9a95a175a013c461004d015e28a84bc804f43bc4108057004e392c1dc925f0c7a498c42b8449085a14540d4815b0fee45b466a41a98c7a)))) (q (q (ReplayFast.packedGroup 6 0x4632110c039078e07bc07686dd0b321b7c1bf86ef0de236dc6d2855508260fec0ef81e12852326c6ca8d071a52437425c83030d6a33cc196894a80730f1c07685990dbe107c01c843b0a9a08841c3837f0dde0e443788cb1087215546d981df03c210741568d071a520b546d7829105722422110c6df1a9e0882360c0530092067a110c0390d821cf411046c180721f6425c90d88a9b107c36f8e28844310dc25c80ed0dba1664729841d083612447f78835003e10e41104039883e1b7c71481f90dbe1b0478b8dcf03f2098436f854d00723b822a6cdcf03f21b7c36e81ef047e37ac7be86c70a9a46326f5c1f904c238526e7c4b50dbe373a360c25f1bd507e636f81f90d82014c02492671bd737a46e7c4011ead1e363c6840108263eca3c6ce0307f637fa099c1331f6610147d246c18dbe1b048d686648d8307e43c68047005a1b7c36086648f7f0c041818e8c8ccb19947ab46c183de1b7436f86c709723df478b8ee11d620cb4360478d8dbe0efe25a840d1e9507e61df84b5082607e2396c4611ec512d636f8de8877f1b7c1df84b50ccb0fd47a5413387c20fec09944b58dbe12d47ab81251d3512d636f8f571d3603b41df81210b32175423390dd096a490431d8430877f03b436e8e530a020efc33290dd033a3fba360c2412319199636f8f568ad323b4478835711d114ee7ab8d4f1aa21f62299c2411e2d0efe1fd81f8844314043bf8fef09e213dc23986650bd20e241c1834d0d8907e60fc86df1ec507e6076859908c217520f7c6df1e8104ce7d483f51f6503b6076856f0ad615c436e86df03de1edc3bd81f91f323c047d681331f8907e62e680330dbe1b742ab85710ade0dc407681ef0f6e1dec1108f4b080a07e2110cefb1e960fd40208f8b22ca3eea0f7c1ef01da0dc42b785710aae1b7436f8efb1e960fd40208f8b1f764d2c8b241f99dc201040fa81f71c52049c92541ef8b32173401990dd0d6a4f0c25c80ed0ae21b7436f86c71e2e3ac47a08ee11efa0cb4181836c836719fc2998220826701048b2403381da0dc40f785cd0ade15ac2b885570dba1b7c0198e07081a3eb2019c6c7026610042068f871f4a3ebc77a84b900663ad48c68325065a1fec79041338be6373c7048df909061b04020903881db0dc42e6856f0ae2166436f80ed02664a0420683f52896373c35a824127c637fc0409078826715bc36f8f4b03de04cc2f980ed06e217342b785710aae1b742cc86df080a0fd492e81b30d6a4f0c98481f91d9a12e4093843b087214ec7108e451d3e01a4781803b065a0ae42c783d72026088a0d9c3f50aae43749bd907f1f7504ce1b885cd0ade15ac2b885990dbe3eb479683f500e641e47db86b521b903b61b8856f0dbe3e1c2068df106e21b7c36e856b0ade3e1c1fa8405077e07bc2e685710aae37b47c88f8b1dde3e6421d84b921ba049c0eb80410bda17cc7328eb308721ad471583d700c602a47cd87fb0fae1c6478e87430f7e04cc09882b901da1e340d9453b9dea120c783437183de0dc42e6856f0ad617242b885570dba166436f8def0a763a242b48afb1bd60d745e945699d121b7c2cc86dd0ae217242b5856f0b9a0dc40f78def0a76155c34c856906c63e1c7cf8f991dde0efc33885ed03ae47ac39687c90fae21ac7f9860f0dfd15a658283571f0e3e6477785f30ad13a2635a81ef0dbe166436e85710b9215ac2b785cd06e237bc29d86991d122c545f44e898d6a1b7c2cc86dd0ae217242b5856f0b9a0dc40f78def0a761a64596849b162a3124707c67d291114ee29e869917b6383c29d8ab3211221bc3b1885f23da447c615453b8a7605fc69b8bab0c524c6a707cb0d17b6300c1ac8ded1856140424a84710d8937be5ec93791856460c2f98cd516c537ae7c38f991dde17cc020927097b30c7c596c14326512c562858673a44a0ed20f7c3710b9a17242b886dd0d3207bc18f8143162a19cc58f8c3106ba304c35a8def18a519ce36f86dd0ae217242b785cd03de2c545ec86732502383c59684c91bd5383e35a8b091bf210047d284b90ff63ad41968f2097b32f6436e857103de0c7c36f840d09064b7a5ecc1ef0b9a17242b883f517b237ae9bc8b2697b315c42e4837103de2c54707835d17b24de460d4bd98dbe1b742b881ef0d6a0b9418d8deb1ead2c565ec8b149c1f4de461c4b158dbe1b742b785c9162a31346f6d3b31f3d2f660f786dd0ae20c7c36f856f0b9a055c7c3840507ea10347c88f8b1be2118c74d4b158ae24de40f7c6dd0b9215bc2e6837103de2f8c5808b151bda126c0a1869906ba2f6435a8bf91bdf142c3808e0f10dd37b62b78b150b9207bc5f686df0ad617347c3840507ea10347c88f8b1be2049ca214b158b9217340f78b0106e22f8c36f856f17ea37b49d98bf5162a2fb26f6c5c903de2fb42e68b0106e22f8c9b48b1586ba2f6435a84c917f107be36f86dd0ae217242b5856f0b9a0dc458a8b1f18620d8c0f79237189907be1b18f9f08fe0d8c7c2946b1dde07bc87687db207637b434c86c72592136a6f6c49b028637b4282903f035537b6363915e962b1b7c36e85710b9215ac2b785cd06e237b458a8e891bde1b7c2b8856f0b9a3e14a1b86df0b920dc41ac830318161ad49bd4f859f0e0c0c77a4def893637bc1ac8c0b0d6a3e140ce92809f0b126c206819d2895) (q (ReplayFast.packedGroup 6 0xfd46c24cf39ada0fec6b8458599e6161402e94ab08c6349c1f54cf3882e0faa2c2c585190a0194647841119160174649ce4f07220dfc20e841f0555161620583eb9a7a01960ef857119dd0176032805d04ba0fac6d985a919e21614205840d191d161664284171ae90fae1f58d3519261614679805d04ba08fc0ef881d0aee15ec69e8db51a8236c469c4db5806a1b566968d490daa16fc88a88269b6318b46d2c4391a89326e21c8db0992734c41f5805d03be324a2c2ccf300ba097411f81df0b0a326c6d985a9103a33c42ab8d3d0c6616ec41390431b4a34c26d9c3eb1a69369601a9034992715f46494c9b993615dc6a04c9b87d601740ef8c939a6a207637886ef079252ba2c2c3eb00ba097437886ef03be1604678881d0b0a36246d383c90aee15522c2c58119e220742c283eb0de20e4c27984ed03be34d46a68d41079215dc843481d88a213b42f5842c87d701941f58c7e8807128c83843eb80ba097469e805d047e1bc4377858708060fac1e3857d213e34b464986d921e616fc39c8d41083a34e239cc6311a890fae6d28d311a92157401a8061047e1bbc2bd83eb103a1ce436390430d1e11fc64d4daf8dde169c1a586c49b4b100c2c38061047e369481e8d549b4b08fc0494da38dde169c35d4d4f8dde399a692c4111915347e3698d7a9937157420791088f0b10e46bc405d80ca09ac6798d2d09e60e1c1c684f703be15c4677805d0b8e17142cc834f0f0a12ec1bf838712d60ef464d8d1f181e1a6c6dc4d1f86be42b46dc4c9b982a31543548db892d71c343f4c1d10e1d1e160ef857119de100469a43f99936365202ec1df0ae233bc6798d2d00ba019437886ef19e215541fc8d6d006a1b3c11f86ef0f0a347c36f8d948f0b345c6c890a70f0a1cec84743f989e60e1c1c684f70fd20fe4692834f1a9a25ac35484bb134134963f483f909da13dc69286df0dba12544ce84831b6d34963778d1f8d76061c35e47e9847e1bbc68985950fd235f468f86bb0d7a127c19286cf220643e41e84d1f8dbe36023f4cd13047e429c3c287e9218933ce0328c7e99df1bc437783c91fa1324e20180612235204e1e490868b73166c13544ad8b4233c467944938872324a1f5c40f21c9025e2ac862d0b7101761c68387069a019411f84f309ee077c13585710926353c2c085c70b8a165c2cd84c500ba325c6b38d2519de204c6c8405d80ba0e1c1c6834d1a5a34d41c88387059a025c6698d1f066212b45d486131841025e04b87850fd20fac66b4ba997521a6c5d14c9b9b020fe464d4d4f83be0e341c3834d00ca09ac2b884930de21bbc678855507921b3c27984f7079213141c68387069a25ac4d08d058d52359c692832d19dd1b3e3678c85080235b2367c3f5081a321a249c6f10dde13cc2cc86c524b21552032c0650d9e124c68285a519e234a62058d309a0b0ffc69a4c2387fe3562249c19b0d9e019412d8261047e341427984f7098a32641c68387069a32a41ff916d1ab2345c6718d9119620cb425387831846331424986e89a0b096c0cd86cf00ca011c11f81df1a0a349e2088d389a0f102c2088d709a0b01d427984f7097e0fcc2c083c907220e3421d819d028200ac837841f081635f466f8d131aaa330c253878299e710e46b84cb18d9a1b646b34ca987fe102c6b647e5883a36b2367c2611a79019613080651a7908760cd8ce680cb33cc12d8261047e3fdc1c3838d1a1634b42c4886d19ae1f941a78d4d065e025c881821d00ca34d46548d2d1a9a1b3c0238cb11a6215f42618443182a35143098e551826502c1084cb18ea2066465e47e59a5a1f94413904320d61bc41c984f309da077c8518d35079216948438cf10aee15ec6988d41196235223f2c1df0fc933ce12d8261047e077c4128d3d1a1634b43f2ccf31a9a16243f28d490de2427436c8d310b7e43cc4048d410b3e10746a286311a7133ce2c486cf0b7e16f4879855d1a8234c4678841d1a7244943188d350b423512678c6f10dde077c1e3857d0aa932c62b083cf89060f3a64cc5870b12345a3dbcd8b083a36122adc55d0ab635ea3dac073008e096c052478d8e125112133c5970b46099a1f5c06b095a0faa39ec5970c7e175239ac61307bd1ca622c866581c214c22b3c46b0c06194a2a6c5091c9914ee2f98c808a63142439a44b58a1232021b8c5d906e216642ea43bf8f9608863b1885f03f31c7c37b403986be0eba016c1ef0dba1b7c0fc823f005a00e4110826104be3c847978ecd0aca120c90442218dbe00b41df40398dbe00b47a586df005a00e425c866480731b7c0fc840d044200e41308de884431b7c36e8f7c80731b1c36f81ef03f2120c11f8e15060606cc758402d83f21b7c01c8221005a3d8c1fd8531097212d2298c78d04be3c8a25ac4b504be349c3ec44b58826375c86c873c805b00e40fc823f03de03b436e86df005a1e3402482611ca612d49258fc108fe1b1c0d9819b1d7512d601c86df005a1e341fd853a805b088401c81f90dba1b7c2a6802d096a368c682841304c2326225ac6df007212d42098f62896b08843ec84b483670cb41b687b503663fdc298454d9f8236d420987d91c1100b60f786df0072088425c854d065a07e411f80ed0d8e0c0c2b3802d1ca611fc1b681b38f6e1ed43948ff70365153675d8cf108261f646e3402d805a) (ReplayFast.packedGroup 6 0x35320bac451000615f402f84c3297a000c2be805f098633c42cf800500a2019669a8d2d1a1608746a6400587d601940018cf100ba3b8c727805122da34d40ad847f05e60dfc279838d09ee0c743458d3d0b32176425d8603000a358466486d102e9017e63f83cf000633c402f85a91a69017e1e7805f07d634d202fc3cf1a6a000c678857d078e0144378839309e613b40ef90870b421ce46968d0b00be207c6a643cf87c211443788003078e1bbc2be806b18fe0f3c032800319e2160402e80511a8232fc64f802f07f21a7c84943f98b2e351468a9288879f019402e81131a8232fc64f406580ca31fc02e80031c9e17ac1c8837f055611441e783f9000633c402e8ee300aa0f1c279838d09ee077c224862700de047405881091ca2529437a8140879f01740018e4f0bd60e441bf82ab079e0fe602e80031c9e0344a5543e7897a1afa10ec249224901962f583e708a2000c678821d00ca1684328421d80061144678821d000611442be83c70dde077c87e865087cf02140018cf107f20fac256849307cd12b63178d3d0b2e3512249c597079d0fe604285ab0c660f9e028805d1cc22c7a1e7c451297900ee31791228007000c22883f8806b066c0a040038076019469e8003079e00d46b684ad1af100d61e783f9006a00ec2ad8492806b00d401dc0031a6900d61e483cf07f200ec02886f10dde077c1f385810aaa15ec01a44038da61b646b140358b56021473080351b621b521f3c5ab010a398401d855900a20f9c82188271b6216ea1f3c3c90de21bbc0ef8d450b4240c42aa857b1a910f3e1fc803b0ab216ac028862d0b060f3c1f38d3118fe34b473080350aba16ec821882b0e7616dc3ea908f1a9201740ef857b22e6100a2aec5830c5a17742ac805100ba209c41b85bb21e2094c687912722510f9e1e7803b000635b464380350b0618b40288d5904a60f9c87443cf80761564001805100ba156c6b68d590db221fc41390430faa33148b983cf1b1d156e02e855a8807207465c403b800634d40328d3d087201741c883870076100c02e8d0b049631fc2adc129295500ee698803b0aba0f2402886f1072613cc27681df1a8a35042c185770b7a421c658403b80a2017441390431a8232fc64f803b1aa514b61c8838708074164894400380060fe210ec597297901ae84f94bc800b369c38d8f708007014402e8003043a161c2969173000a1b1c0358f250ea220948358e431966100c6669057214632e2201c587080501ae296857b0dde01748b9821d0b0e000c1f080510de213cc27b81df198635542ad84bd19be01ac2528e430fc223fc3f38d130aaa0c8c2d39121066235f22adc52d0af601748b981df00a2000c661819b190a01848a0873720d623dc8628d7c8a5b08742c3800300a2017437784ed09ee077c24a855b0b0a347c6bd85bd104a20a483587b91c86337c2968487198606646428aed218a0f441798d7d093e355447b836d0a724102296c4f709da12542964585843a000c049858700a2161424184851ac6325466586d903323c94675882520d6390a2c2c4f709da1254001852d80a2017458c421d8006191c028805d09da13dc6ba821d092a36a42418b18843b191c6ba800300a201748b98c7d198e121458c40058af61b3a001c6471cc2017400191731a6232f4028805d0c8e011c00191730af61b3c7ed82f3043a1f543eb906b0fb61d548998005228508763638d75198e12140cd8ce7094a3b1c296903282eb128c81787248007191c02880031aea36a410e8d5f0dae15942529033033a331a001cd49000605d402885870da616143f1c2491a59161668984831d8d05d6001819b19a6092466d40038006191c37485851a99000e2c3805100ba415c0018e4319ad000e02e85a727860c9434c86d308a201443f187e720860c8c81d8b0900d634c424190ed000605d2584c05d20ae335a0bac4a509b61d5c0ba48f7a0d61bc437788f70aaa169c8518d1295db2c6433e8afa8b0b13dc276849509e60f8434c84bb1a6216146a449f18d923182367c05d0dde45cc63e868e8c8f191c367805d0ae201c4042805107220e1c4f8848f059a345458f861315dd27c63258d508d9f01742b880711a89191e63f812900ba31fca5484f307c201742b88071089d161624186c909463182038c597212d0146038858500a245b436743f980ba13b42178cbf085901461fc89f100ba01440ad91c287f327c402e8b090bb2191c1fc841f00e2161469a840107f6322a1fcc9f100ba2c242ec8647197e01c42c284ed085a192c1fc464780ba13b45768e4f085e191c21a4b0980e2161402e8b091dc61b3a584c4ed09ee34ca576c39106fe32ea4f8c9f100e2161464784011b1127c60388585082e0ffc64340718b0a0174023807123863b8c6cc8ca91b1101c66c2806f09e600842c286f10dde077c6cc80711b1215c46d9855480e33614038858519c601cc68b806f195e0264179805d09e60e1c1c68c991b6a0714124832d069a27c453480e11e3e2bb422785af0c462c226ccc3ff1b3136d62c28c229b33361403784f30b0a366469e8db38b2e113a6cccd8500421bc437781df19e215542b883f51ae9361602e8047014a04a402e8047014a16141c8837f09da13dc6798e4f1dc645b48de8ce50bb2349e6938d8507fe3662693c41107f63622679ccf3080a))) (q (ReplayFast.packedGroup 6 0x1ba46478b0295bf13dc27984bf009225842d580030de20dfc276838d0fee49a418c814115fa308c56f8c8b083e349a56fcadf15ca2b7435489a095fb01d41f980a50a92118c450843292af0e1c1c68d510352066c1a680030b560994035895715da34a44d24aed89e613dc36d83e79a9e0f9a4d2c387071a0d3458284f309ee12fc6828b1a92af0e1c1c681a903360d3400185ab04ca01ac1bf84ed09ee0c6c24a8957160a2bb46b18d21065a33aa4abc003035216ac132806b07220dfc1c38ca91a0e01d40938439054a0b349ab845100060e341bf831b19322c0456e895715d525ae37784ed09ee1a443498579092d255e309872e8ad3363c1818d5889c744bc729421d992e000c63b8c83070e0e3463d834f048245d20d4cd3d09c61bbc6a88957194613b427b81a9043a15bc24a8d49191e31fc6988483081a2f9a10ec6ef0de225ac36f8957070e0e3410e81e10a920d3c2ea870903c234b468a8568843b006437786f112d61b7c4ab8ca309e613dc677855509761674647821d1a2a2bf24b5c019295a26920d4cd510352327c2e5896a993f13dc3778957194613b40d4856f092a17643258d491a72323c6988c7f0906104c5f341a98032000c37886ef0351255e00c80030de21bbc1bf838d0636533c37081a9835233bc2aa859d12ae098c2ec49578b8a255a0d4c5490351324e27b84f3097e0e341c38351192634b2647c0031a5a33e41818d4889c734f46a880030dde0dfc1c3838d0336067418c8c8f008604943a2834d09c6327c64c8ca38dc251da64fc4f709e612fc001838d06fe0c646968387071a0d34649ccd71a9a0cc42538bd4991f000c1bf8d510de20e4427684f7054a324c6474c998006326467d8d01060a32d264cd08b06060c1c6604c938ad626ba647c435086615bc0248e530c9614a468484989917000c67c8c9f0522350263eca9f1663085c55f4b098242438a4dbc59d04be4f0a4d7c6450c0d26962e3913a9343000c68183011999138e36f88fa80c3018420084e2933b14a43884989a1060ec24c1c4171a492586001839106fe0a9421586d492af176431f864b2979247e2cc86ba91ff15e440e48fb8dde501247bc4591c99234600c82ab054e02c483248cd80320e9413e82e51ffe4c2c0d28cd928ba00aca4a938a915f0e241bd8318806717642cc80330ba9228600c80c9296d21fe00c8577079920ee00c8031000d208632f8800903f0da41db434185b20d023f3c50723d11f8e22c87348fc3398c9c98f788eab0e64a224751a73a090c1288f2a848b3b5c6f0824d1e6d03a60748245048238ca3a3c5090bbe417a39cc0f9059d1b561c886d48e4b497c76a42459e12091479b471ba876483a08fc11f000d1c5606b80b902551b5600182a6880f101c7d546d38c120f7a367c35726291a7e1cb83bc8c8f44c41a645e5a4420ef22ddc3a722b116de1cb91e48b5f1c540064585a01647b229fc39f069914960b08fc88a471a2c8c2452184c2083a256d01b23510fe634a86ec87c30b648d943d78a2212f21e9c3a121190f2e1d09026879320ec3a380ea878f100420b840d1f4504ce1fa83ff1bed00661eb801907c20f241e383cb02660f4c29483f51b250f2e1f083c9078e33cc29483f51b2904ce1e483c707960fe409985250a4213ea1f0c3c9078e0f2c1f084510266149c2918cf307a613ea249d1b5103100661e383c90032124c1eb84ad080a3d0a256c3c91e99124e1eb83c707f60fd47a24321880a0fd46fd4021994606aa00cc493003212b44db4019892611441eb83c708c651cc406880f102e3f843b1885f0e6606ac0d686f70df2050c05c866d0bd610d4a2184e9114248fc48f801911f60c844ab8305004214fc08683b7252e26240e488d08a7f0f241e38dcc8043066c92c89ae803311442499473101e1d8c0d680b910be1be42f583c72886118c45083d7047e022c00c802107ae02943b188a1247e247c42f86f90bd61bdc0d5853f07920f1c4108957041e0c1c6e5455d839a1c4a2adc1db03ba1e8a249c3d709a6124a297c3970f19124e10b8463092512b61e383cb209a4c14280945e87c312b4294852507c112b61e38fa91ae235bc1fc4493915e021c4b043f98a46149c80343d78792124c4d283d708a212b443783f91cee1824244c5070e050f5e24989a50792122428f83d70a061424282899d119a26840c091c68913203440788170ec6217c39981ad09121be2256c451078e1d8c42f81ad0df202e4a094493878e0f2c27f83f90a52124c4ce8495260a4132249c4ff07f20fac1f04489891213a424983c911722332249c1c9076a260a244c5eb01720f1c21a43d788fe0f5c9e7880f0a3e140c2849259030223321fcc3c7249a4c9c21743eb8906121498143e1878e35fc6c08521200d0f5e42f8763078e1bdc0d5866d0286121c24d899c879f12241eb41758bc61794168408d821a0232032c065166631bc2d98c5880cb019459885af163901962d885b518ad00162d28808800700140018d3880bf021c4fb405d8d6212ea028cec719b5000e02e8c93000500160018cf1000a1694228859f2979001602f80050b56000c02e8ee300a239540328cb116410196001800519e20194228852f00d71f8c6854065800a000c67880510b42168c032405f80be1144001857d078e1bc437784c300d605d210ecd350946) (q (ReplayFast.packedGroup 6 0xe3427b84bf06a231549f98c14804f38ec1a882348003010403581e1000220742bc80970352100c001838d06fe0c6c2d580270dd22fbc64c84f7108613cc0cb84be804f06a4020806b03c2000440e85790806000c1c6837f063615d4421809709e613dc34c84b9004e2fbc35a904b1a6e188454f8b4b1b3e218c42e80d7286a40045f6402783c220742bc8c8e80030064020809700d607840d485ab00061bc437784f309da13dc04a800119fa161c01e802705e6024c2d385551012155c64c90c9104a41ac72183d1199e066463b409389ee000c27984ed19fa00f437784bb18aa1ba42bc869508fe3844270402780d6000427b800309e613b467e803d0352025402080970b560dfc1c680930d3212ec62a8be9004e1ba2049c01900d6000427b800309e613b467e803d0352025404b81e10de21bbc68185a70aaa155c1f1403d8006127c25184a51a0636bc6674001803206a403580950082025c0f080030de21bbc1bf84f3071a13dc2af80010af21fdc2aa83190b02169c2de84bb104e1dec0498afb17d207dc116803d17a61aa46664093803206a42af806b012a025c37786f103c2010400085790aaa1fdc2d38093043a128c1f1421d9ab20c0466240939342359a000c0190352157c03580950082025c0f082130b56000c37886ef06fe13cc1c684f7063600042ba85550b02169c2de84bb0dd2209462a8b2117de41ac285822d0ad2390c60a84a306810006001838d06fe0c6c0d4855f00d6025404b85ab012635846c58dad0b0e43241818827104a2fbc3bd906b0dd207dc721800119d20fa424f8dae812706a42af806b012a025c04985691932161c8648825105641ac39d8e43043a065c66d421d86063f1c67581991929024e001838d06fe0c6c0d4806b012a025c2d58bef0dd21a6404986d51695024e04b8d510be62fb4383870917d62f6c28386728083025c03581a91aa201040fa855f012a024c6aa8d6d049e161c8648827104a20ac3bd906b0e763d447218fc71986337c0cc8c848127024c69640958dde13cc27b86c7104632c2049c55f0dde13cc27b86d9049e462c10e83d50126363c04a836a87ab157c64390c9012a209a1b5c8271136364436d8822843b093c773819d197907d60018cf88083000c67c8d2d003201ac42185a9012e07840d485ab00061bc4279838709ee1b64127804104da1fec8948b2124ae1ad453686e91b3e1c84a32885d15f647b458c40418352093c03581e1103a155c04b8d31008207d40fb877d20ba41d20fac1a9049e025c03581e1103a07d46988ee710863544179821d033a332a10ec041049e1b6424f8557043a1a4c23f83d50fb6410c81d882709b616fc28d862b0e19087636d84f709e6213a0fac00306fe13b41c684f70cda0c0c8c5831b092a2f9c243819d1985025e0d48d291aa206a403583ff1a6a104404b8da51a71025e0f0881d0aea35042c18411082e34b410e866d0806000c1b5898318ee093c04b88270ef607d420f8c7086d734b410e866d08060dac69c421d83c208746118d63081620742bc8d54843b07841ff841108160f9c10e852d0aba20743db8ca88abb15e42b98d768a5b36743f28d7a87cf102c20883ff03c20f9c40e852d0af2326c6ce452d8f0a341a1f3c0190de21bbc6548d8f1b1a15e484f421d8db20ffc0018583043a32a46c78cff0fee093c662809720e63d4210ec6d90822105c10e81e1103a0dac6ce85791a0d0dae0018391108616a42c185ab070e14b482c823f2836025c41487b9033a0dac1c3838d0a5249fc386436b80060e341bf8319064a08fc1c383e7075a505c1b5896b19310f9e1c3838d24fe267210ec1e1192a0ffc2058c8711fe3212035c1a90b56000c1c8837f071a01ac1f382690aba260c379870b043a105c63b8c95081632143fb841d083e0c646398c9118e20ab4180829115b91c2e20b8c828de7105c63d421d80060e341bf866d063616ac134806b070e105c63b830307fe087464384b9069a31d41968af68abb06a42d5800307ce09a4035837f071a15740d4806b0b56000c1f382690f062c846a88387071a19b436d834f134a2c143798709161a1bdc42e886b0bee356c536818116351bce0d485ab00060f9c134806b071a0e1c6a8878316421b6c1a78b050cda2c7c3798713161a1bdc2fb81cb14d91bce0d48d5106fe1c2c58e8adf20021bcc57085eb0da92b7e283885d10ce21ac3e387030c62147a3c1c7830351255e80d90888f071b6469644e3808643021f3c19b12ae000c0d485ab04ca01ac2718d5106fe0e1c1c6834d07ce1c1c3c18b05134a2c74586869915da386c18d887715f61ccc055478389c635440d4895707ce1c1c1c3838d069a000c2d5826500d60dfc0ce83191a5a342c65e8cd7279613342c4878287cf0e1c1c6834d000616ac132806b09e613dc38883e70a5232c425f89a516162cbc35484111b41255e0d484e30c5635441d687090336072400185ab04ca01ac2798387071a13dc1a683e7196212fc8b18a7727e62c2a1f3c4f309ee0f9a271c1a90b563544001837f070e0e34035826503360d344ab84e3134a2bb42aec31b191e2bea271c049070e0e340cd834d000616ac132806b09e613dc56f8aed09c612f403a80a5039e1572271c38d00920e1c1a686ef09da13dc362853909c52b7e2d5800306fe0e346588adf0636) (ReplayFast.packedGroup 6 0x22dc284928524f62392212c1e303ca0eec1ca81cd165d0c8621289550cea2592089c009202e044c1904c239dba3c4c1218de4935f1b7c1a7453f8a9e15040f081df01d226bc79c4321872e0c841dd88b3184607340ef8885033607a429f888d18e30d647774c23872e0c8445981df03c2073444281e917d337247678bd3848e3b02591cecf1bb2090c78448b3839a222a212c6770cfa26fa190c42506420e5c2a0855307762c8c4598690964722cc0518b231ef922ce86f85cf15ee028c0e488ab1166225c43e8453096910960f081df04c60c860e688808227002480b854f0a822f4c303846117a6005c012810b01aa0e5c0f081df084a52b40898e171c46389412088e9060636fa089d4ad03c2077c19087250226160e6ec8dc904823742212c4250216005c00f80a4884b153c2a08607002e009408580d5072e007c2a981df21be10944d785cf0d2207240ce810917d2160c6118ed523ea3cd2611d101021e47d47124be9802e009408580d51c1a39ac1874bd387763dca597c017003e009406a8006841b078c0f28399041a436c1ca49d393a619dc4ae4b23916a19dc4454b1b8732180c1064b19a0ee113a586c5490a8207840ef85d501d12c2e05194ac9343144c4d04af783a22bda581c3b50bca1f22580c9c922e12bf60e5887c95ef2b7457b4afb8f9616f63b1885f0b792b9642f876315c92bde0e588c515db17942df4ae5a9064f72570c7071a852b7697381ad017232dc534c5eb255914fe0f081e50a7d26a6000907c934b144c65049a18e0e32824cec5cf21bd260e1ac836312cd23fe0c3849c90ff15240f085530d760d4a415c9a90cee25423fec3010ffa3d422fdc5f312c5160e46080e11261155636f85d2884b07840f190df0c760b321eac69903c2079467088bb030e42e49e88908878f0ddc1a643218182238a187c0c1125d0a8e05081fd04c508761128818840f298434e8a348063081c66c882b07424c2c13e8397071651741a083bd061e0c7418c81fb21ce00c49e0887f03be23347ae8d4b0bf60872133c4f509f212ea10ecf5d09ea13e40d0897514d21aa425d8a70840f0c841d0882b1ffa0e5c80b827d043a3f74103804d0b05087619083a104fa0e5c947882b202e0c3c98582a3063e15cc06580d3085610942fe855506820f549e0887f043a165c13383d301d20f8c09983c6864320ac7ff83a11ffa09f41cb9009054a0814190855f01fe4fc244dc7fb079521460438a4a86430e5c13e82a5074220ac77b8577251e405c25c90b100f20f2a187c27d10560e5c1d0830f25b233641ca430f90560e84985827d072e0ef4025834106423f7410381fb0e7a0e8413e83211fba0e5c415830f072a00c443f93c103f60684428841f1ae617ec1e3487f80f60204165485184fa0c847ee8397074220ac187839509de10b4103804b02b6394a1e3c97514d90c86302885082670f1c19081331be50916122887f049e391a43fcdc904a63b3a428c3a1105617ac0048ffd072e405c025858290570e341cb800310534c1c18d482784ca03a447141f785ca233437780030daa07dc18d4825a5c64a12411c3890bbd202623184328fcb15b4823418b88f2062c25f42fd85fa1bea3edc50925091ee606092f9247d1e1613e87848f6f09f482987858596405443f82a487930f2430c4783a7120eda3bec76310be07623bdcfe11f910a863b1885f20050a7614e82a107290cb6198832d1e291cee757832f1d410066058804b00311c8672794b508611c2e2cb91128b43178c2d0807c811b3d4c09d869480b7016c017808c8deb1e9c13d46f390de21d43b18775037618760d588510359179628785868b7f1d8442e85bd835a1be405c85eb196d161e7f0886b252e1c0c06b86091a8d006600c91888b07006468c45698032476a2afc0192675157600c94a48aab0064955452d803251920c4c0190311148600c86f489e7006498744db80324c62265c01923ed12e600c8cac846700641194495803243f2201c0191b790fa600c913e87cf006496843e380324ae21eac01925510f4600c8e2c879b006495e436b80324dfa1a0c019164508d600c8d5680630064018421d80320f320fbc019099506a600c91f2826b006430e412380324412066c019209d025e00c925a812b00640664093803242a203ec0190aa900ae00c802a80e70e5c2f2406b8e1a0032028c1232665010603a83f30b22130a01ec0470a4100060d486f100d6078402080011962100c00280948003000411f8041012e01ac0d485ab007a014437491ad047e13cc03e8e7108923984039809280fb08fc279844f00f239a407c8e991cc1014600c823f03c216ac00186f10dde0dfc279838d0af21fdc40e909f0aaa0c642c0869508fe014403e84471cc2024e02492b280a3000c27984ed09ee01441278cfd1d8e333a028c0511ab100f602080030dde0dfc1c6803d0af21fdc18c8690807b0064020809700060e341bf831b17de3264029806b03c200f4049807d0269024e04b8003071a0dfc18d8bef000213cc1c384f7012612fc1a88c55182a1aa41ac8d668127025c2798003071a0dfc18d8bef1932050c000823f00d61bbc27b88231b4644a469b9179158d00f600c8041012e000c1c6837f06362fbc64c8053028601ac0f084f3070e13dc01181971b7a2b1c01e91791b4500f61c3809709e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c23dbc3a524a609f4165905303ee33d43db88e5183e299a472c3a524a609f4165822f11b6414c0fb860919ea307c47388eb0a1e1c0c68e8ea310ea1d8442e81ab0eea46a4096929700c61bca471c2a91dc610c23dbc3a524a609f4165822f11b61b540688cd9072a0e6482981f719ea29aca3c8af88dab0dfc1d286ef0f6e02e436a88df8bd6329a46dc3a506f20bac17680950f6d07de1cd81f691ab1ad47e944cb8c1222da1e7c3a509950a76001829c807f00fc1e7418f9ce2063a467c3a52879232600190d4918b000c772463b8c7640aa0c5c517031520661cf8818879b0e0c1e6403d8ae200f236ac37f0da920760f0881c918717f48cf42338a9208ca3e6c3570f99132e8ff84ca831f168c0c74569892a15a2460c56b247922fe2b594a2879b0e441e648bb88c6164470e81a503460fbc450802b07b6416a45bc46322b922d6176866a9167115422c8b1e91571454a1a48a5a63e1f2244fc0d126d505be16c816e841b083408948978a1215341da810f1fc9223600a808691171164443c507249122164c1894d06ba252a43ec1e103be385c71182411c4921ee26688f48a6f19ec3388536864307940ef839b063100a60148af7064225722d5c4a721110c861da87cb0ec6217c9f78959099a2542014caf700520c844ae896509aa2552190c029064221f41b292b4805315042a98695110a00a44aa82b3877e0ed2014c029002e057c10b81e105660d5c4b688ff135a13344cc42b3910e0ebc10b81df0f921f2c3b1885f035606b437b86f90292051417f82b3038e227c91f8b0112390ace7f0887b03aa233c28485ab03761ef403482b301520a3c90f488783c2077c7618e7b1e35221657b895d042e26ca43fc3a7277521f64b28217137d214e1cd82429053077c3f0d4890cda2f623dfc6a91629191e34d8b148bf70d5c95a45ab8a123f8a234cf1727da3d02212d29726be483a1eac2b91db50c3e000859085eb15242a081e1003e07940ef802521be52b42d5819d16164adc0cd85fb061e338432383531aba21fc1bb869902120c6421283d508d2237c4a4896504e2508c0708e3705ea395a234c3b50f9221ac84488c106ca3ab2212c8b510fa222c8448fd725950c3e18788b5112e109426c88aa884b22d4446835f03362bf42128ea502d62294234851109fe350c3228432861f0c3c497891709b2249c2128cab0c8a32da187c19b0f7e25f40f08425061e384a3dfc4250182389436b80de8bf752b40cd85ab022617ec4b3854903c2154c35e832c8bf72c2c44894ad033607840f28ce106a63574462869927a224d22d5cb0b21be17ec36f85cf295a044c0f0819b06a60cb42d58af712ce22344b8873b8a0e23da2fdd0df295a08fc0ce819b074516ae0f08353065a25da1d1c1e107461b747a08eb11e2e3dfc74384a710a50e8e0ef831f0dce077c0f7802d12a21efc770411382260e8c1bb824286730664196c5ab065a1cec752432d86720cb478445ab9e7e0cb4757454f83c2077c77083bb8a663d021d1c113073e15042a981df0fc216ac2a786910746243c4a588ed03d23b721d1c5410aa6153c3488113073e152435e85ab0fc20e841d181df07762424498894911ca07a434e8f04877715042a986910bf622dc471890511d2143c1dd45fb83c20854789454f8b56044c1d088290bf624242a788e28bf720a42d587e102260e842fd893111ca0b640f4835920521bda2fdc8290bf6153e10a81e10a9e3c5a2fdc8290b5622cc474454f90521f8408983a10a9e152438486290bf520a62d587e102260e7c0f081df121e252c47681e91dc23b7437080e88b57044c1cf83a10b5624cc41487e10dee21747f0833316162232413c5f308a632022d5c7e102260e841cf854f0a9222ec57b899d0c52437c2d585fb121225044a38885127117ee2a785410c0e209c44389630bf648e2413c827125a184c7bc86e11ee922ee2a485410aa61af43488f7b03c23c4c1978f3c91671f84443c2d904e24202414c7e102260e7c1d188bb10522bdc46a90df0b56173c46d88c9110b114c2f98fe89053230c2a485410aa61af446f86910d3a3dea3f0c9c702260e8400b80250fc224240e6888701aa513a3f0c885138e044c1d083a303c220a490787e1039a41423f0c6090fc120a644288750eea0ccc45988750eea0ccc089839f10520734446482990ea1dd4199886f05b24b544144885938e221408983a1073e0e8c45d88c1118622fc33e850705b209c446789230f7a217437c85eb165e1c0c96a886e965f18249b74923917e248c45d49c78772044a491c2d9070e0e1496a87c510de356c2c889c6910b2bdc08983a1073e249c4b8894112ba09c416c87bd0ec248fc0e688aa91031d840f64829839a22121ddc271240d044e0008112848707940ef88288227090c08985eb165e22041dd490d8e0618bc28f43bb872e24341be81df0776109457b8927042e2b9448e880f0a0210cc2c884511246141428f482783c2077c413488184862204597c1e3003e07941ca8425000d22061dd82430226109471481df05223b82212c017004a049406a424382261094a5681e103be090c7b588e284872bdca568017004a22045978243039a0352597c1e103be0a445f4490397a63722121c1e103be388c6dd82431c2d22060f081e3120207342f98881247e240c3b08fe10392) (q (ReplayFast.packedGroup 6 0x11dc3ee430b85b20d6c18549418392235a49cc6c90ded240e2808902925f24bc4af48df878a0f0c46f493588a24572499c1c90e2524c61f7805691e30f141e191a511e124be04381cd115924b607c83e6924f41f423a813492271c4c006490d80ea3434261487b83a22b7443d490b9a5e394a481cee908e206940d18901030a0fbc8e349018082242c00f48fd8002047e2c883e701ea047a47cc04f1ff123c62d588ba91df000427d48df8a1e1fba43ec3c5078621f2468c2e527592336275805690f721ec0e588c691770f141e184e70eee06e2450cb15094e4b8ca2448918cea5222442c4a7162921f66c184e690f7143c1e283c30fde16fa43cc517238d214e1cb90a090a307fc2e5826c905f0b94a1280952279071609181c4905709c44c448299f2e38141238f2a83830e9411282cd07120702409c1fb2779161e2c387c88d23117c84d45d38a021bdc4338fcf085d168662a84d318c1163e03d88348ad346d49e9455da74e2ffc33e8c648aa701242b785911ca5153e2e381fb1fba22fc66a82810d0600922a4d1b1240115061d986d10dae469c70d453f851e38fa296c603206d14866f482471e2d13ce4288bea89b7356c5dc44b98fa21f1c3e4886b0a0e243495644958a26117c223440f8a1e2422201c66b07d313ac21940fb8b321b7c2e84017802e03ea1b6c01706d90f9e00b88ba8033005c00c43e5802e16821f1c01711990dfe00b88d086d7005c4504005802e001219cc01719dd0c8600b856885eb005c2ae4243802e14b211ac0171025062600b8188841b005c29041e5802e13ca0f1c01709b5078600b84b883bf005c24a41d5802e100a0d4c01707d104d600b83e68247005c1f14113802e0daa06ac0170469033600b81a8812f005c09a4095802e048a03ec01724f9010600b80cc8057005c04b4029802e0252012c01700f9007e0158017802e007c4148024803f007c1bf837d06ee0f940f082f503be03a411f85490a82078c0f288ef161a3c24325863f0bae3cd416686df069e00a420283fb1e620104799402985ea24e410a8968804b007c1bb8017075a078417a81df01d20f940f2836906c622144d78964803f0f940f082f503be03a42a0855303ca044c0f082f503be03a411f85490a82175c0ef81e303c20bd407483e5003e1914153863f0c56005c0ea86df0dc200941b1853f1e7a3b3c79d8f091e7e15840f4858f0bba196443c8ff3105e448a012c029002d007e0f082f503be03a411f85490a82175200bc025039a005c01281e105ea077c07483e5047e15242a0801f129a0354370820d0e7a17543258b08841b0bd40f081df11de308c1818902802f005c121411386320c6c0ad86e10d1d005e0f082f503be03a411f85490a82175c1bb837f041a044c0f082f503be03a41f28541002e079436f86e126f20d3c18f898712ce0c8461184831ca6392a190c1e10671044e1bb837f041a078417a81df01d20f9411f854103c6079406a86df069e22144b3873d059a3c2410a893481ab078417a81df01d208fc2a485410bad00961f2802503c20bd40ef80e9047e15242a081e501aa0e6458d85d30dbe1b8418d83b9041a3454647819b192503560128853004a03541f281e105ea077c07481e30aa625346519327054e0ddc089899511be0d9c1908eea8227078417a81df01d20f9411f8017003e079436f834f014a153a06ac3e503c20bd40ef80e9081e0aa43228926804b0bd400b80250226244c06a8891018221f22a7c88511dd0f962a782f48747128c7ab432185ea078478982411e790bd60f081df10f6098c0ce819b11e223f41d1887b05ea07840ef8263033a0c844788af70a82154c3488f7d07ca274c41584d912c923c64788af711f21c4247ed0df10f523e6478887b15ee267438948f190f60bd42a4854103c2077ca568b1b0336067413292b700020e8c1dc820c87cb077c7a083e51d0d237e4ca8677129921ee46f88f115ee2404a4483b510f64ca433683bf11fa050c9cc88f891bf078c0ef8113081e0e6405c88df054d103e0f181df226e044a203cfab080e3ef42078e02924f2bdc3894923825a00dc05647518ea24e74766824b1dfd24762849248922f141c381890f8c123dda412c5091049242622c853a920b3f843ed48f59fae00e2479cfe110d651248f0908891df07840ef8b2291db11c48759181097923ae238851507da01721fbc70907ed23a61138105059d040632a85e30cad03ee08080fb00560624a0448e78b9e0d1e135804704c90d0e1a38343072902b603180a901592396175921c91b700f46e2857103be43742cd85d50bae4b4c2b448478b36164470c47b78b22210a36ac831108d139635782ed06a11376239907c869303b496b402d8dce00b4376429f853e0a6c1a4436d8346025466c40b7838e02da0fbc50709c902de1d2925304fa0b2c11788db0daa034466c83950732414c3048cf505621edc0fb8a6b162e347493f8b110a1e23cc477810b02c205a40b283510d321c1443788750ec61dd40d681ab252e02a405b41f78f6e23941d2925304fa0b2c82981f7045e236c3048cf5064a34749078ea310ea4fa43b087c90eea239c47581ad03560edc94b80a9025a00dc1b6806309b923963db83a524a609f4165905303ee33d453b827d19ea299c1d29253059608bc46d90530c124fa4381927f0a16) (ReplayFast.packedGroup 6 0x195a4cdc67f10921fca418c6ef1d051aae35588050fe507e641887f0815b07e405646f383f21bca30ec1f90c391cae0fc872a933307e49fd400f83f2003a38cc1f90e311fc60fc87f0900707e4401499583f2443a3f9c1f90fe51c9e0fc8726932309fc0c4498b8c0650024c4d2a10edd261e65b91e320d1260e32a85c3253926061cc88c692fb19f437d48118d061a240ef45359c3e11d40d441178a3e0f7c40788110c12217c3a692410df2035c2f58535022d25de5d787e3187d25ce2e78e5492e311644b6c45518a525a65a7900f1709259e4b384591705259e5a0873517051b5689186d50cfd206e0fc851f07be2034407886b10be422437b86f90cb2162c2b085ef1035259622a8c2c912f225c71f49638f5e203a4afca950fc62b4a4aec2ed05392566284872912122d02499c93317992556541890915a5254619980e104e2218c34c9218929b3b847628de89267403c5ca48cb83d231c23adc5cf10261baa098c75b0262279c28388ca91eb3f648f448cb839629623adc75b14b204c40e589e68c6b3fac56f86348eb71d6c28d813113ce24cc3ad851b0262279c28c88f508c221ac38187010c121a64226914d0206232c51f8711106a4f9ca44475b92a204c44f3894d14b61d6c50b88cb147e146408380b508a2113430481f70e06433c512475b8fce21bc435885f0df217ac3ad4951940e04c44f38519129a296c800853b10ba114443591e9142e041c22686090e05253609889e70a3223d4230886b0e0618248a6844d119628fc95685eb1253163c32648cb826207244f348a380c61e4e07182b78ec60ada3adc761101a21740d6851f0dee02e4228871f1cfa294239fc7c910ba1c7671783b283634dc496a413191461c74145813114b606c450b833f8c263474908886f0ec621d43ba929701ca038c15bc1f9035606b409680370e7d04c60d88a170a1e228c19f8a3f076a366c3e487cb1fc221aca2492970e021c0c072858b056e185419b87a3026219740fc86f70df214dc2b08792867f1c741cc81b1142e143c19f8fe110d64a5c38182b70eb60cdc519433f8e3a0e643b0885d035a06ac46586f70df202e40a18a250cda0cfa3adc39f118e29744788a25201e252c42e471d8362285c5038271125228fc1da87c91fc21ef419b9449252e04c407280e303f20ed43e5876311464ca489081ad0eb6030c38e494b8f7a0b5c7514929940e06c450b892914b625262f98943a876484219bcfe110d60cdc3de4929940e06c450b827111ea3f8443587bd066e0b5c519839f1d4523d63b0885d035a1be437b80b90bd61c7c10c8a5091e30e5c476c2e51ad6235a465c399035a1be480780b90bd629741558709248d215647a919c897307e428783b50f9221ac38187010b16522495684b90ce219ec42a41b1836229644658b03147d14de0fc83b50f961d8ca4492ad035a06ac2ee80a90e5614da465c1b103a229620d8c1b1144a0ac428788a3119628fc99483b529121f2c182876324c64a544768fe291970ac44518975140e23c452d88cb07421c24a228f4106f6177c3b0885d2901161e25c83b48363143c0d88a5903a228fc2c383b4836324a450382b1114606c452d88f183f240042f9885d10ce329c7f087310186512494b88f1035506c60d888cb919629720d8c51b0362250629781d2926b074c497c397288924a615888a3006228fc1da87c90f963f843b1944912474a5c47681ac91e304b405648ed83f2248c0d548e186ee3a8a46fc1f90cee018c807930310ce04b40a4873102e206b48b5875a91af1dbc437908928921a640b0823a9197136452448c78e123902425c3db085d1fb60d085908fbb19b43bf47778fba0092372c14f0cfe10f442543c5814604aa1e1c0d70c1224d20fcc6e503f2072446341f983f21ddc28383c507864944407851f08a21fb4433876f10de483c94b90890c12035c8ae88f112722732463c1f90eee238426c88ca9127483c94b86091125139e28386990e0107e61e183c50eee141c3f688670df21ddc28383c507861fb443391f1118e1b943bb83c50786141c3f6886709ce1dac46f88d70e1200b40fc899a91bf1ddc28383c507864944407851f10de18bc38148d787860f143bb85070fda219c273876b03f226ea463c7770a0e0f141e19251101e147c22887ed10ce139c3b588bb835a02e437c85eb1cf91b963bb83c5078649443e586e5076a1ddc28383c507864944407851f08a21dbc43788c7241e23c494b86091316224e06b915c8dcb071c3bb8507078a0f0c928880f0a3e1b94449845513011b963bb83c50786494499f45b78d1616da273c777078a0f0c28384e68783090c37285c907820092456c6b10d5a0092404c0b90bd6202243ec283031121ee23893608eef21ec3bb899110fa21ec287850b11ae270c0e388ad10f61ddc4c8808712be06841da87cb0ec607b418789b48eef07343bb449d830e127407b937d11d91dde43d88ad10f625041e183c510f624bc3f78761035a02e491f89290732237c4e184e70eee0ccc45d9297231e250c0b080d712e60e8485887850a5a139403548df90f60f0c1e2892f0fde1d8427387770fda21d446f89b508e2072446b833311764a5c91f894302c2035c49490b10a2a4dcc25f492f90f6143c4a048df90f6237c3b081ed125d237e43d88df1281251e33691e48fbb))) (q (ReplayFast.packedGroup 6 0x24f400f496784fa0a92129c2531051258e9188f6292bf000c9f54441826a11e4220805692b30fb435884c08dc718040f184bf08ee033434a85c30dc507161d481c492ab198c374494788e2090c45683d9250524f6049906e926711dc335492195d2015a482c1871df9208e0fd809b24691d6e0c2875a90071a8c4014801819a0c842e493aa8fe32ad426a8abc8f4f11c42808ce48eb705ec00f472d845a23ca0f9c2251001007600e83f283e307c40f9860e8d4f035c0b9468f82e20c8e191800e8cf3141c47a4039a8ae00e22d6d0ad180d152e2d386c48a6f173c3d244e18b9e1bac3ad86ed2186435c9de41178b5a06b2087c10f03a2045a1b8c53d0a9508ce373802d06e21bb208bc10f15ba072c5768ab6821f045c1d6810e822f04c40878117138208cc568808717ee143c1da87c91fc221ac94b87010e0603742c585368467045c2708131267a244a08bc1d3022e13840988233275e1a3a119c11709c204c438982331faa161c5c1423384fa139c1d481071a6e065c0bb92ad29120ed42f5866d0f961a9c77987630efe126c0d6847307b60f6405c82330049139ea4483b50cda1f24373886b09cd13862708131010e2fdc0878679076a085c95687cb18ba17ac4ac467989c2244c09844e1821e19e40e9813109c21a3e95683b50bd61f2c3b18fd5035a02e410c83bf16f113860989489255a0ed42f587cb0ec606b405c868f0e5a0ed43e58763035a02e495685eb0d8e08641da83bf0f9221ac95694890ac202d45e089ab17e2115428387030ce2138430b86150ffe200a347c3b50f961d8c0d680b9255a17aca44868f0e5b0864353c7c910d6141c38083bf13e11a3e95685eb076a1f2c9948143291219b41cd8763035a02e499192ff1ad60b9c174897903be04d423087c08cf3043c098858712da02d2188c6050d1d043e098810f022e0c44396808717ee1a9c5c0923f0ec21dac7f088690cf20e843c6837b03924b1c56846a78d4e1cb618881310f4e1cb422a87f1039204c45b880df247e1d844358c550d92422456047f18e5a04c422a8709280217ac9528b708e5b04c439683a10392141c28f880d101e1d8c42f87f1072e48fc6b5882315051fc691f89688e5b1c2439647a7862200c43d3845104fa0e64301852d054e034c311916120220f2a3d3c3990a0e258c28f431182620c4463494390d4f07244ba8ad0862304c418881c912e21a9a355c7a710051a9e28389550a3e20344078fe110d61d8c42f923f035a06ac37c86f712422e0c05d80bf0be217b43ab92972892483c32c858b01ba04b4307c72710050c461cc81c90a0e1ebc407851f08b225d45694117821e045c1888c3d026230fc307888b16cd183e61e8131187e1164620860f17be403c43387c728e5183e62094710736056c283851f101a203c435885f233a1bdc4a38c06822f043c08b8311a67a074a08bcc3d026230fc22c87130a0e147c407885f0dee19b40168c2c821f183c08b83110392043c635813103922b445e4808705f22fda087c131021e1a9c5e684d917711a9e28386ab08aa1a9c4b28ac08d4f2b543f88b84821f04c430185070d4e2a545e68905126621744338fe10e621f1c94b81ad021e147a482c39909b623c4437919d17451a9e1cc85070c0604c449e895f09aa24144b28ac90d4e4f7c10c496581c226bc3ed490592ca403c2a4885d120a2aba4b2caa3280e2f524afcad517f61f6c10b876f18c225663b187aa927b180c26d876f101e1f6c28f84551581136e3b191c8862304c438484db17920724568882f06222e02417c3990c060ef41c182ab13120cca26dc1310392136a3f8c9b30fb5136e26d85070fe22d04924845517711fc63f884550d551fc656087db0ede1d8c91f8b708d57147c924880d120a2a0a26dc7090732180c4c083bd0a0e0e0c15580b9035a1d843b18fe110d6203c28f84551582303c3ed84da822f04c45d78c3d022e2adc3ed876f0ec61aac91f8b668d5704c45d78c3d022e2adc3ed876f10be1d8c3078603035a1bdc38f80b9043230d208bc60f02621aac61e8c410a32141c26a811718691aae61e85070d562d9c4b292488d5730f42838519022e30d410b8bdf0d561e3e1cd81a105ca05fc1d3817326260bd441741178a02259408b46ab980e30f42308baf0d562c449cf821512ca3c3a355c60308c2173c328860912ca0f7a307c13112ee0724307806b12be1dcc22c93b90eae25644d683990d551dce63684d918a51aae22c85090e52147c407885f258a24ca353c6f72352403c3368ac922a22a8a307c1c90262257c3078bc9277231a2307c1310392257c28786c70c1e259c4ac8bcb138a03843ed827110c61dbc3b98ff10f46217c3cf86170c2a197437c82bb0bea0cd4355460f839204c44af8399051604c430788f10d4e2f2c5fc80e10fb61dbc3b1885f290606ac37c8e57028617aca4693368d4f0a2c307850f08b24ee425a83df0a3e2e54316880d101e520c47989c9091e3cda307c50f0c1e2f2c4e28c2101c21f6c431876f1fc21dd435386a310be203443a86f70df2147c3818561007617740fc460f8a1e11649dc84b507be14c43ab851f127a2e8c2f885ed0c1e0364351880d066e1e3c3f849b5a50a26ce883923e84a7094ca0e4977826225dc61e49af90c61dbc42f8938935b2f3434e8ba892bf257c568499d81aa) (q (ReplayFast.packedGroup 6 0x28404d893d000a0724384819d02f6068c28a90bb261a1a6421187c10c120f7c22c8455158a4f445de49558586067416180a1013624f40bd8479000a0e640a0838905de0aac410c95912d10d0e15482a512d20e2449942c3800a0004384834301ae0724a58851512060b0c37086df0b9a171c5a78e5317a6281c203c1611042116422a840718992086830866b1526085c545466b862213d639a8afc85870724a5893c9073243ec136826b02be01e4161819f10760ee44aa839486870014384839906861b7c27a80d301961d6c26090bb07de24f227ac5c70b9a1b7c3708629118642ec01282d308ee19ac176893d144a0a8a1a1c001073243ec136826b0f4a07fc1a180cb05361d6c0cf83b9026e24f40af822b0102471c26084f5164d04de0d18136868709b40ff826b21f6000438483991b0e0ee42c883430a2a412c410844f0d6218a25e9c1fb257640225d4c0af09f52e8e82590b3098125560c3823d12a90fe686183f8968315ec4564a758dce1bac2b68b4094cb299439a8a74969f1b0c03b83ef09812d0628a86eb09760fb42ea4577855615dc15249d39ea64a4a314d0f50c5225a44e940af89ee02bc1ca48218dd215ec58f43438a2a1ad43748b1f0d2a0fbc410834309c92cbe23b80af26260092593c8ad21fe4c4a1a1c18d01260d0a591d4b110652c7e9a886e8944b412c36f859d27ea1302188c5070a3e20347f087db0e6a2b32162c5cb222108162e79110834f105c2058df4800b069c162851b0009069e0d3820528f5069e51281a706222ba416241a7840a069c5088a3d14862c6e40087e686230c44512c51b26712006110886e86230b14512851b0e220054188804910012c3630188c30c9e170c0124b0b87364012584c4eb0859064e0c9818d12792c1628a83211607077c1f6864c95d34c949698ae916031ac41904ae98dce1bac34485c30641200630187a7062245b47fc8cd486234b4c1cd85151002256430f83ed00ba06040c2844715d2192499b4205840a146c16280052922146c18881d290f319142e189768aaf1d442ab4205858a146c10280058a0211c40e981a10a2e4954238815b03024334826877f000a21e2102c51b040a074a57ec4d31589081610282c50c06118497381ad035602e40a1843122da44b2102c311076a0b143e4886b077e2bf4102875c95fb1cec60d920118cd0c461da87cb0ec606ac0a181ad01720b14969839b03024c8c4ac896913a60092102c0fd02060e6c77882f5003e081406992ff063244b4174831095f318246b24af788e2495a0ecc4e903b12b7e069893c928f234c3588946955f0f6c54ac0d3086129c69a382a894bb1fe42e782c08fdb30ac0f68bda8ce715c42e842c58a360b140e9464d88c2111a088cf631cc604446f442c58fda0b122bfca4509b228ea1eec5cb0ca10b161629491058a0f7434984610a361c442bf89bb14ba11547e0457f8afe19345f384d517dd193610b8c1f189d0b1628a89f10a36074c33983dd058a20543268609124a141c38184d327d2288a162c3dd0ce619343048a71058a2972538c5071c15193623086030a2a1134461864d020617244568a948ce719cc04447d3901e1f4c40b46738fda146c33981d2924b287c10b8a3c8ce70f740c08a7107de2a5434c8673102a141c2698a3d14464fa4380467387ba060453883ef152a1a64283867314ba11544924a958c06060485d898914b2034c4bc4a5d9856085c5ed467387ba141c230860314ba2a5434c8672952b060486689890dd211dc9cd842c94e3118430185150892015c08180fd08f2238c00f4a6f8172528252ec18112b21b7c2e490cd08ee0c82471c0d3272e238a52dcfe110d6294694b9341241d292628a89f18002240a1eec3dd0a36074c3f6c0010fd90f7628d81d307ba20544f88453146728a410b8a5493e30f7440a93350ea3134c3a84815948e085c510475194aa1cd450a455794261cd452643dd93e2155c1ee84c08aff115405a947a8aaf146c0e983ef0aae29640c583dd8d32069c1ee455787da069c4f88a330d320f7670d88771b0651ea0d3c9f10a36069c0e98515097a13e427b84eb266225641ee8441089e4e94234c60908a20f7a1eec4eb12d2034c528934523560f720d3c51b034e074a203c21717d9069e28d8a2513e2292400083ef12b2145424f933514b2062c50b86b50d5a42cc52d80b9084610a40d380b912d21a6436380d70886230c01280ed0aae15ec2038085022a1d244358e1a880f101c3a8826908d22c122abc5570afe07fca5484071e963df42418814834f062c34c84791d020e040a081430a0e069c3804a5b92b20fbc52c818b0d5a25a452d84310876294252dcff91ca603b43764a59826a24f2524c95901a628cc35689691492074c528ca3f1d0129264b480d30876110c21883dd91860f740124a3f86ee3b2a519c0d30a2a262425f8a0708ee0f744b48025086610e44614a258a361c4a50bc1a3285d281e4c484bf086a11dc4b449f18a364b6a1f0c35707c1279e4ee821713c924f649e80cb003d274e14082aa939b192c78849c7a55a2ad24e1caf114de1ca459349c18326063400f49bf83f63f724ddc9bb17ca19f461d49bb8cee19d45ee49af9472135451849ad93c6134c4f249aba3da27724c4c4eb1df125de2f4802492db279426a89ec92d318142fe8024927b) (ReplayFast.packedGroup 6 0x10c15486030bb203a4459840709b219ca410c1370032001428d857b111a20842288643116a27348949244916b072444dc507080e147c407885f201e2bac3328a66904315ec41980b925de4a7c28386091c61204e06980cb127a1d6c9a6473d8392500a339caef0cca29b2203caf50cca29da057c0af080d0b1e4b4837e826f04dc00280190732146c0e485150e1a180c99b807b058e18fc32646639cea09aa2dcc4770d79125e28a8f191751101e28a84bf126243fc9b141378002101c09b80a1013624f40d18590808b01240228496880f04dc00283b900320e6428d84070e1a180c4289397032616e435b86b90ce6009415588c3019618fc0cf9265008118a628a8902880f146c00c870d08c2146c00c81370e1a101c238883301961d6c2b8c19f12620102203c01103fa09b4a688262826f101c09b843f830e02842b84421832616e209bc407026e00141dc80190a36061c38686030c96190c428939704d6230c2dc822d0cc5101e2038137000a0ee41cc80010142026c0cd819d127a068c23c851500ae13ec1f68421084618a2203c13708c2006414d8515089e101c87b85a3274210fa339c38905020d44331c6b7004913d623b84f48b730d4c1a882eb045624f214dd04b0b7104de00283b900320e642bd8603272e0a6c065875b026e198c2b8c09b0ae1198e28d8603272e0a6c065875b003221440cf888d160a1a4c0af86b70aa104de301939701961d6c09b809b033a24f45d1921d058a0bbc5824137a72e032c3ad819f026e519c0fd90fb290a335482587e509810a6ea5082a8826f034c49e8ba304c6000c14d8136831b0634472462985520aac0fd81ff0712024c5978140887f415421f45b98b7210fa2bdc0190a361c322b8c19d11ca24f227ac6b7116910fe135867304c5101e13582630ae214721bfc09306fd0c468078ace80bb11e404980ae803300141cc805d288a00620f1c24b1165006602e8005073200640f185cf0b8617241de838307022ba419086ad28c624ca0f1c05d000a006437586ed2186078c35890d10af60c82039d2cf0555006628a805d000a0e641de8387070a0724720801908a2164401e93a3080e198c53a86e709d611dc2b680710baa1a544ac819b032e2c6403980d722da13d42988310880f1bac86186b112d2434439e86d3118500f61cc83bd070e0e142c88515070639044c983e50b9a171c21f8407007a4cc40fd89691fb910fe28a843f0876230c9988024807b0e641de8387070a164428a8407089e4cc431489690196108c868875b142e00f488b440787de10e449e88c3115a42ea1f2c6eb1026226a00cc05d000a0e641de83870a2a240c02e800507320ef41c180190c4a1bac37690c30d6225a486882ab28c245b4026917301963bc4216875b003e13ac0cf807500ad006602e800507320ef41c1838107ca101c96981fb20123f7418c80191041101e002805d073207241f293c901ae0ef41c189930a2a390444d815f0b9a171ca468e530d864cdc217896909d61ab420384be87cb00141cc805d0a2a39048ae8449216e43d41f290d103f6226c01e811091371bac37683f90af64ef2312c6630c4920a645682430dcd1cf63758b410dd9198e35880ed0ba91896373856d0baa0fae1f6859727b1094e27c8b2e849720a41298df104963c72163c07900de09aa084c1c9000903fe3b686f880bb00141cc800102120fac13e80310742111416386630c4a03fc21f8515253a017427c80ae8cc709f435a81872176067c0d4804b270503fe002810907d61c24000839907421114163862501fe035c0e4851512aa4cc433182c927b1198e1e587251e2215c40f046258886226a07fc0050e12000408483eb07320e8422282c7116603fa261c5450ba903fe283851f101e0e84018827d0732145407f83cb253a1fec29c86b111d6167458f40ff81fe145413e84430c4e189499880250aee130c0cf91c7026e44aa261c75b009a2722222c27d2782029402393d4858f42c41d0803104fa0b1c21c851501ee240c9f89467030a067a163c3d3074220cc22286b501ee061c85d937d033e012c163444587a60e8413e93f10ff611121f5c1090002001438484c301ae07243fc94032746145433189550e7a10ec4818f110dbe2d3c25d84c114e2058420e90610623392c18883eb1525255628a800108b211545628903252e31343c2c2210edd1cf63fc93a31e221c940bd857122924f62331c8b30a622992261c109000a1c2428a84c30dbe05ec85d844f05a6166c49e85d5250e034ca3444c3800a1c2408481c90ff2130c22880010a2a240c27a93a31e2203a4a5586d3089d13d653289c30cca134c57744c3800a1c2408484c302f64572261c0050e1204243fc93a30002130c45982c31e21130e369915c888b06149d243118622199427a42c38a2a240c8ae8449216e43d403a84c307ca2a54052417ba16e1cf2084c0050732042413e83a102f6408c16180d301961d6c0d484790a2a111425f81e1118622b2161c399204640dc4b385fd03fa22b485d81a882f70e8413e8001073242c41e985a3044e05ec06980cb127a1d6c09b8445033e25a43da862082f709f44b3878520de07f4222801e821300140008399058605ec03781c92792426499b81090d8615dc80482a50bfa0694130825b115a23fc374866307720e520bdc9550586)))) (q (q (ReplayFast.packedGroup 6 0x5c67a887d01b5137630487c089b742b434d8c0c892f1bac1a8834f0b9e170c97841bfa2fe17dc19b853f0df1044e0898393037d11a62a0873f0f9621ac42f89391c3510862109248887f11440844423a01e21747f0944911be4a5a210c45107cb1d8c08443e383d22532100c20104d90f760a4814501590e1607c838487970ddc3d7438588ce48521bfc0f90c4648521a2c5df203d0d0e99281de83fb229c3284029a252020401491f9054a07f400f43138c0249ca169c191031a0752163c515117105ee31f817a853f000c14f42c58c020f72161c31312bd07ce1d281f285470e6c8f34267873e214a130c6ef09b9078e36c81e284a70014087425184fa33d2125c6dd0fc908761d2821c807f159401f41ff84c2236a046c5790119078e12787fc837f0e6c1f1419381ae387c6cf41118c3e0fb49ec410990de1dbc449410583be457201ec029201100669698689004900160028399007a0e841de8005007a146c00c839904fa180c153852d01a61c2431184610c1a06a41e58651020a068c46240198a2a0064002803d00620724000890313ce28cc40a84531a2101de28a904b00ee015a01ec51513e200f203cc385070e164202ec85f022100f600c949100f20174574803c80f30064a488005007a01741cc8e4109c24e8c0028399077a0e0c00c8515102a00b4269946113ea1b8c0cd810880bb001400c803d0e12524201eca49007a0174002839927460e7c0c393a322520d1473484c080bb017403c41098a423d0202ec019007a0014084805d0002064c0ff81be832700f400c824b0aae11443124109803200f408493a30ff2524202ec9f900ba27ba084c019000a00f4084819303c607fe228855683c7000428a81bf1e2222fc0bd8e5f0ba906fe39e82c2832728cc40a84530ea1049e1288ee08223472c26d410993e627e44f780af88a61cd202ecb1b13e900f602e800519a20e141c38591007a01e600c9490807b001402e8cd1070e0e142c8800500ba072400c803d01ae0e6472083e50b8e049c96989690a9d01de82594be807b00141cc805d1c8200f41de83810706264c162829b021100f602e800507320ef41c0838313260b14002805d07320ef41c18993070a00640008e410a2a164401e844907de412c49e9485022242ea02ec077000a146c02e870d07320e7c05788ff00f208b499b86c3106225a466c895c815f1ad40df93ad06a613941c482eb00f208b44c982c680bb01dc02e806f000200141cc83b9033607249e48f190d86336480480ae80bb146c38680050772000403b8399032601e48258c9d144a099c13690fb03fa017425d84e90a2e125a0c9c005000201dc06b801904c607ec0e485151206049e40a8a3313ce0246229853080ef001428d8077012210fc1cc839f045a049c35a870c824f108406981fd04da45a41a1409180ee412c0488e732489042628a844908d24912048c0770a360244512870c812301dc13690fb03fe00141dc83992096145422785a320aa094ca2c407780ee10fc131826b03fe07f407d819306a501de28a800507320ee4084807707da113c2cf809080ef146c00283990772042403b81fb03fe1454000801904a6240c0cd84bf02231a6440a92c909a6114c52a40778a2a0994088839922d21c3436f834301a6026c03b41098a2a09ac084811187da36ca084c26b04c607fc07d81fb03fa145412984bf097601fc03bd0bb1279006600281270eaa0a8c00280770e7a01dc1518127000a0064301851508c21124a5590d08033001409382a300ee000416184510a2a240c00c85d90732390493581c903360b4c07494ab1042113a03bc2a3024e006400283990212078c30181111ff64cdc230932b0c3e390403d80770bae145429e856f203a176c21641e38212044428a80011206006415185d9000a0e640938e41242e078c2ec921704960b4a088c2a3024e00141cc8cdd022235442118e410a2a4e8c50b881285a751cc407885f14ca190c3328648858b066c0ce809b11350a8e0938005058a4cac1cc83bd070a14541c3877903920a8c06b8e4100322554298866b11190b16002812707320a8c0e493c92962390473a82d30c060b14582837f08ee061449842d3800a072415180d712aa1b4a151c515000a0e640938e41003222d4995844f05a6412c1de829b05460e0445948b5800a049c1cc83bd07020e0c4c984690a2a112408883ef1167066c0ce889ba43a24f2446d4730a62203454d90ef151916e62dc84c08fbf172c01245e38bc6165c3ef48319e321b0c1524821a1ee1302393c39f106119ce4b18e628af7037406c8726824f00141cc812704fa00c42bd852d0c06034c15386730796404423091608ce7049c311857a8c1b183485843d3845e0f4a1a2c515098212f449083450b4e13e46f14649a3522bc2321cb350e6a2bd22edc4eb098904de23b888e824f049c2ed8451000a04dc39e80190732146c386888d0c92072499b889b00f227322edc5db08aa146c0028137024e1cf400c870d111a14541cc81c92962190c33982451e224734a6246738c8a18fc8e189190551190e5908aef12ca29b22edc51b000a04dc093873d00321c3444685150392226ca6991291ce2111a203c53d0bb5049e09b88210336101c2bd86490c86248409394ab0551101e09b8821000a066c0e48019274a44a403a94ab014a) (q (ReplayFast.packedGroup 6 0x11647e64929840652ca1f8c1c707e116b64b294b889b7136c2d643f1837a0fc40e4857f1252094c4b2c4cf099a30ca494c929021e259434c85bb09b52596283870110de133c3b1923f16d924a60d08ef1030224a44b283a702e6075417a80a1294d25964b289c9061e30ec5b292011baa48fa4b2c47f28f524a60d0851b12ca1c449d189291e2e272410a830f161d27261878c0492cb06041d38173235e536a494d3a31e2e24a410a84d5162d24a626a8c0c87e307240de83f112520014087896514861f9c002839b0a361c4c36a89c892cb1f8c4aac4cd186124a64948a0114861f9c84a886e9253141c3f18b6b0883492422a8c3087e306f4220800507e2043a3dcc4c714790fc61f889c2888306f422087b9034228ec18784d314791ee60878673899a28ea220c519034211040878673002a1ee42638b6508c21a2c48bc40312aa11323dcc085122d19ce220810f0f7211842638b650d16148c4948955085619ca3dcc507247e2be43dc44418302259400a8001010a245c5b1845525920f7c34c86091312110248bd23f01821d847e5886b01ae245a4b2c18112b24b4c778932503be00944b28f77005617a40ab94a7008e22ba3dcc271249231e43dc49c9900228f24e1c4c7132b13346154991924e3dda4b2c1351eed2406304890092c71184201864c92bf1a6c3548a388efb14043be8c2c9253118428c81a108063ddc494914c8b1f118420192410c9a163c328495d8c06118428c81a1129b100c557894d2481255628c81a1100e25360008926837b071c0de461d825e14822b3c0d10c06528444f448990de356c2638ba082ab0e6c36a413d8fd6055409e877e8807187c13081df00560f661ec8fde86272dfc8b78c6684ff09fc837428181a20e6c1d6851b237a0c4c1c482810806182430e84888807034423586030ace3a5438885c30dbe1b842018024927300041f3493790922cda481c4cf021d2126267825283ff2dfc2698b76837b07fc0de884904a6222626784cd149d212623483b50f961d8c95685eb141606b48b780b914c608641df8a56837b06f4129850511ee0a2c41bc4cf09cd06f60ff80b508d211540de42c38a0a49220ffc58703fe0b0c41b8b3704a61b1c273483783fe0b0c7ea8a0c858720dc30c82c2906f20dc50d8fd5168920de30c8903021e3f6470d8d5b0d3216ec50746198a0e522495683b5016a15843e4845510d61c0c70d85dd0b16196430c8837126e26520ffc1ff04a61b1c14584e7898e139a36ac68b035e454437686e705d25052161c25329122c54266866d0d520b0c51744e78a0a0ed4a4492ad09ce1f2233fc68b035e454437386ed05d2170c36244e790d6158458a87030d421b521f8c4610a3206840ad9379262e1a2c280880709320984991800314b2249c85583f1064107fe36384e703fe27f41da87c910d64ab42fa85ef2912222428387031c36185c32c87f310920efc33f41ff83fe0ed4a4487c90cda21ac1d6851b0e264d3c70d49219ab628c20ffd4890cda0ed43e4886b0a32141c3818e1b0c121a647bb864d0dd20bd4a5381ff063d139e27389211faa2d4a490c3b50f961d8c91f81ad01725224956871f0bd608645a644e7875a146c490871309cd24ce34c927929112486481810f076a1f244358d5b1c36131c34c85bb1faa2d6c3f0868b100e39544b98eec9207141c0c083b50f9221ac3818e1b0c121a64866898909ee11069698181034225647bb802b05ea11044ea89789203035c7bb479da2fe477490692948c23140448042bf8416370c32741f1a8b609844b441b586e211f2034c2710be6400465380bd05fa2174432876f0f3a1ef43cc81b5218e0aec15f82dd05b64cb4034861103e1239e0bc938c85fb217c17e48a3876a1f243e58fe10376228c0dc48e5874a3a8a46fc86f10d606c21b9c0d706e5236e8e587aa82830de40a04601873a0e520d3c8db034e180246dc4050822104c6fb48cf9c020ffc6fd4809950a202455248c58aba3e7a013c0270699131628a875b09891a3e13883b50f920cdc3e487cb1fc21d8c94b9449035a06ac03180c3017a1a3a39cc6230e710f1e1bc83c6917f0bac0a991d49173135c61748b5942e0daa459c7610a2a296a422c8450861229ea16886e8ee305ac3b8918e914b171c012489ba37621ca404c1e914e50a5614a880905251d4606b84ca8d1f051c3474365875a0d943a88bfe91270dac219488d8506083243ec8a50765214e0f48b069063071c552482b838e2b62411c0a32179208607a801e891f123c8da403d9de200f240ac55d2451204e04c801e86cb4efc1b28b32807b09f401e47fd82a2055c00f403d904600f23b6c76d231d1f9613f91f88ea30da457f41dd83b607743de44ad895a473a39ec5c3019a01ca371c58f0899059e0b383b28437086c8c746d983da0d8c8a546d384de46e2335c4e923f91926894864381ae5032312c35705b220aa30ec05d10dd06463ae81911c4d00e634e80388c1b078490a46019f4e103470040298052285c42145db8c4e16a421d82ce8b4737842068f468aaf03c400f454f825a18722a0c5070ec21d8c3b5886b101e21a490794330a3d1386141801e85870e6c0d083a705ca4794a26831b26264a9c161809509c1086e3ba8875043514fe1c4837b063914863c887f289c3264473740db84fa233a00bc22511ce) (ReplayFast.packedGroup 6 0xa52062c1c3018a01740de84890e32043c231852516ce03443f2867f186a4de4291868b027a4a2c72845258a12209c61644898b0e2ada237c525033d070e0de805d091211bc3a08509076a15343e484511fc221ac0dd80d7038645723a0c46f0e8223f43a9cafd15991d0600289eb1faa2a1a38ec0b925f511be55d846f11fa19e661884d3187111be002846f16d5122602e867909111c6628488f48deb114c2a64489837a017424489f111fa19fc0578c2a8cff2004908458190ba219c7f08731108206e2244c7e70e6a21bc40084530efa2ad2237c509136a290a062c46f0a1212242d680c518da271438e40c580ba27c423784890b5a142408583b50f921f2c7f087630f2e06ec7e480e301ca4ca40d6812d006e0efc0a7874f0ea61c643a081d7265a0312244c05d08de27c42448581149218641598c668c3313542f8c4d918991606284810b0a9a0ed422987c91fc206ec06b8001077e0f9c4cb916f1145122647e947a88df06f402e846f15a619e455b446f837a11b62368a4908dd0e4e1c9862888df0ed43e5885f265252242438acf09b246a455f446d957a0fc626c8ab285031454231921a80bb01740de8029151612241408b8f07e211bc0e6846c88df26049f98b8c88db00a45068b9908b20fc40de8a8b0a12147c40785810f8611b42378b930a020a822c0c1bd00522a2c2848a0d173211642448281171e147c4078763035a02ec64085ed07e220347f0918f171a0e7c14586f512950fc60148281171e0fc4244c029091200a41408b8f166e16040e68a0c8b0306f401485e915150a06014828109132e542668b90850306f40148a8b22fe0acc43d8b9280bb01740e68029173611a45c7405d80522e6c506893700522e6c0de8a8b247e1d8443584cf172a480484484d5171a1a647e98b92805321240de8029072e0a042c08709039a260400282530cfe01742444581839a1604140839704a623b49f984cd173d160614081cd0a0e0e5c12989170a3e2034407886b1ab64b1454643f1839a094a140c2810c5607341f885090b0216dc50a8b3f1276206c22a8bb68b6f0e5c4f781ae8b0316042698b3c8b030a041f88509039a1c24400870109a61a643738e4914250fc60e68a790a0e276c924845515210a062c081cd050214242f889fb168a2cfc22c815b0a3e16dc3d383f1021d17c628485f10c32286c351c45517791866484882714250a060e682808be3142428f853b101a203c4e6876310be2e9c0d686f9051e0cda140c6190a12200490790890b16241c4fd8b4508b21504305851f0a6212d40d681ab139a17c401b8147050215ec401461989a6131c0878a130bd31424210c421247d160653c8a990a0e24240e689da86871184969834322b90a0659c8a0f228a2e9a014c849037a281c3b485810bd2186414085e905660e6c28d871300521b542c38bc480530e6c35182e5030e4a9c01446a38f4e2e8230cc1bd1092281c3b485810a120e6c02e886f0ede1f2c7e48d3b076517a61598509073600142f4862b0d46186417281af112e285230cc619141d1a8e9f982528bd3146c38986d513f100a635a88ff01ee49fc4c4937d103a0e0c0144581837a2124503876907361b1c45e8507144a2a4c0ad93790d1606bc99181fb22a20e241748a8d28fa477495a83b3249e17ac2ee85610f9218242f4886b004a386c2c086a3133528962698a908ed30e6c5478a65175a1a2c8a887a70ed127e64fc8a14940f21240de851b14e2281c9bc85230d16393c5128973047a0222512c713005a2cf48b78bbc940f28944248a71140e29d454a8ae9178245fc7f0886b0b563f22574c4c709a62ee254ac95d05662cfc0df8ba094eb21245038a71152a29d2557c4c7021d29d653a8a14952b281c53884d3142629d63158618940f29c41598a0694e329945d687a7175e299e2668baa94cb134c5d54a25837a21245478a7922de2a6451282b3152628ce9bc85231c9e25cc11ec823014608f49304a25951e29e48b7861913b5281e59f916f178927e647b8bc492bb1ad40c387f90146173c9ed91fa909325740de8849153607344fc8b4704a627f62668bbe93f32874284924908aa2efa4fac4c704a521264ae81cd109206f44fa84d9167927d64fa89f9099e136408784711426056c3ee80de93f327e426a8b3e93f3135450a923f01be1d8436493f693eb1364548495d92ba2ed41598bc700022efc26686291799257623484d917551cfe9718fc903760acc973854e8e3b1cfc26a8fe11f9206ec2a787630ed61f2c434871c8a9f018c2a781aa82c714247f08d3f1f9206ec94a878302c625724f8c1bd01111ae60c386b906a616a426049ef8702505a4e6c80f072e4b124aec0370159245e4ed8459153106f60e381bc87e32034407886b10be356c8008b38837b0fc40de891703922e3a48bc1c91422245c28389cd16761e3c1298b9d0d52257496449cda492257622a8baa922f28445da850709aa2eb448b88491675245e0d0914501be49245d9866d08a2146448b43f1838e0fc40de89ef07e206f44ae81c90fc62f8a4aec9cd000a0fc40de81c917be131c4ae8bdc939b0fc40de89cd13df072450f49e7899e3002334c66905e127360e483f1037a2d242839249068f11545ed426584ca0d1c9fe418f8a3244a40c7864c93931164640851f0bd6203c950934492cb))) (q (ReplayFast.packedGroup 6 0x22744038297135d0a1608c83bf050a0ed4a3d4285839a52420ffc28503fe0bcc2928563200245bc42e8867130a3f8439885da8af7153ca2445639872158c8bf45258a12131c2bd900122de14ec42f8451021214922bdc3bf09a6131c2bd83b5187d15ee2448c31037e304a2b1c1bf0842306a142c119039a14241428a550627209c5234285898e134c09887e1149907fe28d870d125e51ec8b786190d1e0c4a0bec62308c2035c8ae810e8233158c0ff817d0216158c08c80130af6043c14b82848ac705f42b1857f05e614242eb84590a3e20344078fe10ec6217c0d586f7090e246c2edd4490a9e4a5a2ebcb7d09a62dd22bfc8970a5e2d942698b628ac705f42b1852f247e1d8c3b08fe10a12492422c810b0af6043c8c784c711ae306a2bdc5e902f9158e91f87610ec6142492488970216158c21f810e8ac73f848c784c7180a108617288e482fb004c3f3923f0ed621a4085842102fa14bc009914515fa16020bec10b02f9122635a89048843004c00a94c7091248fc3b0876b10d621a42b183a10842200c56784d3158d158e2448fd50fe1108611294da87a3051c0bad449015a4a5a00ac0150842056c1e881750ac6043c2bf8397109a51022b1c17511111086a48817582ea04640ad857a82eb04640ad8015084205f41cb817525c25104336838b0ac61706187810e8ac7133c5b0876d0ded10860098a8909b229fa08cc11902fa05d40ff850900261084142810e83ff07fc26a867e82eb0e5c2b1801482330f4400a808500261fc424483970742037c08c866d01ae066c0ce81750a7e4f121c8c3910ded15ee72492e084f715ec13d456385ca511a270c4cf1d2d0f461d6817c872319b497042d59fc2512200ac51b002641ec0be83a1002a36aa142d4c7098e133c9f98c1c8403533c2eb40158026146c83d817d002a51120bec51b0026074a0bac3a505ca3bf49aa90b90462479471e94250cbe000c41d83d08027071c97281c90752068428d8013020e34dc9c3933d03361c4c0be936d02ea078434190c3063e14fc9ae88c9059505f669b817d02ee4cf49c393350a32041c1d481a11d1e521c270838906f60e441418285115e14fca2e94251ca249a410088390862189c2ed85c0802707240098d37266a4e1c0cd86bf02ea0b5418f820303c2158c40d42d5a66a0724346881a82eb34dc0be93350a32041c1d4844f108620d47f6888d05a9004e1d48013020e34dc0bb817d290e0dec3be401383920ea40838d37266a4e1c99e817702fa05d427093f100260e241bd88af28ba393c9a286111037043c28d9471099e131c74b8fd516fd204e75884a71efd201e34e88dd21a6218c3b0854e870b188c1c24803a40246a4556452190be1be437b855b0f7a15842ee85208fc31424800853b10be10fa3b4d3f3187d0c561b5843084031a0c18a8768824f3db40938de8813f027c100479987120dec3cc454b8a961baa3ccd4cf25611df69f884e1071251323b4d06707a1138627093f0879b0e2449483cc87470e8c7bf468d8d1a1a140f045b98b7212f20bac17524d11cfe29e85390d891c7e28080f501e20dac425801e8b032b348008a80852737542a740c5818a0a4c2c0471d84e2400442e886510ce1ef43cc873105ae4cb49f081aa8b03073408742938b020a4c524846102121b963b1885f035606b437c87690ded160606281cd0b0117c634785f118cd1a3e26a84d318b519fe26c8b6e8cc7153c0dc458180ba0a4c52480050a12198c2c0872912922812331c67f0cc6134c52646638a121e14942458194aa26d45be446d83be11b21a1c54103550a4e062805d037a0a4c0e683428aaf02744094343800a155c38493250f4e4b4c28a84610686077ca5892f30c9a394c1f6802b0861155e3d389ad0fc61d4a149c1cd0525148e1b591f8852700141cb8a4912da122406f923f018209c433687610ece1e6414981e726220c6a236c6530caa170c01542df8a121cfa062c0c500ba11b416f86630dca043c23585230d161404403813d19da339427c8403088e490403d85568a4711ac291850908d61c7400a85810dee19b40168c4916e2267c347471d81460ed43f087cb077e079c39087970e3a2de2372c6e50e3221bc3b78ced14a11b9661a84d31859198e16f846d018a0174331810f08d61b946cd92e711751b96087846b0a4611a44e58c610d1e2e12331c2df0b590b86331865485bf031423682df0a2a296c8bf42df818a1c7c363805d08da11843be85231006257440d8b65180a0424138876310be1e8c0d581ad0dee1be417082df006e1584372481b84420422401c80309a628f422a866490072d8c51d917b02111df623092d311fa0c3c475800510051c7e23680c500ba1c7c230850925c606ec7e480e502124b9c2ad885f035606b409689990ded1c7e524947a88db03140de846d156e0ed495694890f9617ac3b181ad0172086438f8ac888db06f4062846d0f4e1df2401c02b25311df606281bd0efa11841da87cb0ec60efc4e387e1035a17ac53747e79502134c53f4769828602e42f587688efb2ad42698ab28ed319b4a72843088db11b455b94c70e830ed43e587198ec6217c46d45238ace094a244ca8909aa2a020e1c4610859031602e81c3021e031461f848917060ed495683bf0bd6516c62f448984e20ed43f087cb077e079c3cb8c5f0a02) (q (ReplayFast.packedGroup 6 0x113a11ec1971e820c147434227908e1baa0ffc15907b6126a0b1c4cd18b5057612186ec82330d5c3ce40ef82320724077850702ba2d94924845518550576283815c81df058c0de80ef039204640e38a15140a28f41da82710c4a1f2c3d18a3105ae0e9c93f949082c74cd4077c11901de07fc0b181c9037a2eb45b2850704e248fc9b3876105ae0b644358c051ba61c020ffc0ef0232058c0e48b650a0e242499e8c3882c703bc08c81c7039228f2077c119038e043c28280ef02bb3f54726845516dd03be0ae81bd0232071c50a8a05076a09c407787c90f7a05fc1d381730f360dca0aec119002605747ea8b4d01e64b945ad415d8232071c0098a2301e64b945184119838e085c5579335037903ce6ad8fd7015503be51888a71241004e0ff80ef05e603cc00980c5037a046451984c7044d04661798013018a00a40de80ef0232057426680f30a361c4c0b1868b0dce1a6458a8ab2844f133455f41ff85e6004c0de808902bb07340ae4163893e131c14285810be6184c31a415d872e0bcc0098029023209c407780f3018a14140de815d0b6e06bc16b87c526ce27aa0aec2f30026031426384cd01de06f455f4119823203bc07982f3002603140de815d14fa161c54384c714662a020aec1cd02330bcc00981bd0a36074c07782f3002606f44ec80ef05e603cc00980c5037a00a43f18a870b6e131c54040ef823203bc0b18325044e0bcc00980c5098e133401482710a0a0b3437c85f50bde0574179801301e603142828c2b1d1e0b440b081b921a645f43b786a50d42156c30e87a282c703bc07982f3002603140ff82271466131c0b1422785e6004c07789f083ff0bcc00980c501de131c079849f0a361c4c0b1815b0d163a3c37386ed0b8e46dc3bf416382c605761da900d05cd03be478811901e60bcc00980c50052131c0ae85b7039a03bc9f98a3082bb0bcc00980c5098e0e5c08c80f3005205749bc81af03ce0b5c0e682710f461ef43b78795231e47149968a3682bb0e5c077871d039a295208cc11905e6004c07980c5037a146c47884cd098e07fc0ae8b6e83ff2d8c2c38b74827b2384962411981e60bcc00980c5037a146c09e8119052605767478973047a074a08cc13d05e603cc00980c50052146c389829302321a2c74782d124861b9a09ec2f3002603cc062813d0b6e0a4a09ec2f30026031401481cd02334fcc4ff93b916bd03ce07982f3002603140de819481e70bcc00980c501e6127c2d683b50f92077416f40f3839a0bcc00980c50052133c26680f301de293a079c4cf099a2dda077c9b3238900562678a44802704640ff8e8f0d16004c3d3801505a203bc079813c802b004c28d928d0026146c0ff8941002604640ff8e8f002a057415941ff83fe005400983d108d2065456a41ff802a004c113810b039a0fc40ff42298e32203a113c3d1002a004c0878195899e13345634015823200541148e8f01e60b44077868b00261e9c09ec13d032903ce0ad868b0a7e03cc11391d105960e040d742d181464982166c85d10ce3f8439882cc84530464114850905e6056c23f92e10cda1bdc16882d510b90b9e284917f05ab09743bd42d182b61dac4348390859b06e412ecfe1037607742a74229823200540e6815b014608a42d692e308dd03be172822505ee4d548c3801f01de0a0c67a4229802a028c08c815b033e058408c847102b61dfc33686f705aa217200ac51b0026046400a8e8f03a605769bc820302b61a2c29f815d072e0e840d782e905ce0b4200ac0130a36074c1e683a1072e0cc400a85090232056c28f84510452217437b866d0df24ddc18e853f0bd6080c17480970ca20974166422982b608a2198c80d002a04640ad80130a36074c114c3a1072e21ac7f085df084a08a419843d1949204621e6c0130a361c3449a4331879a1a1429f42d183c206a416842b394fa27844458aba8527131c9f98b5a850b2b342638ad283ff2af40e689ec82c74fcc60240eb912e058c0ed83368187225c28483b526521f243e58fe10ec63f240dd81ad00c604b406180bd029e03ac3a1874e8233004c0ff87e7056607fc08c82f307a20cc448d829308d21a645bf8b6f099a2de424492d316b617dc37b86f90cda17ac14286e8866304640ff82b307a220043c283bf09a63f241d9816121121a641988efd16b10f461e881cd16ca20043c29089084a512434c81611dfa2d5c8c78b6709824df48fe43d1940a280426a852f14150ace0ff83d10566161c5be43d183fe04641588421039a2dac4888b650a820d0c3c281ad02960f42210c11903fe28142698a0283ff14940ff8119002610844f281cd156a141c8bf886b0e06182455f84cd159203e4977442189a6108426a89ed0a5e0acc4f0452583fe046400985250b02279443481cd0e660ed455a4525802604640ff84d3135a10860e682b315650a162e785c90b861e6404b897683ff046400981ff050a14bc2848525084215fc8bf8fe110d63f240dd80d7037e4c7c844920f094e1824235915d182d15fe29782f3130a11ac61584cd186a15fc372876e8aff512494b83e50a9d0a4e869886305264222210ca3d22fe06fc2108a308a4b131c26988010f0a0efc29283b50a5e30b42b1d20f0ea24a5a292c52f01110a1608c82850a4a51ec8bf81bf08d24c7c60e452585e607341d0801514ae) (ReplayFast.packedGroup 6 0x1740f68bac81d7005428d81d30016035c7f380eb002a004c53d82171502292454184cd14fd03ae00580d703820a4c075933e852701742838271076a4ca47f887c90f96185c435879b0f7a386c15d83350cba04bc29041c181f2002a075c7630356217ca4180eb0ded05e60bc88be8293483c30481c08017005428d800b03a503ae17f879c815b0b64a10918e8017052400580ad149216b2056c015001602b40a480eb0506141c0098a4905660a4c2668b66856730b438c829590de1dbc84484a703710a4e524846b0e321334437876f0f12203c5d78bdf241e4a5c28f860905721044209844b1086208c58881e904ad0a0e5598a490453133455b41718a92108a0a4c00b0e8202b2075c229015b02b400580eb12aa292461f40eb815a002c0b8814901d602b42848827036325245d54149815a002c0a48955127230fa0a4c0ad001605240b8c8fd16ce13345b1414981d602b400582b10026042c0008171068640042a081ad006e05140a4885c82eb13349f98c0282e32f6c26683e717bd05267f081dd02e903ae0568015018729f455d85070a76114c55940ad801602b40d8800b02e2030c0568013029224e45e580eb17f10526266814901d62ef2056c0c302e202b428486f511ea2cf2056c00b02e2142447a80ac836300045ba84cd023e2e0a061c0c302e206c400541db8ee6058e2678162836300040ed81b1056224b44e284b883b706c426682b1134e12e20d8c013029229245fc4149899a2fb2061c2b102e2002c05688fd018602d42298b70818702b400984cd1696245425c40ad8a02142423f810b01860ed499487c90f9605240a28fe10ec61e5c7e481bb035a02b40ed81d7052905c600580150b0e000456284cd0c522b4a0a3ca9f099a2a8a005c00b02e209d40a38b6500262f741418bad132a30d4235851514b606c40844283932a22ac61a41c5838a0f1213ac015002609ce54e8217156905c60058147187205c461542279fc221ac0fec5ab289105c62668453186a132c1ef41478016005400984d3098e2acc23187ed07ca30b2005c1fd028e002c0b88e0f25ce06b423380b9078a2b8c1b183b305261f220b8c013044d002e139800b01d703ac28483b525ce1f2499481ad1fc221ac0ee8149028a02f47e481bb0e02129c07283232241002e707800b22fe11ac2848fe110d63f243818701094e18248ae8bc081d71894075400b88d6042c13a800b0ec21f240d691eb259602e41e28b2880170ac431585091fc221ac7e48701094e05c496584d90fa2002ca4941718a123f840dd8fc9056218ac0b84275856218ac284810b0d8e4fa48bf87011fc23f240dd84a702e103ae05580eb0f91046616c811884e7004c139895305bd09ce31585090216134c2638273076a09c43e4854d2652116c7f087f51f9206ec3ac8063066e4482139c4c709a618ac284810b1a36147c8bf800b9fc203ac005417190d6018c38187010b1609cc3de8171066e0b743af427384e609d41e4400b8a123f2400581ba82e30cdc3de82db02e1051e0fe81470506383c8bf82938a123f844358fc91c361c0c2538609116e2de2141c1fd028e383c284810b0526118c159828317890ace4dc850905620ed43e487cb1fc21d8c7e481bb03560f740d6429383fa051c284810b076a1f243e593291fc21d8c0a481451f9206ec0d6855b11ea02b2005c06308b61fd43a187590015051e0098147044f2d340a5c4d31695051e2848013028e2fd447a80c2828f1424085801309a6052c47a81468297134c0098bec828f14241da87c90f964ca47f08763028e052c7e481bb035a253c05641fd802a004c113846b03fa141c10b8a8104522a4c141c3b504e21f243e593290f7a21ac3cb82fb0e06137414a422988d650d439c86230a2a087a113c015044e383c2c38acc844f004c0fecaa109a62a7a0e2d1fb0b9e07f209cc15f034604e20bbd42b074a239c00f416d944248fc5a540ef8a02126424d847507b6071200ac015038e03bc0d085c0820f14040d08517030211c425e90eb128e1bc442d4015802a03bc0b6810702ee11540e4874116c5041e0b68015044e114407781a101be19b40008106844f0b0c0b6c015038e07240bb8227045203bc0bf88bf074e11440ea815982b20f6c4ea816c845308a42668a2e845303cc3394227a67a06f20bbc0150a0a03bc114851e820f07fc28c8403132100562828013020e0724141801502ee279c11384cf188d05de0bb92e5056500560e380150526133c53142938a0a23d42678a1d25ca28e2141c1c9020e141428d871305060a4c1598b5f1faa302a159c9090e762d5a149c0ef093e05fc1d3817325ca22fc0ea8103037a3d040ac88131d62067c74386b3094a011c18083f31da50a0e0e4851b0e26041c28281c7050628dc521817f110a3ac2141c1c70b0e280411ec8271475089e7ea8ff5171505de48487e30e762cea083c1070342072428c80ef064a1404009851b0e26354411e866d011a1414149851f08a2174a083c1a1038e072428c80ef04c20c9428280130a3606f469b817705e2041c11389e71212133c5aa4227943e28ac1af81ea820f07241ce87131a6e041c1d481a10a3209840008395050608340ff868703c2113c9eb8226852712ac40642859d5212947a6423d9aa2068428c8261093e07fc7be8927047a204c9ba86c50b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f8443581bb241e035c30487c11c3e0a82117cfe110d623cc0dd920f1086190a110c039002a146c11080f9038a08bc068846302561c4c051809d057608cc7fc825d0c0a10c2117c015007208c4110c22104521424005810b050209cc284805d045e085c28f8453176d0a0600a8039036e088428d92e71b361c4c0d586f70cda121c0168c4c84e7228c1da855b0f9509761fc84c30d2908be4078763035620347f08fc910be14243e986f7090e0972114c015007208bc0e280f904fa146c114814181a2118c389812b0576028c04c809d03360674119893d1ff23f6c21782a509d60502118c1c501f2146c06884630a0204ac3898d2f0146026404e8233127a1a040bc860c838b03e413e8467245e188c0e2422f838e08bc1148ab504e6131c0624229802a071c11780d119b20c3c1148ab2845f00541108281038e141c7268753076a114c1df8abe84430054534945a815f008c151403d90ba219c7f0873103761c540d64039839a0b4401e80391866161c62d4039807a02bc0e3800105a6133c11082d7007230b4496947a844300540e382d304fa00041d280db279a08c4117836d22ee0d1416a40af839a00f41688507015e2efc61988f518b502be01e80af099e0314234897f01862f6a057c03d038e0b4a01ec1cd0a0e005405782b105a2042c26c822108a6147c406880f102e3f843b1873305b61d5c83182dd1a7e0ecc43580151fc2109483190ad058e21ec3fd8c3b007a07b45f242dda89225ec49142db838e02d455e42218002076c49685f0815f073416884d9038e08845da80af188d0886283800105b6088402e88f503b618a42f84221800215342298e0f0442319a16dcadb157a23d454d42d788d2300a16ac46917b50b4e2348ab285a306dc00a41c5874a0dfc8fd81fb03890a8e3fe82a28597031c41042bb822609f41cd80d1057615dc80481e10d0608ca15dc0f904fa0344231900924290a0e28088928213172408440bf8a3202fa140c46b0acd063e99e818e84ff0e9c169427b81ea0a0213bc05d172d002e145800a818b0bcc062413f827e19a213ac0cb04fd00a61798028818f031c3f2414b80923fe4245807500fa41f2084c63f10f102fe0d08926802b02fc13a8171021200540a580bf0016142411e851f08b22dd438c886f03fb1dbc0fe423d844e2032084c14b04ea002c5014015829600540058a7e818751bc211400b818602fc13a814b0016042491f823d0ec1088631481da8213293c00084cf0211002e0a580c3001602fc00a8221247e037c3b0866d10d609dc38493f884ef48fc3b080010c52089c15d42218186002c05f82750296004c13b870904f6173c37582210dd909ee51089f32752232c5728a2f10de1dbc24e81fd021d09de05f82750186052c5268a492002043c113885c847b2924113810e829709d411e41098c5204c2061c0c304ea02fc5248902818709d400a81090016030c0a58275002a1c242e786ed0cda08f406f89e2829709d400a814b021327b40848ac68297004c00a800b017e09d40a580c30e124ea411e945514d908f605f84cd02e32924087414b953e04244ee40c384ea0054061814b0a0e209a0a5c9eb0213115444340c38596278a05fc10901860054540891b00262d3405f8b7f099e05c205fc1090186004c5a68275140a02fc00a8a8100161c240a58b3f0fb609dc3b7414b8e120e843c6940106f617ac2ef814590ba1be205fc0c3002a04245408275140a14240098b7d08b21ca428f84b5101a203c2f68b4d10be1bdc3b18a05123606b40d580bf0176051417f8fe1252e09ec3de41098186085c009814a818708f40618275002a004c14182d10a1248fc92487610ec611441138109021d0b46009801504ea030c11e82831446295c80784cf05aa043a141c9e5154248fc3b58869062108f6061827500160054009828305a2142411e923f24921d8422a8fe10fb61c2495285eb28022eda11ec50904790b46550923f0ec6203c283851f08aa2cc2141c9e50506295438482d105aa1bdc336802d148d0b56284885d10ce3f8443587c7252e483c1e1851e85a3043c166c4cd148d0886336869904410a0e2848312847b24249248455189905b634c923a818705b400a801309a613542638ac717de08f4061416d802a134c263800b04ea004c1418709021e31f40b688811fc221aca24908902c21a6437386eb0b921a54330914e82db004c459816c8507134c10b82828597222c56242c395221f8c56242bb92e22474560428397da28842078a9e84eb0734005423d8a1207b43b1880f087e147a110c9570ded06c62538862812307a404840eba63e2172061c5a109aa1364624409186b20c22034c4030a6a2462005c06901d6002c06b80c30a1202440dd87190edd024606b8090818703ac00a828304e9024600992970ede3f843b1885f035a02440f68b6526e2507c37c409184422f72034c0eb00160054009806916d62aec5f18509042e30e4048844114850246149800102f218a43b48c0a80d303ac00580d70186142403482bb12ca08f2034c0c3002a002c075806901ae03e4149800102f218a4a4e80910361030e00a80eb018501a6009827300d22d2410b8b6480d3035c4b2806901f22492034c50905860b2c4c2806917590b2e95181ec858714245ee878503750aee50084590a610a4e231871e8383) (q (ReplayFast.packedGroup 6 0x541d4803b073628e436a80dc8113002c0098039000a036401480310a361c4c04880890d52133c964845902ea055462340898a36002c009802900621c4c048827d0072001400a83a900760364282839b0112302a048c00b002600a413e8039000a00541d4803b01b200c41cd8a2d1ab6133c4008a450daa28f2044c4591902147c2f5880f16161d8c0d680b9055a000c985812304ea083469b403b87361e3c72d817f0b76368c9e94015801600e4009802900620222005c039012200a400a80d900160e643c681c912ea0652005c0910052005431580b501761b1c9d780d9001600ec2738015007600a454e8347038102ee00a80910c0600a428d8711280102d606c803b099a2882048c091007600a400a8005039225d40a340918076002c06c8091106e2f8a048c09101b200ec39d84cd17b5024601d8a1f145202d42298a20807700e40488029002a036428284cd01c600ec1cc878d039225d43d7880f0a3e1164562403b812203642828029002a09f4002803b0c0602ec0fb93e90fa61c04304851f0d32230c228865311c63a542e785c30b921b8403991c3004a0ddc1548551068102ee00a802901b2133428280bb05664ebc55940bb9386036201dc015000a038c06c84cd0a0a00a405d80f3112e1cec3e9851f00764b9460940bb81b2133428280290176140461884590a3e2034407886b044e217c1508d5b15661bdc27889c9091a300c0bf866d01dd02ee06c8505005205d406284590a3e203411380ba81c7036426684c7002a00a407181c912ea278a071c0d90a0a005451d80f303ee4fa43e986091c36147c461869908a2161c52686031d2a194c2e185c90dc200945238e39145d02460718029002a036400283990a0a133c26689750f5e21bc4078d5b1112147c22c800103b62b1c60a86030121038e28d8711005200544c580d9002a001407181630e7616b2071c88901b10376518873b1835031606c84c7180a03140ba86a908b24b2205dd2e528e902460d083a504fa0e6481b839501a6032c175812307a6007a02ec66d012100a605d805d005214640d08159002902ee06c802903920054282805d0052146405d81bd098e2eb407982a503ee4fa42308ba10c121c041d3817f0c9a230c34c84e506a616a401282c5031d017602e80dd0176042c15a810f01c61cec2668bbc81c702ec53340dd817600e450d85871421036601c82a2817f10b41ed80be8177017406c810b0016005412987e30176036400a80290a32068406e81590fc6042c00a895504a5037606c810b002a270c12940d9805214640d0801501b20374071815988c2180c4a640bf800202fa071c039005206f400a825301ba03cc28388f5146e1f4c0b9817f02f2147c0818a5908a2056206ec039002a094c26382cc81b300e400a867304a5031601c80150f72094a02ec1c9005300e400a805d0052094c2668a9080530174014800b002a094c062860301b20e640ca89810e1233441c182ab017206b43b0886b1ab6133455540d98c5602ec2668ab2818b017400a8253099a278a05dc4cf076a2c5427387cb0d421a9425081f724a2185442f8763035a1bdc37c855b0175017600a825300ba00a438c85090529017601480c501b20aec44b81bb002a094c1cc93f300ba231c5d040d9818a00a415d866508aa1f6c3b787630eea21d428487030c2a0384431858b0c12217c228801504a6180c26786a109421f0c06c86530e1226f40d686f70df202ee05d85610d5503664128c2a818b00a415d801504a609749f98a311302228451e405d899e131c5e3403b88aa2b12014c2a3007600a426682c2807700a44f589db0e6a114c4f140298076004c1cd8029018a01740d884cd27e6036414081af05ca304a06cc7db098e1dbc9f9801307364b1460d405d807600a4394802905e60314284805d08fe47a43098d1d02d2059439a8453112a1bca02ec01305160314014850923d2184c43788751a3a1dd40b49297098e038c44e82b6807706c401d805d05461a8c284823d0a3d017615181b10076116402e85090a3e4b2429883df101a203c06e80d90c163f84a2484a90fde10643b181ab0ab61caa01dc1b10fb61dd443a920f01c2218c9dc876f0cca115430a86170016005412986a117da217c37b86f90ab600ea0d8c1b10546133450941b1854606c42668a4c836314248f48613129221bc68e855b036100ee33d81f9007506c60d881690f250aee4fa8014856b001400a42a5899e27f2151c25300290a06394816284e7077c329425d893e146c27042338b3a0d4a114c829069243aa110c62301ae468204bc5cf0dda1bac861868703ca025c3274211856a084210fc5f901aa348c1e0421185b21dc2033c12100cd071607c88aa828b0de418b4011a83609944608211002241520a0c6230e7203e410f40e58b92195a01cc1cd0072005428d80e504fa051407c81c50281070613e85090a3e1d1c1e5880e8377017410b8bac82eb30e42638c3e81cb00540db8145044208a428480e50a3e270c06286790a82114c3f640e5901a203c7f0886b03ba1d8c42f92972892422490781c1035606b437b86f901c6039409686590b16185401b85610c1d051600a8221045200043148463036e516c2f58509028a06ec28f8175185a114c61f41458a1208bc0a242319fc221ac47992970c92483a0ddc80d101e) (ReplayFast.packedGroup 6 0x4843e041f188c603e427481578242112207fc3ed098a167c9ec40f981ea0344231812b039a03e405b851501fe047c1308156823f034466c846303e225a408f426188c614e447586b107da1a5408f93d90bc61ba20abc1b70e2e23f405a411f81a2047c21840ff81ea118c06881cd025603e405b8515036e336413080ff0e2e02d207fc0f508c603440e6812b01f202dc3778cd908ee446407f80c70d5a26243ad8a6911c503d6068846302ae0e6c15480f500aa504207ac1cd018e034414980f501f2118c0ab839b19b2157c00f8319038e45b4a2d817907560a72154c0c701a20a4c23181cd01fe29a4218429388c604ac0cd85571de2525c3f584eb2156243485a4157818e055c0a88557059604aa0edc0990aae3bc4870411fa2da482a07fc0d1038e03fc2808293216a25840bc811f03b60f6a07fc0f9054a071c1a280d101fe45b444f82a9064617ac4a140ff838e0d140688463086217ac07f9390890b0264051823888df061c47f8489271e1fe2117c0491ca508461178211154d0016002891280d70014035446b800a1572234c00509e5017e002805e840f00141034061800a018222ec0050b5d01960028064801b0014006445b800a4f2a22cc00511b1115600292ea88a700144b7444f800a22a2220c005146910fe0028a18884b00145a14423800a2a5a210c005127d106600289ce881f001452f4403800a29021f8c00509bd0f9e00289b087cb00145d243df800a2f5a1eec00518210f6e0028c0887a7001461343d1800a312a1e6c00514a50f2e0028aca8793001460c43c3800a30da1e0c00517850efe0028c64872b00146284391800a2b421bfc00518790dce0028c6886db00145614365800a2ac21a3c00515490d160028ab88687001456c4341800a2b5a19bc00513d10cd6002898c866300146174323800a310a18bc00518890c4e0028b50862300145134309800a2fca182c00517ed0bfe0028be085f700145ff42f7800a2822178c00516b90ba60028a8485cf00145b442df800a2e1a16ec00516f50b6e0028b8885af001459542d5800a2bfa169c00515e50b460028ae6859b001453942c7800a2c1a162c00516250b0e0028b24857700144fb42b7800a2c7215ac00516650ace002845c855f001453042ad800a2f3a152c00517610a8e0028bd0853f00146314295800a3092146c00518dd0a0600289a284ff001462c4275800a292a12ec00517d5094e0028bba847b00145b9422f800a2bb45fe4211800a072c5fe420d8b72187c9ec41fd8dd21c3a0fbc2f7035107be029898683b7001455c93f31879070637786f1004903360f792790ded00a60b980fd0206035c0e383a703421e9400f82eb02f2239c6708699019a02e414f846104da3a54042819d0c1209fc087850b0dfa21bc439885f0e9a045401440cd82e6040c07e87a5003e0bac67083a711ce169c0bf81c104b606741548e6d019907061d381a104da214414e83211ff61abc38841bd8e2202d20ddc005148228d41ab8a2682cf0014085816682eb00140858c2515ae2ff410b93f30b82318a0b3ca97174a09dc9f98217021e18a45e141498f6e45b205bc005007a071c55c8bb1187a14345f080b70c2647a44a4871b10de2da42f5885f23da516c61b40b7800a00f462181b7016d02b635480ad0422086a05bc005007a071c55c8bb1000a2da46218be1187a085c46f8c370e3207f2043c0051d3a311201ec00502ea073c0e3803d17ee2a94285916f01b623d45a8827720c645fa01ec005039e00f40ba81c7016e4fa410b916f029203e4043850f241e1c0430481bb018e414c1bb81670f5e4f2c1ab876f014623a460c81b900824b720ddc00516ba1aa45c04087800a021c5684149800a06c428788f50e022f243548ba4816f18ac38993e922de06ec07c83a5037a001443e814906c602dc57341bd800a2b44542850b0e06182482941bb8362143c49987008363001456893b1152d05d600281cf038e05d45fb8bfd154a142c23580db045e45fa0bac005039e071c0ba821718ba22845654195800a085c6254175800a073c01e87410e26315ca45802c82d308c43e440db800a2fdc55293f317ad00f606d8169039e00146358005007a45bc637403d800a142c388882b000a00f45ff4169800a191c0e78c1f17ed036e0028169183e036c0e78c6a81b705a460f81c7000a142c08581cf15b22e244e886cf1146309c5e880db20c603149ca416982d200140e78bfe82d300140e78bf712b605a201ed3e9241e182423386530bd6477437c80c5014600f20b4c69b0a16473c256886f10ea1d8c3ba88310cc6218a0b2d1bf003d058e0b18f9d1f261b447e141638cda1b247ce86d71f2905660028c45117230da0aac00516a216145bd41478b46105c08d40ef800a1a4c46240e3800a2da48578be081b33cdc798840b01b10376002880881b3001479b8f311cfe1f542429044818b00141b28c4517c20d9c58940bb851a252a014c0050052289a05ac005102902462e794512326430c2a540898a2613ea043c0f3156100ee002808680730d6c4a24029a3da294a005c0050015005600282ae8027026c11590bc8017214c5ae40058052002c0098015275e002c00980d90a0a0a2c179808908d2001447b84e6800b022406c87bf001603640098089098e146c01480310e2611a413e8039000a))) (q (ReplayFast.packedGroup 6 0x11c08741598b8a1f7a09ac52927b101ce2f185cf00e504562359302820f17fc581802a81eb0e2417582a70556013409a407784ee07b41e0405f88060f3407a814d0621011e0e5810700ee06740e4802d038e062c201845d00be041c02381810a2e04540ac418b8316041e0e1805f039200b40e38029008e0644188845d03aa041a0c8c1c302e600b40e39335039207540c882a307ca0c2c1e0419180520ecc0c887cb04f20f220c8c3b30f921f2c01c8763032107560e18173039200b40e38029008e060428b90eb238e0fb48ad849b02861e0a0e1ce81070e05cc0e4802d00be145c0d0877901dd01de0c08077033d062e03b818a832307b41df418b80be072401681c70052011c0c0851707661f2c42f818b055e403c188418b88ba0454083c10701724a52083c3b30f9645ec0834115a1d6471c24d90bf0876110c3888ca4820f1184218860302a901de08180fd0392071c016805f0052010403b40f580521e0a02fc1c70392017c01d840301ea1d7417a915281eb017c01681c70302110410380f505ea067a07ac1c9038e00b41579335087e00a407a405f839200b40e3802900be3a040ce838106ee00ec18e84030cda4ad202fc0851de200b40e39335026a02840e482f3005200ec234805f080610fc157881f0b6a1f3c3c582590426085443f844081eb0ebc3e4886b27021bfc487806281df0bfc1ed83c306160c5a023c1c9005a071c0e5802903021b040238e8107020ddc1c386291ff245b418d8076808f072401681c7039600a40c086c101fa04d4778804701ea01de38880ee808f0604360813508f2015c1f6818b005a06742408e6d0d7900b60e481cb005a00140e5802d0076060499a8047074e1d7435a87f911aa03dc07e81030876173c0c480c70d8202840d34047820e072c016803b0302072402380c700ee118410281910386069c042811483871b7c32289890385045623086e90d32079421883b501721f243e7886b0e9a1bfc4808114832307240e5802d0076118403b9335038e060428b916d0d82394c2e486e903224ef40ea420585fe085c1e141d5814a4ccc90d4191833e519c5d182691bce116c1614077808e00040e5802d0076060428b81a10db6262404692030ae6070a023c1cb005a00ec0c08959266a072423080470cda064486183f9005615e4584807703aa522415282ff07b60f0c16c82e308b6081417341d583aa033419841d583aa3e042088f8283ab102c2028f8c8323145c0d085c904962624901404788c21b9c37686ad03ca1724139402d8396071c13a802d020e0f32016c1cb038e4cd40c881c90806085c188948b005a2cb49698ef10302067c18f853f0212011c0ea838106ee3702084c6e902121b9a0c8c1c9080610fc0c080630c260ed43e4886b0f361bfc34c84c10322412c196844085c709c406087bd0ec24662161c2c505aa161416142cb86221b641e642a98552104c20883fb1bf90aa6467841708023ec214ec1cf006903361db92b50f9619b442f80cd0dd904b62b7916680c7018c4f581cb081d018e0318a4303a2103a031c8b1076a522495687c90f9615847f0886b0ec606b40d580370a1e1c049079449252e162c32c85dd00c604b4054860e831306249c6801e827b0b943e4813d0f950a4e16d81e905f509f61e9835905f5098622f84ff131e32da128c01b21c21a42101c5390a8507de003883b071e0df400485eb054e4a6a0f9c98102f2100c0f981f7074e05fc0b980fd03aa040c020819f00861b2a0fbc345252e1dbc3b1935283e7035c0b9834501c20a9413e83a52459051e35781f2822f07341d08399077a0cdc01d83470732085c3d783cb10de045c1b28d5b14920e4208bc33700760e643d7874b022e0d0413e83a103ee051c2f586050bfa002439381e1278e00920a3c33704fa0aac153931d01723b8c1b6844508ae051a08bc3370e1214b41a180b9022e00ec1a341f78732094413e899303ed07c61cc834702e226041a081bd842e0f2c46a81b110de21ac3b1885f26e206b437c86d30f4505c61a18347042e3a740b883ca836f1ba471c85cd1149065621e82e2818b51b41734029818a1164014803b055d00a601480c508b20d7c01d8440818b00a40629291032a4ed417d419580520ed43e4886b239e043c18781bc818b00ec01482af06d20aec17281d326b210fc05382f7073607ec84893051c79029e1da87c90f961e6c35392c08053100c014803b018900a6201802900761162014c40308ba00a495f81d28053100c01d82ff062e029c0ca817f074e0bfc22e81b7005217142e58320836f0bb41a886b7010e0dfa0cac2a508060be41a240a7854a100c17380c104e2029a0abc2030eed054e0158314823f15bc2ba865681ff21bc43a88630ec6217c3ba91a90af503e619a8317010e030a07ac4710ae103461ed8361062d01962ec80651ed9005600a86bf1efd031e0ca825c806b031c07c809d0aae00d417780d10eb6067490e40d1818e03e401a80d1036e027405180f50a7a083c07f80990a8a118c1f9815681ff155c23d80990146151429e85d5013a13a428a90b51ca605e40a9907901d2126416b82c70cda105201ac0d108c600d44b492af023d00d606380f90aae028c04e80f501a214e410780ff216a394c0a98475006a0de4a0740ff81f2027404c8463018e13ac07f81f121c2) (q (ReplayFast.packedGroup 6 0x217c38c846b0ded024e42f876303da403c38c83be805b07c40168342810724f40c1809b045642941a9834d04d6020c001866707161b7c2cc885b0d7502460e48975022d01e60e680738076005a026c097001a042c03c803b073239040e4802d014e1e34668842307020e0c039850f01221a641a4860321a228fc05c804d035a08441074079873239040e48079105e0d9203cc10b03920e64720802d00f220bc1a1407999a201e42e7838307020e64720803b00e6024486183491602024a03cc10b039200ec06182cd05aa02b4668807300f2043a061c3991c820ac401d926f046e49ac8ca8126815f0d1c1ac8f0880e70e6472081c9039a005c016803b018601cc17d83470f1a33440578276818707241cc8e41039a00b400b83bf07961e3466883c1015f0e0c9c24073873239040e481ed00e6053433e87610eca17ac7f087ad015e1e3486881e7061a0b641b2833307c902be0f687611fc20d0c19980a78eaa0a8a04bc1cd002d024e00685cf21860a32048c6eb04aa173c39e4039805a005c01c81c900760f7c60f83da807300b400b803b0072024433b82ff10aa142c023830481231b1c01c80170e2200ec014802d0126024420a810e8123145c0c0809081274ad41394091a1d6101c85f8f9e80730724016c017007600b41a38365201e307c42e83450d3a0d6c16c886b0f6200e43de86ff067a108c1379222805b005c01d802d08a6017c1ef403188e218a44b5877e805b506400b80e101ae1b1c01d806b005a50fc42e402da01e09dc45580da802f005c01681d2802f005c157802d066e00c4188844f00bf3a7406140318062110401688f1066d00c600b802d066e0c94157844f040e51bc07f91de805b017c016803080bf00c40e48403002e00a42dd869902e900c60e48017005207e2016c17f02ae0c440e48403002e00a4157805f1fea06449134017806207240488441002e00c4201802d01260c4402380f30261024e04b82bb0736024c21f81fb0c424c9c4b3409788060d740f5818a8127100c055815711e900b601880170122100c220809703760d7415d85cf0a6e07ec8e080af012626fc2f586f9005a217204bc0310122110420183b30f9200b6435802c8123024400b80310806055c3c7831102fe0e9c9f487010d320d441bc817314d203d2048c1c90061005e00b8091087d005e0188157002e02ac0e488f50805024604892e50061024622080310392100c1da87c9008e21ac6ad8130802f00c404881c90806025c00b82bb014e04c40bf80e50b7603ae34c8b1481cb0bdc15d831106c61b640f483cd2752221474940a791a22bdc1654097806202440e484030882025c0dd835d0576029c3df8130814f0ea477881810512215c091409780620724201844105ee025c94a917f23ba029c1479310814f04641d792f50621025e01881c9080611040ab837b073a489c95a86990d5219b408792d30211024601881c9087e0bdc13881570806029c220802d10de21c443988770f461ecc3cf873307620cac194832701222404980402d9ab600b4087409191361c12039c1ed204225f2018c337089e00c421f8073053e02aa039c1d30e120244018833708c2025c17b839919a24cac301838300e6195a04bc709062210fc13880eb01ca025c3b740eb86220f340f682750ec213248cd810f14ba1102072d29701ae143c0dc816108c21c240758131015a11041cf84e5043e0176072805c81d7118428a811125de186c11440978ec60bf40d681ed0bd602e410c83cc812300c421f81d3066e113c1cb829f00c61c24720844103a6113c19b8031087e0a7c0318709072e1a7c1c081af079a025c048810e812f113c14f80630a1e463c10d816b0ede18248be846110be194c24393208123074c2278337006210fc14f80630e124b4c992805d88c211b2018c1d3066e0e8402e852f006202ac17b900111e2217446e844080bb074c19b805d012202ac07589750be60bda048c33706221e3438480910ec207b41e6821f280102461bd83790742143c7f0886b03724a5c0b080d706a24dcc8d0405d83a60cdc22082a700ba3f8494b918f02f901763c6839905ee1c2422083110ec21ea40d581ed02860f3402e8131012205bc1ac82ba80bb140438480971fde017415d42a7866e02ac1d088dd10ba25d480082f6853f252419f4295852a0744235429593762b74235400b80160f7a146d375161908469a187610c1221ac38241f98806081c0bad22702af142c02381308157055c14a817506e607e40318d5b10ee1ccc1468157052a0c8c01d80ab04210a360ba83730392055c14a93f3068107e60e6828c82eb05d40fc828d8646071c1a08157052a06fc14e82de83f307340bac0630076018c02381570422085c0ba8393053d055e0fc82ab03a607e419181570422085c60f82a7053e235414641f9839a018c1cf82ab0682055c108841903f20ab498f89750ec248fc16f41f9866603844a8876f276e217c30a86170df21bdc2b091230ce207e2155c1c700c6072400242a7807a0c8a0abc03b00c6073419182e502ae0d049718fd9289242240b08699227a0ddc97b415780760a9a00cc01902ae0c6a153c1c700c50a6614c843484f3011c0e9427380760812134c2db0be60a320eac2cd06ce0d0a0e1cf650c5e3d9a075c0eb0df1022627f80888323043c34c88d28317) (ReplayFast.packedGroup 6 0x107465b81fa805f3b3c0288dc9005e08fc1238ec10362020c7698ed1235a4432017c06d1d2201c40288dc9037206c404180331daa3b4c7688641083e10ec8868edb1c2e38dc8d6802f0152043402d8ec10e6e0ae4073407180a2098c0288dc903ea33dc0dc81b101063b547698ed10836216c421406d80a2372403680831da101b60368ed700a237240fa8cf7037206c476a8ed3087601fc21b8439106a12c444c406d80a206246e4405180f23b4c0d08ed508c23b3c03c8ed3035e3b5c0c88ed10ade3b8407d8edf03423b54024858d1d821654036832f026e440c111823f00a201c41ea8e36826f01e476981af1dae0644768856f1dc203ec76f84a303423b54024858d1d82165409b4079840e3b5422f82071daa10e476d807503ea33dc03c83f30876127c0238e37041e3b5c3ec8ed125de22dc2c880ab002e3b848b48edd1d9e120c2b286d707ce0efc0f886df01c23b7c1e0858b0cb2182c16787f3136e20148a3420f840e3b5421c8edb03823b4420e8ed90c5a11840554079840e3b5421c8edb0b3616942d48ed71dbe3b040e0819b0d9a3b44748841d1db2156431680791d9d081e0fa8cf702e2060c76887d91dad07ee231801683f3073438b41d98c963b820b0c1d902c107c60fc81f1156907e60e883ca83e32b741e5416982d20ed20f5c317239e0dfa0f4c2d122de0b12068c455058a115406841e79eb206847a741d9894a128c75f41d59e8e06447a741bf835e3d0a0a6c14d037e0bea041c40d0105070e2d980828383102c041408b8116020a0dfc4d7010506f622b80828377102404141b98826020a0dbc4d1010506c62008082835f0ffc04141a787fa020a0d0c3fb010506461fa80828313105c04141838822020a05fc501017d033e17280ce80f3162403c4129874e0622083c515020d00f61d6803c80cf04a4033414188ce05020c0c11d09c505f62b7822e82eb014c729848d135105c6202808280ef01dc13b40c7a2da031a0b7c00d002d05b614588452271059e25284a31d5d05867dc8eb70982129c08741498b32155202acea7094e3d52001c00300aa3b240a4415788f6078209ecf5b027a070a09fc4b1096e223a09ecf5b0c6218cc7b7413780da49d2099c1a70105049e24487f8824700d400b41198342011c28c858e805717fc01581c12691045e09b802a82130a4c15a40ff8e7e4b3207ac2a90105039608f8e52818f04cc04140bb806a01ca056c03b005a031c18980c1017602b2063c30106064c0a05dc70901ad02b614580bb05260d84005839f03d202b205dc2d5056a0c04902900e815b07241a3923f194e02ec3b04083815a020c19880c703962aca063c083015a2bb419840ad83a207340638275015a035e8a280aa815b07440e68275018e0304056929f0edd02b60e880ad03920db40e682750666094c1d082bc815b07440e4836d039a11a4140870900be02b2063c02d0479030e22f8261086609446a34083876a1f2c2de808301863f5413a4083818611a460f80ad04ea00ec072808301ae0e5435a8fd3018d035e06180d704ea00ec28580c72916030c23493e90e0618243808699183e02b411e80ab01ca020c3738e390dd219142e185c9233e0092072c0c301ca043c06180f308d10396061846907c20f441ab84710f0617ec0a187dc81af030c13a83ad0c560012061c0c3015600d48b7823c8187030c05683b511221f2c38c83d08187030c06b8083038e0db406dc13d0769035e0e3836d037e0a7411e40c3838e09741d6836d01860adc1b1803d07661f243e5876310be47b41e8847103b2367a061c25d0b9e208c8fd821303ce030c04187cd1e1a0cea061c3ad04ba366c8f683d111aa00f2057c6e713a61baa056c27f015a2bb456340ad839609fa053c4eb27fd024e09f8600812345b406740838106300c0e883dc81070ed457d83dc80f321b4124882c80ef01dc10b83c080ef0bcc1d68a49007a074a035c06b0846108402f406b8392307c152404d8e1200b4212803b04ee51b4151402d812207340358039039200b403c8017009a01dc38480ab01060d949dc83e4810700b40e6801700f20724035808304ee059c1ac8d2c810700b40e68017009a01e40e4806b007201dc38480ab047e08549dc8347015e0d6430991d91e7501de11f827d06860f4c15180e1042a4bf2035c091009a07240e6802d00f20e64035834700ee02ac0de84230156184c11f81d506863cec2d890851e6d01de384817080d701ac026870900f2073400b8077014e0cca03bc0ad04ed01ae0e6802d047e01e400b80ab2772094c04585b308ae01ac03b85011492043c1138749107a046c31c80b90bd60a62035c2770ec21d9c3b588f30f1621a4109825704b20c0c37b402d839200b403c82d5039a005c02682cd00d64ee419980ab0ede1c24049406b92ea0b4a016c079039a01340e483b9012200b413b842300d6085c1e085011492043c9f983e502f2020c2f586050bfa1be404a81b710ba1cb4121408383920e649cb808301ae4cdc431818302d901ae0168091009a072421181cd002e01e413b806b015b1084384805f054500b6048804d039a005c1dc81c900f20e64016870901564ee41a381f1042e0d941e585011492043c0d891a3082a21bc137866d29060a846478d2b0bcd00b604881c900f2073400b802d27720ccc05580a78ede)))) (q (q (ReplayFast.packedGroup 6 0x23fc35a819f0e8a1ba40a58070808b00c423c801f001e029c23b80270042011c0c38045007e04f4a65915d079e054ca018060808b009c01884eb09ee145409c8479003e003c0c3898701964f9414a8693064a067c0288f691d0a078c79e4031830e24c40228031034a012e0d1801e808b32ac00740419ec605c47a54031801e149c0009118804f3f4c0c3800f08e224c427e943102f2000442d81a5003e0104022819e8043073c007c187001e008413c8099014600c40ce8125024206342ab8f0b20de0e0c013403184f20e241758557019247e2010c1cd005a0e7c1d6800f010a14540c3849f064a005c039819d00421b1c46a88ff0d6a49fc27289590f6a2624427814507160e3402880af118e02ac0de80310dd2023480c80d9086a02b405c823f02360dbc3a587bb0ec61ffc09481ed07e100c62a9874504be010c94393448043003c0ce801700e600b4018869308d63a140a68020806301cc007819d0061008606f82dc801f14540c38021001e235416080f711fe1ad485d819f07de262425f86e709f215b44e9935b00e61ff41438522801f29240108187033e050c00780730169003e0e68115001e0c5c8f783c28043012c0108515030e05bc2388931155200040cf81f7092201820b7caa9033e01cc03087f708d63d7c0dc8de4809700840c388d50d6a42ec0cf804b00e6057c36080608097061c35a80f707de256447f88d5004214540e6871323fa08e42e788570dd23fe40994021830e05bc46a86b52176262401081cd08ce1c4a010c19f028601cc0af86c1009610d42f5802082df11843864167a8da0d0a09ec5d900da04f411985d082b306e40d081711be5054e01f86451106056209ec5d900da4092097c12f1b2e0624644412f8372060c64640c1839e06748f2831f06ee1ed4a6d401985ca000400c818722a638f40e7846f0f6a4bb41a94019803214440c3815b08e212648e3915302962162026c2d304ee109402683e280ef0b3416285f7058d01c6038817103823d62038cf4503063d1a014c1c90052071c00b8077062e1174097807305fe403c03888670c061cc43d54029838e01dc00b845d005204bc8ee9453252901de0e480c1025e071c09e807703e50306972812f038e005c09e815301821d04173415382fe0e9c0d687610ec61e6c3e583b5054a4cbc173413d838e1c4c0b7412f82ae042c0e480f3825e01cc0e980f305fe0f7c1da87c910d6011c6ad810e81e7005c139812f03a6085c1e480f3031504be0398017027a04bc17f8fd500ee0c4a09ec3c31faa01dc16e412f83da1d8c3e583b504e6005a094d23f062503be09480ef025e307c1df412f983e0f841e9412988b20bfc17d947f061100fe01f806d0a3901560b38054823f10a445a40fd8ca204f4055406d81fa172c08f845f00d903f608f80fd1ec5047e08f85290ad615bc405811f8b96173438641059e9606447ab41039e62064479940ff81fe37d40d88fa081ff020c0c88dfa81fb15ac2b784510b9603f440580aa81fb11442b7856b0ada172c2e680fd08620a7405c80ff194e11442f98269085a140416e86751e9206ec0518de481ff073c07ec1bd002e11442b7856b1015036e2948132817f0e9442185e1217102f67628dc501fe464205dc0bb1f5206e46fc40bb82e2020c701409f9cba05c472c40659d56060c754403f8c7e176200cc4ff00e6061c00c86b5131100660328ef10032119c1f7803f22ba03c42ab87fd22a500fe03283ef0032119c0e68711007e061c7788443013e0d4c894836b0789027e1f783ed08ce3bc435b81df023e054a032c187119900fe3358019807e0064051805988c600ca00cc03f05ca13bc27681f90d6a1c4c11d8819072e099c1168019050e2704a269169013d00fe01f812703f100fe0938064806f01dc05f807308ce18ac01d82f3064a00dc06d82e8806f45fc0ee886b076a522495687cb0ac217bc3b181ab035a00dc148828f005e1ef4097865b0f421e4439b87d70fea1fcc01f82b30b263d147878e4f04b6000c11f8ddf24da3d32007c07300760bcc02c916f22fe02ac007933e80b302fc03b917f05d201cc7f0886b0ac5003e23381dd064a1d8c42f81ab035a1bdc37c8143006e02f4148828f0cda063401787bd09ea04bc32d87a10f221f5c3fa800f007e0acc02c8f451ca215f4078810480ef01dc05d80bf838e01ca05dc047038e005c087800508c2180c0b980fd020602fca448b1508d61a6471a81290a6e063a03bc123017606fc1da87c925d23f841998076837f0d1c10b803503e2005c3a080048303060406241958df246a42f583c302f20a0a0a7c76310be1e8c0d581ad0dee46a401b812f029e19bc0ca419381ea000c0994157838e005a02ec10700b901fe07a852900fe06c46ff81891f6904de0d881911bb504360ea81c1037d03ee2888fe103264a5a073c06f01e9031e0d4808902ae1252062c42b0c8a04ca054c043266501fe70281af1bfd01e6135826d1086031a035c2a300d609da038c0c5062d01b600681fa80c301840dc81711bb501866ef80831e89016e02d8ddf03623d3202dc1a103723772019cde903723d8a017c0511b9200bc3638189037206c40418ed71daa3b4c768859b03b2432a017c0511b9200bc0c48ed6805f01446e4802f1dbe018476981b901063b54768841f0876385c71b810d083e) (q (ReplayFast.packedGroup 6 0x3772003c005002e00d40138031002a003c00387f9002a001400b84670016393c0388e4f1b8a0182005c00b00620054002801708ce00bc009824f006e44a40f38031002a00dc8948005002e119c019805a806f00bc009800b0482093407480331ba1002e0138031000e0054002801708ce002c1628169059900ce00a8027006200cc007800705ca170c86e9213006e00ec36e8497020a0ddc067403b863e06642b440378dbe1b842494013806e00ec6ec801321ba05f40814013800a005c23380128077001400b846703723cd201bc033001e00547474033802a009c0188005000e003c00b87f9016d00c60188005038a005a018c0050282005a00ac00f000a005400b400f801e00ae0138006801f001404b800e804f001404b400f804e001418b800b068a005c233800f01f20bfc1729355263e21740ca400f8052009c17382a504e20c5c192800f06fe07ac043814f10dd00a60028122804f009c1d68005000e005c01b803c804f0eb400c8006802b119c0518028801b14540154007800e1c440068015004e001400b80a308c609ec7a084591de20dac93b829b0065009e0038711004d00560038711002a009e0688f40802b003400387110002001400b80a308ce071413d862901de3bc41b583c501e20b8400f91d3230d003600387110029001e0028017006a001c00680ab0e2600c4051802703863d047b68dc5136e14cc033403988c600ce6f48f63034e3d5a018c00d005b00143898059002d004600281fa801b001400b8467001a0044014d0bd23f6173c0c94011801a001400b8467000e0e149cf8011004e1c940dc8582804f002c16682c727e60b5a008c005002e119c01a800d1c9e0182006c005002e028c1c28099013a001c01a80b71d1e003440880bd063e4aec0a885230ff900360028017070a119c9cf800b001a14e42e180fd0bd6464407480770df100361f990e31cee0474485842e800f001400b800d00224bbc0908005002e071401a8467022209ec82a88230a2a0184727802700021724314811f1ca6001c02981170ca61b8418f845b040a05b40aa4027800a005c233812f01fa109c0154011801a001400b81c5006a119c088827b20aa208c28a80110886009c030812b0002047a013c443000a005c0138ec508b600bc00980e302f60332013cef103b60dac8378721033a22ba009cf3503063cda008c4670a2a509c99880f100ba041c31f80f5013a04743ad83e9097900363898005002e118c7b1800d03423d5a006cf630066060c02080a32465002e0ab8005801a07240058011000a009c01d803900261184016802f03ae04240148761263e08c2016c10b04161a5c6e18ec50412458459140138062002e00980190015004e002800d0e12004423080130742188c4c1837b0f19004e002800d0022002c23087092746004c32a86530bd600240028001002200ec013800b008e0034022802f01ba143c230810b005a022c026858301c2500c2a9809e805b004401382d1136a0b4a009c00b000a118428a810b0c36004c2e4800103be22b4998847707de110c42781f700c244744194013800a003400584610e12195c0f286ea801700340e4810b021e0044013803b002600b43048045005e037410d800a808b001400687090022009c01d820b1b864b0a016c00508c200140068011004e00ec38482bf0ca617ac009810b021e0044013803b005e0374005850f02d6463c8be876f0ec6217c91f86fb060e0c4a009c005001a0044085801308c21c2432988c706f2043c01680bf07ee011406a8144808b0d2c1d1402d8e12194c32a88c706f20e7c01680d5069d00b689491350895004e002800d004e042c46380110c46187c30d8013005a39c411c801b08c220ca016c8c706f20e7c384834f012a03b4230899c8027066c90983c68023009c01d8005001a00b402287090b9e004408086550582004c30f83f302ba01e405080e502190116022800f00bd0116085810f008a003402f839f004e00ec14b806b01c239e44a882da808b0114018405f808a00e6002800d004e00ec085803906860bec16d83d3247e143c16c87610e6226d41ba8fe100d609bc1109296808b072400640118e12173c32a86570c46187c0084031804e0ba401d8167068d00b623080048053009c01d805f0251009e016800d801a0014085874101e50036836802907b6001408580f3008e043c6ad886f10be1be42f58118800b02ac002800d05e600b40e480272772042c10b914505ba1094524810f27e60bc498f82970ec221749d49157005d009e055914505d1003601d800d05fe00b406b8312801b00341d68712804311e41eb4019801e117c0c380191256003c0c380190d8241a200cc00f030e00c40538019237e0fbc35a93d9274a00fc0734019801e00c40538027030e01141728021010a23fc35a927f028a0064048819d01b61b842474085801e1fa40534021808a061c010800f006211e400f80a708ee13ac01389a102a602140ce80c100323fe40a284af02190216172800f014e009c0c380f501b612bc0a280908043003c02286b905ca00c423c801f014e009c0e880210a2a061c0528127033e1c3c0428133007e080409a84af028902160f787f722da02c42b48d47286a2182039c1890306377a028cde103723d62022c03109d6009c27b8515027200840c3804501ee) (ReplayFast.packedGroup 6 0x960168021806e00ec01a804c803b002401d8063003a184c03689da803b142c7054019806234ba008c03b26c9003e01289691de5000e008823f001e0024824802100063c42008c003047e00cc074823f00c2003c023859b0c8a4a1a007c06b0062009c11f80110866003c38580f4801f00ec11f80110092003a008c0310076019c00880a900ad0046018803b00ce013c008933301e90046004806b0ade165c2ea4003847e007401380030022412402f910c802308fc0018019003a1fec89483a5010200c401e802700c210bc2b58011011e01fc01780c5029235a400688e70dc200ac1e781ff01a606d2015c63b08862b7a00cc02b0039000e11f800300320912010c03b0095000e00e8003006500760338e7100d50066010801900760024002810f007201f40d081b703063d3c1aa884303360cb41a9801c80731144038403380c232fc0074021806200ec002810f00323d640d78f4d06aa066c7b084a700c9006601d8033007200640104039893e43740cd80310509006601d800902fa15bc03e8a49204a0064087819b00a900ce002810e80431144010802b800a437200eca39037a30a200dc84300ce0b2403540198b3600aa004c033003a00dc00c8039008200f40288843047e00ec087801b004e00d44bc8d2f008e17ac2fc86030c8a0024000826b04ca05d411a890d02960bcc23f8163007e010c4af84db254a1be454485f716c1010e0b1819b00863ca47ca8fc303663af2021c1831f7e3e3c75c8f270f023a2a020c01b004e25e4035863d008d00fe172815b063a066c1e34019807200fc01d8049007e006407a403f80760144421910d009600d4788803b021e06dc0368a76803300648854039801e006e01c803b003600fc041806f00a500fe01d8051003600fc020810f0072010c00e8ff91ca645b429e85390d76066c0ce8161063e0a5201fc0390086006c01d803f2996016a01fc039003a014402c819d007d016601c819b003600ec0288055021d014e0fb803d12c500fe044891e8073014400d80f5003a011c01f8084803b00e4023401b80a2009c00d805f0039006e013803b0036438404380470302014a00ec0350076014401386030196034c01e8077000200740d1801f00ea01ec097803f0899007602c803d003a01a483e4007a996285c00383ef003d0146045803314920014013800d12f200cc02794cb00e60142045c033011501f60468075000a20d403e890d06aa1ba401e80010275023601d8005021e01ac304850b23ae0172044c4730cbe1dfa042c03d0dc601aa030c027006210b200ec04500fe013c729853d0a72007423e405b8002015c01a8043004e019c216806f0d8615ac0fb808880af056407f40198b2e01aa002c01900760014025804980924ccc033404b80923a6a020c0410306016a020c041034205c47d14041810a3e9a002c005003300c404540058062026c050819b001a006402b800507d2007c05880668033009c020802f0002026c03e87d90032028401b804b029612bc0fe40198032026c050819d006a00dc02080610066292400680010116394c8b6807d1ff2101c18f884f08f20fa400f80b30196024c0be91610755022e006805880970104045804b223102160c88fb080b706bc0e08fa08017016c04680191de2292402080850b3223ec2dc819b030a02440054085808212ec042863f27b1024602084b304960c7c0458e50811b00640208197098216642dc408b804e069427d405b87d600aa006c00d0bd61be438d885d0c12022a006c037001a00d401d8a69002f005c55d404d80da2782016c3b500b61f22006c041009a17ac004802d001a02340cd902d003202340cd80410d621694106408d8082024404680f5025e02542388001111d02568f186c1000204fa048c1330c8a02ea046c0410c8a0132010c021034205c47a140219e9a06447a2400580420012045c0fb000902260638004810f030c0024085814e0012041d09b000901fe044800480f309840024077934a0012036caed000901ae24a800480cf1a44002406195c2001202fc9a1000901762df800480b71794002405990160012029cd47000901366a18004808f32ac0024045996e0012020c511000900f628980048077073c00240398e0e001201bc1d1000900d60e5800480671194002403188be0012017c52b000900b62938004804f13fc0024017802e00a40134017800a18ac22f851309fe27840008a17228a29f400b85bf149221ac65581f10e1e085c54e839b25a602441c58089005a18240f086ff0d1204b2016c00508be144c2238d4709621b040d440298b7a0012013ca8f0c2621bc41f93b123d21bfc08785030d32001427f89e1037a00043978637142e29f42f58cb701a6032c0b24017800a13fc21793271015005630380138ad615cc37440118ad60ce2007d0690009001e03f8005801e001400b8027002600a400380a304d609b40088192800f003c00380ab03d2070c7b6400f800e0054007859d0057176403685d0802b00ac007859d000a005c0e68013002a0064242800f000a005c4218038802b00ac0028017039a004c007859d000e08942ea80ed0ada1b9a005c00b026e3d0a007c005002e00d40074013800e1c4a007c00f0026001405180168027009c0078dc5000e00bc05581e90e260eea007c027000e00b2005c1370106))) (q (ReplayFast.packedGroup 3 0x7400d80070076142c036802910de356c38189df0c121c8a003c03b004204c4013808701d6002401e820306e200c4009801503c24554915844c800b002c0128011007a00c40138005001a018402280d3019600040034011807a00ec0188027000a003494c8061008a01e4008804f0892008c477815f0962067a005c03d00760024012800b008e00c401083ad004e003494c8061008a01e40278449000223e4a65885b03f9002e0238031000a3bc4006804501a6032c00f91bf07de03d436f800a804b00d401d8131004a07c401d80210006275c004803b0a16018c1da8b1511ea1f2c34c86a913b6217c4ef821d1355) (q (ReplayFast.packedGroup 2 0xec8a28a7d000a043c2858031000602e406980cb035a329c3b085eb10d647a42a38a8f022605dc54e86af0d66085c0f883d9001d000e000803b021e142c013914514fa000c02e801914d621ac8f48547151e051c0f08786800b00ec0048016800300240238021075a1c3c00280010c5200ec09880350042) (ReplayFast.packedGroup 1 0x11c01b80030d8e00d4000400380121c3a000c00100524cfa000c037001200040368aba800300dc0368abd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40164 : (runProg 6 (evenMask 217) (s40164,get4 s40164 0) p40164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h62 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,Z4802,Z923,Z923⟩,⟨(R u44 Z1827 44),Z5647,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2773,Z6857,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5215,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2140 44),(R Z5986 u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2975,(R (R Z7229 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z343,Z4294,Z343,Z343⟩,⟨Z1321,Z5348,Z1321,Z1321⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6392,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7560 u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4515 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2575,(R Z6568 u64 64),Z2575,Z2575⟩,⟨Z3498,(R Z7689 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R Z4828 u100 100),Z960,Z960⟩,⟨(R u102 Z1964 102),Z5694,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2820,(R Z6958 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z181 76),Z4024,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1139,Z5240,Z1139,Z1139⟩,⟨(R u44 Z2192 44),(R Z6058 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3011 63),(R (R Z7320 u24 24) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 Z384 80),Z4345,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1358,(R Z5379 u100 100),Z1358,Z1358⟩,⟨(R u80 Z2470 80),Z6440,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3321,(R Z7596 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4568 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6624,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,Z7733,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z4854,Z991,Z991⟩,⟨(R u103 Z2021 103),Z5740,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2872,Z7092,Z2872,Z2872⟩⟩,⟨⟨(R u14 Z261 14),Z4202,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z5271 u100 100),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2239 u108 108),(R Z6192 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,(R (R Z7489 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨(R Z1386 u31 31),Z5425,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2510 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z756 80),Z4673,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2654,(R Z6747 u64 64),Z2654,Z2654⟩,⟨Z3594,(R Z7816 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z4895,Z1031,Z1031⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5840,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2927 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z4243,Z308,Z308⟩,⟨(R u29 Z1267 29),(R Z5317 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6258,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3089,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z512,Z4452,Z512,Z512⟩,⟨Z1422,Z5451,Z1422,Z1422⟩,⟨(R u49 Z2527 49),(R Z6516 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R (R Z7665 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4773,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u49 Z2688 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z4808,Z930,Z930⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨Z2787,(R Z6882 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z148,Z3997,Z148,Z148⟩,⟨Z1091,Z5219,Z1091,Z1091⟩,⟨Z2156,Z5998,Z2156,Z2156⟩,⟨Z2987,(R (R Z7247 u64 64) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z347,Z4314,Z347,Z347⟩,⟨(R Z1329 u30 30),Z5359,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2386 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3308,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3308,Z3308⟩⟩,⟨⟨Z550,Z4528,Z550,Z550⟩,⟨(R u93 Z1493 93),Z5500,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3509,(R Z7702 u92 92),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4834,Z969,Z969⟩,⟨(R u102 Z1968 102),Z5702,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2835 u127 127),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4029,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5247,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2205,(R (R Z6124 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u63 Z3018 63),(R (R Z7335 u24 24) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 Z397 80),Z4351,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1363,Z5400,Z1363,Z1363⟩,⟨(R u80 Z2481 80),(R Z6448 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3326,Z7621,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4578 u100 100),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5529,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3563,(R Z7747 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z4862 u100 100),Z998,Z998⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z5768 u100 100),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2880,(R Z7096 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u102 Z277 102),(R Z4214 u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1193,Z5292,Z1193,Z1193⟩,⟨(R u44 Z2244 44),Z6216,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u44 Z3055 44),Z7495,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u14 Z476 14),Z4410,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1404,Z5432,Z1404,Z1404⟩,⟨(R u113 Z2514 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R (R Z7649 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4680,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R (R Z6794 u24 24) u88 88),Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1039 u92 92),Z5196,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z2070 102),Z5853,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2939 113),(R Z7162 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4262,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),Z5324,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7517 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z530,(R Z4474 u100 100),Z530,Z530⟩,⟨Z1431,Z5459,Z1431,Z1431⟩,⟨(R u49 Z2532 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R Z7675 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z894,Z4779,Z894,Z894⟩,⟨Z1789,(R Z5611 u100 100),Z1789,Z1789⟩,⟨(R Z2731 u101 101),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z4815,Z934,Z934⟩,⟨(R u44 Z1835 44),(R Z5667 u100 100),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2794,Z6918,Z2794,Z2794⟩⟩,⟨⟨Z164,Z4006,Z164,Z164⟩,⟨Z1114,(R Z5225 u100 100),Z1114,Z1114⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨(R Z2994 u126 126),(R (R Z7308 u24 24) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z360,Z4325,Z360,Z360⟩,⟨Z1342,Z5367,Z1342,Z1342⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3313 u126 126) u127 127),(R (R Z7572 u24 24) u88 88),(R (R Z3313 u126 126) u127 127),(R (R Z3313 u126 126) u127 127)⟩⟩,⟨⟨Z557,Z4535,Z557,Z557⟩,⟨(R u93 Z1497 93),(R Z5511 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2589 49),Z6596,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3524,(R (R Z7711 u64 64) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z4842,Z980,Z980⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5713 u100 100),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2846,Z7054,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z221 65),Z4033,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨Z2230,(R Z6168 u64 64),Z2230,Z2230⟩,⟨Z3033,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u1 Z420 1),Z4370,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z5408,Z1370,Z1370⟩,⟨(R u49 Z2494 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z724,Z4653,Z724,Z724⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5537,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2646,Z6692,Z2646,Z2646⟩,⟨Z3572,Z7770,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z4883,Z1005,Z1005⟩,⟨Z2030,(R Z5774 u100 100),Z2030,Z2030⟩,⟨(R Z2889 u88 88),Z7102,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u102 Z289 102),Z4228,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1198 u88 88),Z5298,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2250 44),Z6242,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3062 44),(R (R Z7502 u24 24) u88 88),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4430 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1409 u92 92),Z5438,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2518 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3413,(R (R Z7656 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4697,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1734 u38 38),Z5578,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2675 u100 100),(R (R Z6806 u24 24) u88 88),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z5202,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2110 109),Z5956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2953 62),(R (R Z7203 u24 24) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4270,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1304,Z5333,Z1304,Z1304⟩,⟨(R u109 Z2318 109),(R Z6290 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7522,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4494,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1439 u12 12),(R Z5467 u100 100),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2552 113),Z6540,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R Z7680 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z900,Z4787,Z900,Z900⟩,⟨(R u103 Z1810 103),Z5632,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 Z2745 62),(R (R Z6838 u64 64) u92 92),(R u62 Z2745 62),(R u62 Z2745 62)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4821,Z954,Z954⟩,⟨(R (R Z1894 u38 38) u39 39),Z5688,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2810 u39 39),(R Z6948 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4011 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5231,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z2185 u108 108),(R Z6026 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z7314,Z2999,Z2999⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4332 u100 100),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),(R Z5375 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6418,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3317,(R Z7580 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),(R Z4562 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z5517,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R (R Z7726 u64 64) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z4846,Z985,Z985⟩,⟨(R u103 Z2009 103),Z5734,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7084 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z4192,Z247,Z247⟩,⟨Z1167,Z5263,Z1167,Z1167⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨Z3045,Z7375,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z441 65),(R Z4382 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z5419,Z1380,Z1380⟩,⟨(R u113 Z2506 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4657,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u80 Z1642 80),(R Z5545 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2650,(R Z6712 u64 64),Z2650,Z2650⟩,⟨Z3585,Z7794,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1014 u24 24),Z4889,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2050,(R Z5780 u100 100),Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R (R Z7108 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z302,Z4236,Z302,Z302⟩,⟨(R u29 Z1255 29),Z5304,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2259 44),(R Z6250 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3072 44),(R (R Z7507 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z500 76),Z4446,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1415,(R Z5444 u100 100),Z1415,Z1415⟩,⟨(R u49 Z2523 49),(R Z6500 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3422,(R (R Z7661 u24 24) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4769,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1755 102),Z5594,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2679 u100 100),(R (R (R Z6818 u24 24) u88 88) u92 92),(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z5208,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2122 109),Z5978,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R (R Z7215 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u103 Z336 103),Z4286,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1311,Z5341,Z1311,Z1311⟩,⟨(R u109 Z2324 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7534,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4500,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z908,Z4795,Z908,Z908⟩,⟨Z1822,Z5639,Z1822,Z1822⟩,⟨(R u102 Z2763 102),(R Z6847 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z4803 u100 100),Z924,Z924⟩,⟨Z1828,(R Z5653 u100 100),Z1828,Z1828⟩,⟨(R u102 Z2776 102),(R Z6862 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z139,Z3988,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5216,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2150 44),(R Z5988 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2976,(R (R Z7230 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z344 103),Z4298,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,Z5349,Z1322,Z1322⟩,⟨Z2382,Z6396,Z2382,Z2382⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7563 u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4516 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1490 93),Z5495,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2576 49),Z6570,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7691 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,Z4831,Z962,Z962⟩,⟨(R u102 Z1965 102),Z5695,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u103 Z2823 103),(R (R Z6959 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z184 76),Z4025,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1140,Z5241,Z1140,Z1140⟩,⟨(R u44 Z2197 44),Z6118,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3012 63),Z7323,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z386,Z4346,Z386,Z386⟩,⟨(R Z1359 u92 92),Z5397,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2471 80),Z6442,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3323,(R Z7604 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4569 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R Z6626 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3559,Z7735,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4855,Z992,Z992⟩,⟨(R u103 Z2022 103),Z5743,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2874,Z7093,Z2874,Z2874⟩⟩,⟨⟨(R u14 Z264 14),Z4206,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1186,(R Z5272 u100 100),Z1186,Z1186⟩,⟨(R Z2240 u108 108),Z6196,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3050 u127 127),(R Z7490 u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨Z1400,Z5426,Z1400,Z1400⟩,⟨(R u113 Z2511 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R (R Z7643 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z758 80),Z4675,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2659,Z6766,Z2659,Z2659⟩,⟨Z3595,Z7840,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4898,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5843,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u113 Z2928 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z314,Z4254,Z314,Z314⟩,⟨Z1278,Z5320,Z1278,Z1278⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6260,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3099 u108 108),(R Z7512 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z524,Z4454,Z524,Z524⟩,⟨Z1424,(R Z5454 u100 100),Z1424,Z1424⟩,⟨(R u49 Z2529 49),(R Z6524 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4774 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1786 u39 39),Z5604,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z931,Z4810,Z931,Z931⟩,⟨(R u44 Z1832 44),Z5659,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2789 63),Z6887,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z160,Z3998,Z160,Z160⟩,⟨Z1095,Z5222,Z1095,Z1095⟩,⟨Z2170,Z6000,Z2170,Z2170⟩,⟨Z2988,Z7270,Z2988,Z2988⟩⟩,⟨⟨Z353,Z4316,Z353,Z353⟩,⟨(R Z1330 u30 30),Z5360,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6404 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3309,(R (R Z7568 u24 24) u88 88),Z3309,Z3309⟩⟩,⟨⟨Z551,Z4531,Z551,Z551⟩,⟨(R u93 Z1494 93),Z5503,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2586 49),Z6584,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3512,(R (R Z7704 u64 64) u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z4835,Z970,Z970⟩,⟨(R u102 Z1969 102),(R Z5710 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2840,(R (R Z6991 u64 64) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),(R Z5248 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2208,(R Z6126 u92 92),Z2208,Z2208⟩,⟨Z3023,(R (R Z7337 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R Z402 u88 88),Z4352,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,Z5403,Z1364,Z1364⟩,⟨(R Z2482 u108 108),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,(R Z7622 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4649,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z5532 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2628,(R Z6672 u64 64),Z2628,Z2628⟩,⟨Z3564,(R Z7758 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z4863 u100 100),Z999,Z999⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5769 u100 100),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2883,Z7097,Z2883,Z2883⟩⟩,⟨⟨(R u102 Z283 102),(R Z4215 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1195 u88 88),Z5293,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2245 44),Z6224,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3056,Z7499,Z3056,Z3056⟩⟩,⟨⟨(R u14 Z477 14),Z4422,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1406,(R Z5433 u100 100),Z1406,Z1406⟩,⟨(R u113 Z2515 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4681,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5573,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,Z6796,Z2667,Z2667⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5197,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z2072 102),Z5854,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2942,(R Z7171 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z323 u39 39),Z4263,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z5327,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),Z6284,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7519 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z531,(R Z4476 u100 100),Z531,Z531⟩,⟨Z1435,Z5460,Z1435,Z1435⟩,⟨(R u113 Z2549 113),Z6534,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R (R Z7676 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z895,Z4780,Z895,Z895⟩,⟨(R Z1791 u39 39),(R Z5612 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R Z6829 u92 92),Z2734,Z2734⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z4816 u100 100),Z936,Z936⟩,⟨(R u44 Z1836 44),(R Z5668 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u63 Z2796 63),(R (R Z6920 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z165 u12 12),Z4007,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5228,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2182,Z6016,Z2182,Z2182⟩,⟨(R Z2995 u126 126),(R Z7309 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z366,Z4326,Z366,Z366⟩,⟨Z1350,Z5368,Z1350,Z1350⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7575 u24 24) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z558,Z4536,Z558,Z558⟩,⟨(R u93 Z1498 93),Z5514,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2590 49),(R Z6598 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3525,(R Z7720 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,Z4843,Z981,Z981⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5714 u100 100),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2852,(R (R Z7056 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,(R Z5258 u100 100),Z1160,Z1160⟩,⟨Z2231,Z6172,Z2231,Z2231⟩,⟨Z3034,(R (R Z7352 u64 64) u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u1 Z421 1),Z4374,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1374,Z5409,Z1374,Z1374⟩,⟨(R u49 Z2496 49),(R (R Z6458 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z742,Z4654,Z742,Z742⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5538,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2647,(R Z6700 u64 64),Z2647,Z2647⟩,⟨Z3575,(R Z7775 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z4884,Z1009,Z1009⟩,⟨Z2047,(R Z5775 u100 100),Z2047,Z2047⟩,⟨(R Z2890 u88 88),Z7103,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u102 Z292 102),Z4233,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1199 u88 88),Z5299,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2253 44),Z6244,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3066 44),(R (R Z7503 u24 24) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z489 76),Z4441,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1410 u92 92),Z5439,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6494 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3415,(R (R Z7657 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4698,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1735 u38 38),(R Z5588 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2676,Z6809,Z2676,Z2676⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1050 29),Z5203,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2115 109),Z5964,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2957 62),(R Z7204 u92 92),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z332,Z4271,Z332,Z332⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z6292 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7525,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4495,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),(R Z5468 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z901,(R Z4789 u100 100),Z901,Z901⟩,⟨(R Z1815 u100 100),Z5633,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u62 Z2749 62),Z6839,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,Z4822,Z957,Z957⟩,⟨(R u102 Z1961 102),Z5689,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u103 Z2816 103),Z6949,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4012 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1127,Z5232,Z1127,Z1127⟩,⟨(R Z2186 u108 108),(R Z6028 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3005 63),Z7315,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4341,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),(R Z5376 u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3318,(R Z7585 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4563 u100 100),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),Z5518,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),Z6618,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R (R Z7729 u64 64) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z4849 u100 100),Z986,Z986⟩,⟨(R u103 Z2010 103),Z5735,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2867,Z7085,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z249 14),Z4194,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5264,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R Z2236 u108 108),(R (R Z6186 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3046 u127 127),(R Z7376 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4393,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u31 31),Z5420,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u113 Z2507 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4659,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u80 Z1648 80),(R Z5546 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2651,(R (R Z6719 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3586,(R Z7795 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z4890,Z1018,Z1018⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5783 u100 100),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u49 Z2902 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z303,Z4238,Z303,Z303⟩,⟨(R u29 Z1260 29),Z5307,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2263 44),(R Z6252 u92 92),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3079,(R (R Z7508 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z501 76),Z4449,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1417,Z5447,Z1417,Z1417⟩,⟨(R u49 Z2524 49),(R Z6502 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3424,(R (R Z7662 u24 24) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4770,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1756 102),(R Z5598 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2680 u100 100),(R (R Z6819 u24 24) u88 88),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z5209,Z1065,Z1065⟩,⟨(R u109 Z2128 109),Z5980,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2964 62),(R Z7216 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z340,Z4288,Z340,Z340⟩,⟨Z1315,(R Z5342 u100 100),Z1315,Z1315⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6360 u92 92),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z7538 u64 64),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u76 Z542 76),Z4501,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),Z5489,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R Z7685 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z920,Z4799,Z920,Z920⟩,⟨(R u44 Z1823 44),Z5640,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2764,Z6848,Z2764,Z2764⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,Z4806,Z926,Z926⟩,⟨(R u44 Z1829 44),Z5656,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u102 Z2779 102),(R Z6873 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z141,Z3990,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5217,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2151 44),Z5992,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2982,(R (R Z7235 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z345 103),Z4302,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,(R Z5353 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2383 45),(R Z6398 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7564,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u76 Z547 76),Z4525,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1491 93),Z5496,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,(R Z7694 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4832,Z967,Z967⟩,⟨(R u102 Z1966 102),Z5698,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u103 Z2829 103),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z190 u100 100),Z4026,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1142 u88 88),Z5242,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2198 44),Z6120,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3016 63),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u80 Z390 80),Z4349,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1360,Z5398,Z1360,Z1360⟩,⟨(R u80 Z2476 80),Z6444,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3324,Z7609,Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4572 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R Z6628 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3560,(R Z7740 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z4856,Z993,Z993⟩,⟨(R u103 Z2023 103),Z5744,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2877,(R Z7094 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z270 u38 38),Z4210,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1190,(R Z5273 u100 100),Z1190,Z1190⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨(R Z3051 u127 127),Z7491,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4404,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1401,Z5427,Z1401,Z1401⟩,⟨(R u113 Z2512 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R (R Z7644 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z776,Z4677,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5568,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2661,Z6770,Z2661,Z2661⟩,⟨Z3596,(R Z7847 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5194,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2064 103),Z5844,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2933 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z317,Z4258,Z317,Z317⟩,⟨(R u93 Z1281 93),Z5321,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6262,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R Z3100 u92 92),(R Z7513 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z525,Z4458,Z525,Z525⟩,⟨Z1426,Z5457,Z1426,Z1426⟩,⟨(R u49 Z2530 49),(R Z6526 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R (R Z7673 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4777,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),Z5605,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z4813,Z932,Z932⟩,⟨(R u44 Z1833 44),Z5660,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2791,(R (R Z6889 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨(R Z162 u12 12),Z4002,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1102,Z5223,Z1102,Z1102⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨Z2992,(R Z7291 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨(R Z1332 u30 30),(R Z5363 u100 100),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2395 45),(R Z6406 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3311 u126 126) u127 127),(R (R Z7569 u24 24) u88 88),(R (R Z3311 u126 126) u127 127),(R (R Z3311 u126 126) u127 127)⟩⟩,⟨⟨Z554,Z4533,Z554,Z554⟩,⟨(R u93 Z1495 93),Z5509,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2587 49),Z6588,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,(R Z7706 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z971,Z4838,Z971,Z971⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5711 u100 100),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2841,Z7039,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z201 1),Z4031,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1146,Z5251,Z1146,Z1146⟩,⟨Z2209,(R Z6128 u92 92),Z2209,Z2209⟩,⟨Z3028,(R (R Z7339 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5404,Z1368,Z1368⟩,⟨(R u49 Z2490 49),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z7626 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4650,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨Z2640,Z6680,Z2640,Z2640⟩,⟨Z3566,(R Z7762 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z4864 u100 100),Z1003,Z1003⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5770 u100 100),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2887,Z7099,Z2887,Z2887⟩⟩,⟨⟨Z285,(R Z4216 u100 100),Z285,Z285⟩,⟨(R Z1196 u88 88),Z5294,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2247 44),Z6228,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u44 Z3060 44),(R Z7500 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u14 Z478 14),Z4426,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1407 u92 92),Z5436,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R (R Z7652 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4683,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1712,Z5574,Z1712,Z1712⟩,⟨Z2669,Z6797,Z2669,Z2669⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5198 u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩,⟨⟨(R Z326 u39 39),Z4266,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1293 93),Z5328,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),Z6286,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7520 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z534 u12 12),Z4486,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1437 u12 12),Z5461,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2550 113),Z6536,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z896,Z4781,Z896,Z896⟩,⟨(R u103 Z1808 103),(R Z5613 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2736 62),(R Z6830 u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4819,Z941,Z941⟩,⟨Z1837,(R Z5669 u100 100),Z1837,Z1837⟩,⟨(R u63 Z2802 63),Z6946,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4009 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5229,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z2183 u108 108),Z6020,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2997 u126 126),Z7310,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4329 u100 100),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1351,Z5369,Z1351,Z1351⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6414,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3315 u127 127),(R (R Z7576 u24 24) u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z564,Z4542,Z564,Z564⟩,⟨(R u93 Z1499 93),Z5515,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2591 49),(R Z6600 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3527,(R Z7721 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z4844,Z983,Z983⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5732,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7082,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z5261,Z1161,Z1161⟩,⟨Z2232,Z6180,Z2232,Z2232⟩,⟨Z3035,(R Z7361 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z434 65),Z4378,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5412,Z1375,Z1375⟩,⟨(R u49 Z2497 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3341,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4655,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5539,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨Z2648,(R Z6706 u64 64),Z2648,Z2648⟩,⟨Z3581,(R Z7786 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u24 24),Z4885,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2048,(R Z5776 u100 100),Z2048,Z2048⟩,⟨(R Z2891 u88 88),Z7105,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z294 u78 78),Z4234,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1200,Z5300,Z1200,Z1200⟩,⟨(R u44 Z2254 44),(R (R Z6246 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3067,(R (R Z7504 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨(R Z1411 u92 92),Z5440,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2521 113),(R Z6496 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7658 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z830,Z4700,Z830,Z830⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R Z2677 u100 100),Z6810,(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1051 29),Z5204,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2116 109),Z5968,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2958 62),Z7206,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4274 u100 100),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z5337,Z1309,Z1309⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7530 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z538,Z4496,Z538,Z538⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R Z5469 u100 100),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R (R Z7682 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z906,Z4792,Z906,Z906⟩,⟨(R u44 Z1820 44),Z5634,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2752 62),Z6840,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4823,Z958,Z958⟩,⟨(R u102 Z1962 102),Z5690,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2817,Z6953,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z178 76),Z4021,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1128,Z5236,Z1128,Z1128⟩,⟨(R Z2188 u108 108),(R (R Z6054 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3006 63),Z7318,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z380,Z4342,Z380,Z380⟩,⟨(R Z1356 u92 92),(R Z5377 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2440 44),Z6426,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3319,(R (R Z7587 u64 64) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4564 u100 100),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5521,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2605 113),Z6620,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3538,(R Z7730 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z4852,Z988,Z988⟩,⟨(R u103 Z2012 103),Z5738,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2868,Z7086,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z255 14),Z4197,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5265,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2237 u108 108),(R (R Z6188 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3047 u127 127),Z7386,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4397,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1382 u31 31),(R Z5421 u100 100),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u113 Z2508 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4661,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5547 u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2652,(R (R Z6736 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3589,(R Z7807 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,Z4891,Z1019,Z1019⟩,⟨(R (R Z2054 u38 38) u39 39),Z5838,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u49 Z2908 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z305,Z4240,Z305,Z305⟩,⟨(R u29 Z1261 29),Z5314,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6254,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3080,(R (R Z7509 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z505,Z4450,Z505,Z505⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R u49 Z2525 49),(R Z6510 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3427,(R (R Z7663 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4771,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1757 102),Z5601,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2682 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2133,(R (R Z5982 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u62 Z2965 62),Z7219,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4290,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1316,Z5346,Z1316,Z1316⟩,⟨(R u109 Z2356 109),Z6366,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7555,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4502,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),Z5490,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z921,Z4800,Z921,Z921⟩,⟨Z1825,Z5643,Z1825,Z1825⟩,⟨(R u102 Z2770 102),Z6850,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z4807,Z927,Z927⟩,⟨Z1830,Z5657,Z1830,Z1830⟩,⟨(R Z2782 u126 126),(R Z6877 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z147,Z3994,Z147,Z147⟩,⟨(R u93 Z1088 93),Z5218,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z2152 44),Z5996,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u103 Z346 103),Z4313,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,Z5358,Z1327,Z1327⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6400 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3307,(R Z7565 u64 64),Z3307,Z3307⟩⟩,⟨⟨(R u76 Z548 76),Z4526,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1492 93),Z5499,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,(R (R Z7696 u64 64) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,Z4833,Z968,Z968⟩,⟨(R u102 Z1967 102),Z5699,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2832 103),(R (R Z6974 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z194,Z4028,Z194,Z194⟩,⟨(R Z1143 u88 88),Z5243,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2199 44),(R (R Z6122 u24 24) u88 88),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3017 63),(R (R Z7334 u24 24) u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z392,Z4350,Z392,Z392⟩,⟨Z1362,Z5399,Z1362,Z1362⟩,⟨(R u80 Z2477 80),(R Z6446 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3325,Z7610,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4573 u100 100),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u93 Z1591 93),Z5528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,Z7742,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z4861 u100 100),Z997,Z997⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5747,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2878,(R (R Z7095 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z276,Z4211,Z276,Z276⟩,⟨Z1191,(R Z5274 u100 100),Z1191,Z1191⟩,⟨(R u44 Z2243 44),Z6212,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z466 14),Z4406,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1403,Z5428,Z1403,Z1403⟩,⟨(R u113 Z2513 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R (R Z7646 u24 24) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4678,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5569,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2663,(R Z6778 u64 64),Z2663,Z2663⟩,⟨Z3613,(R Z7851 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),Z5195,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2066 103),Z5847,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u113 Z2934 113),Z7160,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z321,Z4261,Z321,Z321⟩,⟨(R u93 Z1286 93),Z5322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6272,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7516 u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z529,Z4470,Z529,Z529⟩,⟨Z1428,Z5458,Z1428,Z1428⟩,⟨(R u49 Z2531 49),(R Z6528 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R (R Z7674 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z883,Z4778,Z883,Z883⟩,⟨(R Z1788 u39 39),(R Z5610 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,Z4814,Z933,Z933⟩,⟨Z1834,(R Z5666 u100 100),Z1834,Z1834⟩,⟨(R u63 Z2792 63),Z6903,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z163 u12 12),Z4004,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨(R Z2993 u126 126),Z7307,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z357,Z4322,Z357,Z357⟩,⟨Z1341,Z5366,Z1341,Z1341⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6408 u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3312 u126 126) u127 127),(R (R Z7570 u24 24) u88 88),(R (R Z3312 u126 126) u127 127),(R (R Z3312 u126 126) u127 127)⟩⟩,⟨⟨Z555,Z4534,Z555,Z555⟩,⟨(R u93 Z1496 93),Z5510,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2588 49),Z6592,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3521,(R Z7710 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z4839 u100 100),Z979,Z979⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5712 u100 100),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2843,(R (R Z7041 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z5252,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨Z3029,(R (R Z7341 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z414 1),Z4358,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z5405,Z1369,Z1369⟩,⟨(R u49 Z2492 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R Z7631 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4652,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5536,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨Z2645,(R Z6688 u64 64),Z2645,Z2645⟩,⟨Z3569,(R Z7767 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z4865 u100 100),Z1004,Z1004⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5771 u100 100),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2888 u88 88),Z7101,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u102 Z286 102),Z4226,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1197 u88 88),Z5295,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2248 44),Z6240,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3061,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R Z483 u12 12),(R Z4429 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1408 u92 92),Z5437,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2517 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3412,(R (R Z7654 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4693,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1733 u38 38),Z5577,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2672,(R Z6805 u64 64),Z2672,Z2672⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z5201,Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z5863,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2947 62),Z7202,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z329,Z4269,Z329,Z329⟩,⟨(R u93 Z1299 93),(R Z5330 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2317 109),Z6288,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7521 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),Z4493,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1438 u12 12),(R Z5466 u100 100),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2551 113),Z6538,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R Z7678 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z897,Z4785,Z897,Z897⟩,⟨(R u103 Z1809 103),(R Z5614 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2743 62),(R Z6836 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z4820,Z953,Z953⟩,⟨(R u44 Z1838 44),Z5687,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2805 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z167 u12 12),(R Z4010 u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5230,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R Z2184 u108 108),Z6024,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2998 u126 126),Z7311,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4330 u100 100),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1353,Z5370,Z1353,Z1353⟩,⟨(R u109 Z2421 109),Z6416,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3316 u126 126),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4561 u100 100),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),Z6606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,(R (R Z7722 u64 64) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z4845,Z984,Z984⟩,⟨(R u103 Z2008 103),Z5733,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7083 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z244 u101 101),Z4190,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1164,Z5262,Z1164,Z1164⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨Z3041,Z7367,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z440 65),(R Z4381 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5418,Z1376,Z1376⟩,⟨(R u49 Z2505 49),(R (R Z6462 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4656,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5544 u100 100),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2649,(R Z6708 u64 64),Z2649,Z2649⟩,⟨Z3582,(R Z7790 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R Z1012 u24 24),Z4886,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2049,(R Z5779 u100 100),Z2049,Z2049⟩,⟨(R Z2892 u88 88),(R (R (R Z7107 u24 24) u88 88) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z300,Z4235,Z300,Z300⟩,⟨Z1254,Z5303,Z1254,Z1254⟩,⟨(R u44 Z2256 44),(R (R Z6248 u24 24) u88 88),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3068 44),(R (R Z7506 u24 24) u88 88),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z499 76),Z4444,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨Z2522,(R Z6498 u92 92),Z2522,Z2522⟩,⟨Z3418,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4768,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u38 38),Z5593,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2678 u100 100),(R Z6817 u64 64),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),Z5205,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2121 109),Z5976,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2959 62),Z7209,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4276 u100 100),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1310,Z5340,Z1310,Z1310⟩,⟨(R u109 Z2323 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7533,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4498,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),(R Z5470 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R (R Z7683 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z907,Z4794,Z907,Z907⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨(R Z2757 u38 38),Z6842,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,Z4827,Z959,Z959⟩,⟨(R u102 Z1963 102),Z5693,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u103 Z2819 103),Z6957,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z179,Z4022,Z179,Z179⟩,⟨Z1138,(R Z5237 u100 100),Z1138,Z1138⟩,⟨Z2189,(R (R Z6056 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3009,(R Z7319 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z381 80),Z4344,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1357 u92 92),(R Z5378 u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6436,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3320,Z7589,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4565 u100 100),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5522 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6622,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,(R (R Z7731 u64 64) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z4853,Z989,Z989⟩,⟨(R u103 Z2013 103),Z5739,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z258 14),Z4198,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z5270 u100 100),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2238 u108 108),(R Z6190 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3048 u127 127),Z7395,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4401,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1383 u31 31),Z5424,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2509 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z755 80),Z4662,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5548 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2653,Z6742,Z2653,Z2653⟩,⟨Z3591,Z7815,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z4894,Z1025,Z1025⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5839,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u113 Z2921 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z306,Z4242,Z306,Z306⟩,⟨(R u29 Z1266 29),Z5315,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6256,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3083,(R (R Z7510 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),Z4451,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,Z5450,Z1420,Z1420⟩,⟨(R u49 Z2526 49),(R Z6512 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3430,(R (R Z7664 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4772,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),Z5602,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2687 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z5212 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z5984 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2970,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u103 Z342 103),Z4292,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1317,Z5347,Z1317,Z1317⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6368,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7556 u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4513 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1488 93),Z5491,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2574,(R Z6566 u64 64),Z2574,Z2574⟩,⟨Z3496,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z922,Z4801,Z922,Z922⟩,⟨(R u44 Z1826 44),Z5644,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u102 Z2772 102),(R Z6855 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40164 ok40164)
