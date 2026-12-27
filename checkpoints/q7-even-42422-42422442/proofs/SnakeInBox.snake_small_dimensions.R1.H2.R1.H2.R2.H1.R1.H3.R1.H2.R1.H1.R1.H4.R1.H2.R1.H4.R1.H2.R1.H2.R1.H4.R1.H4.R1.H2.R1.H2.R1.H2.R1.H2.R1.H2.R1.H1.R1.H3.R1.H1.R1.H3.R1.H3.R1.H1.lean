import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s35443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893584719896) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 810733698323562524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 882790748511567884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135039063399416036) (lf 747672310303211528) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7305658333200028598407) (lf 105564391891008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 11543085086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269854691524) (lf 140747891441684) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7047159865) (lf 9002839851673342902292) (lf 7047159865) (lf 7047159865))) (node (node (lf 9961448974183116652550) (lf 14362632278) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 1008923975550238806) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 882796796832153638) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 14496235600) (lf 3490077) (lf 3490077))) (node (node (lf 2080563219) (lf 7084324422609508073488) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 138005219688518) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 1153040265016705092) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 1135014318682636312) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 138005219213324) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080995317913796782) (lf 1062924286098538504) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 110512261111943) (lf 810742501865848876) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 963875879145439262) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116066455) (lf 138005219295254) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 8707836062781040951318) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1140957193) (lf 1080987068958376032) (lf 1140957193) (lf 1140957193)) (node (lf 532537) (lf 8265006130714777223212) (lf 532537) (lf 532537)) (node (lf 15101321431) (lf 135251071557670) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 16510681192) (lf 3260711) (lf 3260711))) (node (node (lf 31337759285257) (lf 8265006115321614434320) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 138553498501216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 17181925456) (lf 16040927463) (lf 16040927463)) (node (lf 3309935) (lf 140753058463824) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 1008895937198424092) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8855247889082935050268) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845455) (lf 1130522263255973902) (lf 16040845455) (lf 16040845455)) (node (lf 1153054011731837160) (lf 16509927436) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7379454317793767399556) (lf 1008901984982138926) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583834129) (lf 1135039055815114782) (lf 7583834129) (lf 7583834129)) (node (lf 12691792317210438467608) (lf 16846225512) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304157569216) (lf 11140726822) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12013723795) (lf 8855121781696298680336) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 8265006131814288850990) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 140754334187576) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359035) (lf 882796791798988838) (lf 3359035) (lf 3359035))) (node (node (lf 7969822186296669536392) (lf 810740302104395800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940559313576148996) (lf 882790748243132424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 140754334580840) (lf 132506789404841) (lf 132506789404841)) (lf 3383707))) (node (node (node (lf 1543626759) (lf 1335326) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 8855401011470265925660) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 828747553519894548) (lf 1728659) (lf 1728659)) (node (lf 139104664576181) (lf 130851414065166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321394720907) (lf 1080962877555081268) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 864790095776448564) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 108864805060676) (lf 3211529) (lf 3211529))) (node (node (lf 12147925139) (lf 900799095143383056) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 8855337974269622157364) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 138005219672132) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 891820483728162884) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651873420) (lf 8855247886883911794712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14430036103) (lf 135250333204488) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 666607517010395144) (lf 15906726059) (lf 15906726059)) (lf 10939924496)))) (node (node (node (node (lf 548871) (lf 900827138058944536) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 1008892084880654364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333810761) (lf 85221547048972) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930598572) (lf 1107986672530161672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 40133852274697) (lf 1597608) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 963865983540641822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269451923604) (lf 747682760361295894) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 206715166064696) (lf 1062930883168305172) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 91269867634726) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 16375513168) (lf 3440927) (lf 3440927))) (node (node (lf 118207768879239) (lf 8855211853688846254096) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 8855446067257749012544) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 138003205521488) (lf 15906676901) (lf 15906676901)) (node (lf 3539297) (lf 1062958370958999622) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 8264916049926136627228) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 16845488142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211053) (lf 140753998249992) (lf 7584211053) (lf 7584211053))) (node (node (lf 92919001325701) (lf 900827139401121836) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071952929991475342) (lf 1008916274136809502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513899808129212) (lf 107763145932836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 79724190736521) (lf 1135039058432458864) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 117659287601196) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 1130511270958104632) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391789) (lf 17181802604) (lf 3391789) (lf 3391789))) (node (node (lf 84122774184073) (lf 8265042144118633463824) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1130480481410842632) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527)) (node (lf 3424633) (lf 1099009158747635792) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000375941) (lf 1134996726765027356) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 7896071240443822080028) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783528078) (lf 1071941932995690510) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753663541480) (lf 972854491232206860) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476770955) (lf 1080971124630487086) (lf 11476770955) (lf 11476770955)) (node (lf 1369155863667114000) (lf 900814494748966956) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 123709622509769) (lf 16846274670) (lf 123709622509769) (lf 123709622509769)) (node (lf 1157563658807279808) (lf 16510140454) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 29139004465171) (lf 6346382602065745772560) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 138001863278660) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 1108019659892752422) (lf 3522875) (lf 3522875))) (node (node (lf 237595) (lf 1008898685709058072) (lf 237595) (lf 237595)) (node (lf 1026930679425286276) (lf 85221278613512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 140754334613612) (lf 128108474212521) (lf 128108474212521)) (lf 3539327))) (node (node (node (lf 4764917767) (lf 123156241842206) (lf 4764917767) (lf 4764917767)) (node (lf 3020251173) (lf 9298239962830412316700) (lf 3020251173) (lf 3020251173)) (node (lf 14564352197) (lf 891797948303196180) (lf 14564352197) (lf 14564352197)) (node (lf 16980549813) (lf 882783597659455502) (lf 16980549813) (lf 16980549813))) (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 900825489865244736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 129755526299716) (lf 3195149) (lf 3195149))) (node (node (lf 99516071190661) (lf 1134986279256309776) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575917) (lf 138550545711156) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 138001997496390) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 9002902928456405270596) (lf 3342663) (lf 3342663))) (node (node (lf 1288081172555055126) (lf 109961363914776) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 44535120453701) (lf 698136016963354636) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613)) (lf 1080943082922598416)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 783718704608559132) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125765) (lf 1130531059214909452) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503521126143666995246) (lf 8707745983091911983112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9740205143286557491204) (lf 123158389915744) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 900818886352863262) (lf 7449468971) (lf 7449468971)) (node (lf 12617996333166656897094) (lf 1130512368188047382) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2056427) (lf 130851950936086) (lf 2056427) (lf 2056427))) (node (node (lf 783705509597364358) (lf 16912449571) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1396146674166186006) (lf 7084360466799689891884) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 16980353181) (lf 1044926383417786406) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 129756868477016) (lf 3195173) (lf 3195173))) (node (node (lf 963853893275631750) (lf 7895990169053459496976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12886466734) (lf 123158724870216) (lf 12886466734) (lf 12886466734)) (node (lf 9003074085041038983332) (lf 138004547862608) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342697) (lf 1153040265150922822) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 95667980976156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 828747553117241358) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 90169349013516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110511187435657) (lf 1080958479508570156) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485265) (lf 15033171998) (lf 3154485265) (lf 3154485265)) (node (lf 6510288983) (lf 16845930564) (lf 6510288983) (lf 6510288983)) (node (lf 3129438) (lf 129753378816036) (lf 3129438) (lf 3129438))) (node (node (lf 9731948680) (lf 6346364587667236257808) (lf 9731948680) (lf 9731948680)) (node (lf 101716973658265) (lf 9298122878036193493036) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457315920) (lf 1130522266074546232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 17181868148) (lf 3309873) (lf 3309873))) (node (node (lf 119309428007063) (lf 131951059927056) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 10402988040) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 140751985139800) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 140753999036520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 94568939094046) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 109961632350236) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 138005219229710) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880275) (lf 140746884251660) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 878307492533633076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1135001675372658732) (lf 16308936883) (lf 16308936883)) (node (lf 15101272217) (lf 2097307) (lf 15101272217) (lf 15101272217)) (node (lf 3219847) (lf 12348686392) (lf 3219847) (lf 3219847))) (node (node (lf 10182836929063844724740) (lf 8264843985735028801552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564843) (lf 9298122879135705120814) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1130531062973005892) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 1062950674377605176) (lf 3506497) (lf 3506497))) (node (node (lf 1269899) (lf 8264916047727113371672) (lf 1269899) (lf 1269899)) (node (lf 12027736542807803314182) (lf 1044920334828765192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 138005220016238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 92369916657680))) (node (node (node (lf 11208302727) (lf 131954482479134) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 105564391079966) (lf 3020201997) (lf 3020201997)) (node (lf 14832836805) (lf 1130522263658627092) (lf 14832836805) (lf 14832836805)) (node (lf 16577872102) (lf 101165002326036) (lf 16577872102) (lf 16577872102))) (node (node (lf 702640716170477700) (lf 1135012670153392192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025331) (lf 13423149128) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 17181474884) (lf 3244303) (lf 3244303))) (node (node (lf 12147990677) (lf 864783497096069136) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 109964048269376) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130531063107223622) (lf 7852630117) (lf 7852630117)) (node (lf 3293521) (lf 1062957271447371844) (lf 3293521) (lf 3293521))) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 10403020812) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429734148749317144620) (lf 9127460872) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 878287699444989976)))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1080956280015552540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119310502125705) (lf 1130534357749841932) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058031) (lf 8707754990291166740488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 92918464454791) (lf 783720896249823267) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 1080962874132037662) (lf 25841409253391) (lf 25841409253391)) (node (lf 122610110881991) (lf 1130533258909286422) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585662906428) (lf 1107976777864888342) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 44531361898509) (lf 1008923970718318659) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 17181638744) (lf 3326245) (lf 3326245))) (node (node (lf 13745439023113) (lf 98965710602256) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197744825) (lf 8855401035659521736776) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 138005084799056) (lf 7047274535) (lf 7047274535)) (node (lf 3342701) (lf 1071975465952673872) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9297942725255005323292) (lf 92919941079177) (lf 92919941079177)) (node (lf 13624729743) (lf 891797947900542990) (lf 13624729743) (lf 13624729743)) (node (lf 132507192107241) (lf 118756651761676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7379382255801213173892) (lf 900815593925050414) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583686673) (lf 1080981565829988382) (lf 7583686673) (lf 7583686673)) (node (lf 6510288969) (lf 2056272) (lf 6510288969) (lf 6510288969)) (node (lf 141304224686273) (lf 17181212708) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5570224147) (lf 7379382255796850196496) (lf 5570224147) (lf 5570224147)) (node (lf 101716906541208) (lf 8264952088618760306734) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153045214564942040) (lf 1130537659237564472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 1107986674409209892) (lf 3359031) (lf 3359031))) (node (node (lf 119309428007049) (lf 8264843990133075312664) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 747682759421771784) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 1130534363923857512) (lf 7584161895) (lf 7584161895)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 107214463729694) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884049936) (lf 738675560972320788) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2007157) (lf 108861181181966) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 12080930868) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 11678318638) (lf 31339638579221) (lf 31339638579221)) (node (lf 778333) (lf 828752501791981604) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190675) (lf 774698303697960976) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466523) (lf 105565196386356) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 1108004267937693752) (lf 3195205) (lf 3195205))) (node (node (lf 10478164998020038606860) (lf 7084360455804573614104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 1071941932593037320) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 17181925622) (lf 7449976939) (lf 7449976939)) (lf 810737552788455440))) (node (node (node (lf 13355835527) (lf 107213927809068) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 138549740404766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564237461) (lf 1071941933398343700) (lf 14564237461) (lf 14564237461)) (node (lf 135805928259798) (lf 130851816718356) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 774704907479523460) (lf 963880284506996808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103916265447573) (lf 14362673238) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056395) (lf 135250937339940) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 129755660517446) (lf 3522841) (lf 3522841))) (node (node (lf 17044108140563) (lf 1008898685172187152) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107741) (lf 9298059838636526469184) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1130534361642156102) (lf 7852564517) (lf 7852564517)) (node (lf 3211609) (lf 140750642348100) (lf 3211609) (lf 3211609))) (node (node (lf 1368227) (lf 9298167903037351002136) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 747682759690207244) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091621) (lf 134149546344456) (lf 139104396091621) (lf 139104396091621)) (lf 774708756306296856))))) (node (node (node (node (node (lf 90117) (lf 864780748853870616) (lf 90117) (lf 90117)) (node (lf 10773348927599370608674) (lf 864776894657314844) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745221) (lf 1130511268005314572) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298240007368016167084) (lf 1153012773199069192) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1122313) (lf 109962438402120) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 963864884028997662) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990910679371776148) (lf 10403102742) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 206715971502168) (lf 1107986673335468052) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 1080987067146436704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 15570108496) (lf 3522845) (lf 3522845))) (node (node (lf 2080563207) (lf 7379472327789397770256) (lf 2080563207) (lf 2080563207)) (node (lf 12685058221) (lf 8265105220901695832128) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 140750777180230) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 140753998741572) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 89620666892316) (lf 1597579) (lf 1597579)) (node (lf 3154436103) (lf 7379472334386467536924) (lf 3154436103) (lf 3154436103)) (node (lf 128107668906121) (lf 140747891376140) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 1098953083654373384) (lf 1974385) (lf 1974385))) (node (node (lf 84122371432581) (lf 864785697394393132) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384938639) (lf 1008911876090232862) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 11007123492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 140753998364694) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 44531361882121) (lf 1135030262339436640) (lf 44531361882121) (lf 44531361882121)) (node (lf 466969) (lf 8855301941074556616748) (lf 466969) (lf 466969)) (node (lf 1843423) (lf 138005219426342) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 17181769832) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 8855301925681393827856) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441922748) (lf 9298167937122211463254) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 1044953871208480856) (lf 16577798375) (lf 16577798375)) (node (lf 3342703) (lf 1071986461069115472) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1008892084880957468) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 9297969746852769595420) (lf 101716168319113) (lf 101716168319113)) (node (lf 130856783528134) (lf 1044920335231418382) (lf 130856783528134) (lf 130856783528134)) (node (lf 1153054011731837160) (lf 17181016076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 1080959575597105187) (lf 1138699) (lf 1138699)) (node (lf 1369155863667130412) (lf 783720904437121068) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 15101272279) (lf 15838961772) (lf 15101272279) (lf 15101272279)) (node (lf 141304157438144) (lf 118758396592166) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14161207443) (lf 9297843639466133225488) (lf 14161207443) (lf 14161207443)) (node (lf 1414163271698956314) (lf 8855301942174068244526) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 7969876236634862157862) (lf 3391803) (lf 3391803))) (node (node (lf 972878684850667656) (lf 864783497632940056) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1459221259480481796) (lf 1130511267736879112) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608430249) (lf 1071986464089030764) (lf 128108608430249) (lf 128108608430249)) (lf 3408255))) (node (node (node (lf 2617368583) (lf 548894) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 9298122869240100470812) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 134149948997646) (lf 16443662517) (lf 16443662517))) (node (node (lf 95117487743115) (lf 1135006073083625524) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 900818892795478068) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 13153992772) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 9663922192) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150015983770) (lf 9298059832039456702516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 140750642962500) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591))) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503777927) (lf 138005219180552) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 6124994647185017716744) (lf 16040943819) (lf 16040943819)) (lf 13087408144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200834072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1080949679992324124) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 137998105182220) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135039063399366828) (lf 7305793433487435923464) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9739988966106397196292) (lf 117659019796566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763625100) (lf 1008901980485435422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854576788) (lf 882790749182656534) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1693417238545760312) (lf 1153055654958497812) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 95669054717996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101304989) (lf 137999850012710) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 2015312) (lf 3490079) (lf 3490079))) (node (node (lf 83573018345606) (lf 7084333429808762830864) (lf 83573018345606) (lf 83573018345606)) (node (lf 16980091053) (lf 9298167925027583557696) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 127553751547984) (lf 16443547845) (lf 16443547845)) (node (lf 3178857) (lf 1098987168514834502) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1089541) (lf 1089541)) (node (lf 127004935774343) (lf 9297933718055750565916) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262138234951729288) (lf 738675560569667598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856913489) (lf 78074720927756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664260750) (lf 1080973869248479262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 12349300792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 108862657576996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 79724123619464) (lf 1135039060579942512) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543129) (lf 123156845821996) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 1130512370469748792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 16510730350) (lf 3178801) (lf 3178801))) (node (node (lf 101715094462613) (lf 8855337954478412857360) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 698136016694919176) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047)) (node (lf 3449251) (lf 135255903027280) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 1135014318951071772) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 8265006121918684200988) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130856783495310) (lf 1130534357884059662) (lf 130856783495310) (lf 130856783495310)) (node (lf 140753663525096) (lf 1044912086343876620) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13624254603) (lf 1135002774548742190) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 11544100908) (lf 1466419) (lf 1466419)) (node (lf 123709622509721) (lf 16846323828) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 17181229094) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 6641530507245635469328) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 972885282054144068) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 253979) (lf 1080956279747117080) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 1099009161364930670) (lf 132506789159081) (lf 132506789159081)) (lf 734170311808974864))) (node (node (node (lf 4765048839) (lf 123151745310750) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 94569274638366) (lf 3020251149) (lf 3020251149)) (node (lf 16443449555) (lf 85222083919892) (lf 16443449555) (lf 16443449555)) (node (lf 16443547829) (lf 140753998299150) (lf 16443547829) (lf 16443547829))) (node (node (lf 95118293082253) (lf 1008913531800387648) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568007182266614972436) (lf 12886278208) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1827027) (lf 1130531060825522212) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 774711504548495376) (lf 10268876933) (lf 10268876933)) (node (lf 4362575901) (lf 8265105214304626065460) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 972886381565771846) (lf 7852597349) (lf 7852597349)) (node (lf 3178833) (lf 1153030369411907652) (lf 3178833) (lf 3178833))) (node (node (lf 1288081172555055118) (lf 7896107267041817853976) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 48933166964805) (lf 698139315498287116) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 101164197019656) (lf 68727060930605) (lf 68727060930605)) (lf 1080953530431176720)))) (node (node (node (node (lf 1335429) (lf 963877532842246168) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 810740302372831260) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 1062934733606715404) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194347) (lf 9002893888271801679880) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740205143287027277830) (lf 131952670957680) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154436111) (lf 12080021534) (lf 3154436111) (lf 3154436111)) (node (lf 103366625961301253300994070) (lf 85222218137622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 16510009366) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 170428060811302) (lf 7379508371979579588652) (lf 170428060811302) (lf 170428060811302)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 130856380121176) (lf 3227941) (lf 3227941))) (node (node (lf 117657945956486) (lf 8264925050528321617936) (lf 117657945956486) (lf 117657945956486)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 130852286480464) (lf 1892455) (lf 1892455)) (node (lf 3195245) (lf 140753998757958) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630585349) (lf 900809546141335580) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 7895990175650529263644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1925323) (lf 1130504671069667342) (lf 1925323) (lf 1925323)) (node (lf 7584194665) (lf 91268860657676) (lf 7584194665) (lf 7584194665))) (node (node (lf 110512261177481) (lf 1135001675037114412) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583686701) (lf 16107044894) (lf 7583686701) (lf 7583686701)) (node (lf 5973401673) (lf 13288824902) (lf 5973401673) (lf 5973401673)) (node (lf 25636487262) (lf 130852890460196) (lf 25636487262) (lf 25636487262))) (node (node (lf 9731932296) (lf 6420151563962208682000) (lf 9731932296) (lf 9731932296)) (node (lf 106115288604825) (lf 8855446056262632734764) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 1130533261190987832) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375413) (lf 2097398) (lf 3375413) (lf 3375413))) (node (node (lf 101715094446217) (lf 138548129792016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 16845438984) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959)) (node (lf 3375485) (lf 1108019664724590702) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 95668450738206) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 8855337961075482624028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62127843385361) (lf 698140415546802196) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 82472901722126) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 900818886352863267) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 810743601713020974) (lf 16308920467) (lf 16308920467)) (node (lf 14564270233) (lf 2097403) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 118759604551736) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 8855139796094808195088) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564827) (lf 8855446057362144362542) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1062957274601717828) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1071957873766563896) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1130531058946473992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 140753461534830) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 774708755769425936))) (node (node (node (lf 13355786375) (lf 138549404860446) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 109962437656606) (lf 7315234853) (lf 7315234853)) (node (lf 16443482329) (lf 1044920335634071572) (lf 16443482329) (lf 16443482329)) (node (lf 16577872086) (lf 107762072190996) (lf 16577872086) (lf 16577872086))) (node (node (lf 774698310208405636) (lf 1135014321366990912) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 963880282695057480) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 1130534359360454692) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 13288210502) (lf 3178773) (lf 3178773))) (node (node (lf 12147925125) (lf 900812294115098640) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 7896107289032050409536) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1062958374113345606) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 1071964470836330564) (lf 3408215) (lf 3408215))) (node (node (lf 352291) (lf 8265105198911463276568) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 16845471756) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091627) (lf 118756383326216) (lf 139104396091627) (lf 139104396091627)) (lf 89620398456856)))) (node (node (node (node (lf 1335431) (lf 1080953530968047640) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1134999475544096796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 1098963530625744908) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 9002902895471056437256) (lf 16175194287) (lf 16175194287))) (node (node (lf 110510650499207) (lf 783720904101576748) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810471) (lf 1135006070465789982) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415303) (lf 1071941933532561430) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585126035516) (lf 1107986673469685782) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1140973577) (lf 1080981571400237142) (lf 1140973577) (lf 1140973577)) (node (lf 3825639449) (lf 7379562415175108132908) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346069) (lf 8264952072126085890064) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197728441) (lf 123159664394326) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 16510050384) (lf 7449927751) (lf 7449927751)) (node (lf 3162479) (lf 135254426452048) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 7379508363183486566428) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040681615) (lf 85221681266702) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 127552744914956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7379454313395251101828) (lf 900827139535339566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362444817) (lf 1135024762163740702) (lf 4362444817) (lf 4362444817)) (node (lf 53332287234073) (lf 14496784472) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224555201) (lf 101166210285606) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 105565532782744) (lf 8855247898978539700270) (lf 105565532782744) (lf 105565532782744)) (node (lf 123709958095064) (lf 135252278706203) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408183) (lf 8707908128071660404772) (lf 3408183) (lf 3408183))) (node (node (lf 828746454143238280) (lf 10200793112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1459221259681833026) (lf 1130494775062216712) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7584161865) (lf 1099005862830047336) (lf 7584161865) (lf 7584161865)) (lf 3506557))) (node (node (node (lf 1543577607) (lf 105564055535646) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078722576) (lf 1130493676355878932) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389566565) (lf 9530114062) (lf 8389566565) (lf 8389566565))) (node (node (lf 24740957888517) (lf 1008905279020367907) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864371) (lf 1008901985317683246) (lf 64325255864371) (lf 64325255864371)) (node (lf 761939) (lf 1130504672546062372) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 134152767569976) (lf 3514795) (lf 3514795))) (node (node (lf 10268876947) (lf 783705503086919696) (lf 10268876947) (lf 10268876947)) (node (lf 2056371) (lf 8265006135112823734324) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1098986071620747332) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 1108013064030847032) (lf 3227973) (lf 3227973))) (node (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490512007) (lf 1130534357481406472) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 76974940848136) (lf 7315742763) (lf 7315742763)) (lf 864780748316999696))) (node (node (node (lf 11208417415) (lf 95668787241006) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 810742494416699422) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443449493) (lf 1130534358286712852) (lf 16443449493) (lf 16443449493)) (node (lf 7852597337) (lf 134150351650836) (lf 7852597337) (lf 7852597337))) (node (node (lf 1171471) (lf 1080973872671359048) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 15033761888) (lf 101716973625493) (lf 101716973625493)) (node (lf 1663131) (lf 138005219409956) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 130855172161606) (lf 3375389) (lf 3375389))) (node (node (lf 2080579607) (lf 1080956279210246160) (lf 2080579607) (lf 2080579607)) (node (lf 12953559221) (lf 117660629778496) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1098987171132375110) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 8560262135479863541828) (lf 3359067) (lf 3359067))) (node (node (lf 1400995) (lf 92369445961756) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 1130494775330652172) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 16509894664) (lf 132507057823917) (lf 132507057823917)) (lf 878296495538143256))))) (node (node (node (node (node (lf 155653) (lf 878307490654584856) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 900805692213149724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080994218402152620) (lf 7231952413996934955016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 40133852209159) (lf 109964250382408) (lf 40133852209159) (lf 40133852209159)) (node (lf 1062944631225090188) (lf 1008900880973791262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854691476) (lf 16845553686) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 206715971502136) (lf 882786896194338836) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 1135030262674980960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369885) (lf 891803996086911014) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 15838576720) (lf 3359007) (lf 3359007))) (node (node (lf 5838725143) (lf 94567664025616) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 8855401031261475225664) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 140754334302278) (lf 16443613413) (lf 16443613413)) (node (lf 3490145) (lf 972886377069412422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 107212852936732) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 94568469331996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296258756) (lf 698140415144149006) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946281) (lf 135249057677320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 878307491996762156) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 1135012667535654942) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 16845668388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 91270471270436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5435957261) (lf 1135030259721961539) (lf 5435957261) (lf 5435957261)) (node (lf 35737953542169) (lf 109962706092076) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 140748629696550) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 134156257230956) (lf 3326247) (lf 3326247))) (node (node (lf 48932092846089) (lf 109960827043856) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922744) (lf 9298239994716249522262) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 1099008059235991632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 1080953531236483100) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 7379562406379015110684) (lf 128105521160357) (lf 128105521160357)) (node (lf 122059348295822) (lf 1130531059349127182) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507124990184) (lf 738667310071709708) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1006739467) (lf 1080959579020197934) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862459154448) (lf 810742502201393196) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14564384969) (lf 16846258284) (lf 14564384969) (lf 14564384969)) (node (lf 1157563658807279808) (lf 129753513033766) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 7748434236364146507923) (lf 702640708720492560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 109962840309806) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 1130512371275055172) (lf 876645) (lf 876645)) (node (lf 3440955) (lf 972868784883367974) (lf 3440955) (lf 3440955))) (node (node (lf 972878684850651272) (lf 900812294651969560) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15369576645) (lf 891797947497889800) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 1130534364192292972) (lf 132506789388489) (lf 132506789388489)) (lf 3441023))) (node (node (node (lf 4764852231) (lf 1597470) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 8855446047466539712540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 882790749048438804) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 16509943822) (lf 16980549861) (lf 16980549861))) (node (node (lf 95118293049483) (lf 12885426211) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 12080971828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 972867689868099620) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 118760409858116) (lf 3293449) (lf 3293449))) (node (node (lf 99516339658901) (lf 1008885487810887696) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 123157382692916) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 140754334285892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975))) (node (node (lf 1288046537603203086) (lf 8265006119719660945432) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8486466154191170060422) (lf 140747891343368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 7305586267904576503816) (lf 16040943787) (lf 16040943787)) (lf 1008885487810928656)))) (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 1134992876326076444) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 972862741059141644) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999))) (node (node (lf 79791760533807327459983364) (lf 117660831776854) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1135002771930857502) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 101165136543766) (lf 2072827) (lf 2072827))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072797) (lf 972868789379727398) (lf 2072797) (lf 2072797)) (node (lf 3522847) (lf 2097232) (lf 3522847) (lf 3522847))) (node (node (lf 963853893275631750) (lf 7379481334988652527632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091037) (lf 9298239982621621616704) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 138004279394384) (lf 16443547813) (lf 16443547813)) (node (lf 3211625) (lf 135253218426950) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 783718705347707014) (lf 7084333436405832597532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1044953874296258696) (lf 1130493675953225742) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584211049) (lf 81373255860236) (lf 7584211049) (lf 7584211049))) (node (node (lf 110512261111941) (lf 13087637548) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 1135017065582231582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 16845832248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636487262) (lf 11006509092) (lf 25636487262) (lf 25636487262))) (node (node (lf 79724123619464) (lf 684626310210977808) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288703145) (lf 131952938975276) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 101165472284728) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 17181818990) (lf 3211569) (lf 3211569))) (node (node (lf 101715094462601) (lf 9298059812248247402512) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 698139315229851656) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015)) (node (lf 3539321) (lf 140753863868496) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 11275624478) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 8855301932278463594524) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770662473870) (lf 1098963530759962638) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 1062926485121794060) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 434227) (lf 1008900885806055468) (lf 434227) (lf 434227)) (node (lf 119311441666201) (lf 2015387) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 107764488110136) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 7379400270195359711248) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 131953073193006) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1130522266879852612) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 1107993272821252152) (lf 3375425) (lf 3375425))) (node (node (lf 1286299) (lf 7379472332187444281368) (lf 1286299) (lf 1286299)) (node (lf 12027736550504451858498) (lf 972862740790706184) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461640) (lf 1130537662861443182) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878285499884830736))) (node (node (node (lf 9597689991) (lf 123158389325854) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 95668786282526) (lf 7315234859) (lf 7315234859)) (node (lf 14564352149) (lf 137998642053140) (lf 14564352149) (lf 14564352149)) (node (lf 1135041812513980596) (lf 90169885884436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293049477) (lf 1080969474624847936) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 1008911880922333248) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 1062939682415673380) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 134153572876356) (lf 3162383) (lf 3162383))) (node (node (lf 12147957909) (lf 783718703803252752) (lf 12147957909) (lf 12147957909)) (node (lf 8389140541) (lf 8855446060660679245876) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 1130522267014070342) (lf 7047258181) (lf 7047258181)) (node (lf 3211601) (lf 972885277557784644) (lf 3211601) (lf 3211601))) (node (node (lf 1288081172555022350) (lf 123155503644696) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 107761266884616) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1134996725959720976)))) (node (node (node (node (lf 1597573) (lf 1008895936929988632) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 11275567132) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1130533258238197772) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090799) (lf 891787498379329544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9740205143287027277828) (lf 131954482937968) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7449468967) (lf 963869282075574302) (lf 7449468967) (lf 7449468967)) (node (lf 12617996333166656897046) (lf 972862741730230294) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1711436585663037532) (lf 17181098006) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 9346855575561) (lf 16912449603) (lf 9346855575561) (lf 9346855575561)) (node (lf 170428060811286) (lf 98967589650476) (lf 170428060811286) (lf 170428060811286)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 134154915053656) (lf 3260709) (lf 3260709))) (node (node (lf 117657878806662) (lf 8855220860888101011472) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575929) (lf 138551887888456) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 138004682096720) (lf 7449944167) (lf 7449944167)) (node (lf 3244397) (lf 1044953867785797712) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 8264925057125391384604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663115) (lf 882790748645785614) (lf 1663115) (lf 1663115)) (node (lf 7584194641) (lf 101164465455116) (lf 7584194641) (lf 7584194641))) (node (node (lf 110512261243017) (lf 810743601377476654) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362461201) (lf 16912449566) (lf 4362461201) (lf 4362461201)) (node (lf 48934106505241) (lf 16845946950) (lf 48934106505241) (lf 48934106505241)) (node (lf 25636487262) (lf 134151425392676) (lf 25636487262) (lf 25636487262))) (node (node (lf 1204243) (lf 6641512492847125954576) (lf 1204243) (lf 1204243)) (node (lf 105565532881064) (lf 9298167914032467279916) (lf 105565532881064) (lf 105565532881064)) (node (lf 141302345490649) (lf 1071957876786708536) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 8781397866791225835556) (lf 3391797) (lf 3391797))) (node (node (lf 119307280490633) (lf 9298167898639304491024) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 738675560167014408) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391869) (lf 140753999134836) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7231862348606289805445) (lf 107214061027358) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 9298059818845317169180) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1130485979774369812) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 91268994875406) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 900818892459933748) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089970077883973778) (lf 864786797241565230) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709622395033) (lf 747687708499165220) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 127555697705016) (lf 3260675) (lf 3260675))) (node (node (lf 10182836931263069331460) (lf 9297861653864642740240) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 2056383) (lf 9298167915131978907694) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 135252278902840) (lf 3547567) (lf 3547567))) (node (node (lf 10478020865789331144716) (lf 95667712540696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12027736550504384708614) (lf 1062934733338279944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110232232) (lf 138005220065396) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 774698305241579536))) (node (node (node (lf 10134610055) (lf 138551552344094) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 1376286) (lf 7315234829) (lf 7315234829)) (node (lf 14832836757) (lf 1130531059751780372) (lf 14832836757) (lf 14832836757)) (node (lf 135805928259798) (lf 9932767252) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 774704907479523466) (lf 13423108168) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702322573461) (lf 1080973873006903368) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 1098968479434702884) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 118760544075846) (lf 3195157) (lf 3195157))) (node (node (lf 6641530511650192507012) (lf 11275468816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 8265042170506912530496) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3424599) (lf 1098986069003206724) (lf 3424599) (lf 3424599))) (node (node (lf 417827) (lf 8855401009271242670104) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 127552476479496) (lf 132507057873069) (lf 132507057873069)) (lf 107212584501272)))) (node (node (node (node (lf 1597575) (lf 1080971123154092056) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 6420241642551826022428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 1130537656284774412) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 972852292208951304) (lf 16040943791) (lf 16040943791))) (node (node (lf 92919001325703) (lf 878297596391964716) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 900825483422728222) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441649815) (lf 1130534358420930582) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 882787995705966614) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 44531361898505) (lf 1135024766928781398) (lf 44531361898505) (lf 44531361898505)) (node (lf 466997) (lf 105564659515436) (lf 466997) (lf 466997)) (node (lf 6376054815) (lf 1098969578946330662) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 130857453863016) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301641) (lf 7379562399781945344016) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115624304824) (lf 138552827412566) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 16846340176) (lf 7449927719) (lf 7449927719)) (node (lf 3244399) (lf 140751984590928) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 963859940924637212) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 98966515908636) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966907023) (lf 137998239399950) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 129751768203276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7379454317793297612932) (lf 11678277678) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834157) (lf 1080987063388209182) (lf 7583834157) (lf 7583834157)) (node (lf 6510288921) (lf 16846094424) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 107763280150566) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12013707411) (lf 7895891089861657165840) (lf 12013707411) (lf 12013707411)) (node (lf 864792845361676440) (lf 105564793733166) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 140752589668572) (lf 138005219573816) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 8781695104366632828964) (lf 3424567) (lf 3424567))) (node (node (lf 972861642219094152) (lf 963853888912605208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1459205866317692932) (lf 828747552714588168) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282160193960349040712) (lf 1130537662458789992) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 109962102112286) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 138548935098396) (lf 11611234443) (lf 11611234443)) (node (lf 1761491) (lf 747682760227078164) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 118756785979406) (lf 8389566517) (lf 8389566517))) (node (node (lf 80999653353768227677749252) (lf 1008905283517022260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 1080959579355742254) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 882795697320525860) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 16510287928) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 810727101253795856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 109963242962996) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 1153051259327840312) (lf 3293509) (lf 3293509))) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118210990497927) (lf 1098963530357309448) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235)) (lf 878307490117713936))) (node (node (node (lf 13355901063) (lf 107214062026798) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 864785690750451742) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832672917) (lf 1130537656821645332) (lf 14832672917) (lf 14832672917)) (node (lf 7852597305) (lf 16509992980) (lf 7852597305) (lf 7852597305))) (node (node (lf 25840603766799) (lf 1080973874818842696) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 16107503728) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956932425629850) (lf 140748495478820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 16510402630) (lf 3391773) (lf 3391773))) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 123158187999296) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733)) (node (lf 3391835) (lf 8707836088069808390212) (lf 3391835) (lf 3391835))) (node (node (lf 1466531) (lf 774704900767727644) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 828747552983023628) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091565) (lf 17180983304) (lf 139104396091565) (lf 139104396091565)) (lf 783715955561054232))))) (node (node (node (node (node (lf 90119) (lf 900809545872900120) (lf 90119) (lf 90119)) (node (lf 10773348927598900822020) (lf 10469228572) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 1130512367516958732) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399415980) (lf 7305739390291907379208) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13745036271621) (lf 1376419) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062952877763674252) (lf 11677319198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070428668052) (lf 738675561106538518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 206715971371064) (lf 891794095449096212) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 96216999387271) (lf 15033720928) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 1135039058768003184) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843421) (lf 1130512369261789222) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 15972810832) (lf 3408159) (lf 3408159))) (node (node (lf 118207768879251) (lf 8264916043329066860560) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 9298122889031309770816) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 118757658394704) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 1044943972181082182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 92369916755996) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 7895981168451274506268) (lf 96218610196615) (lf 96218610196615)) (node (lf 972888033719779464) (lf 10403037198) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856946257) (lf 8781713103371979554824) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 110510650499205) (lf 900814494413422636) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 13422362654) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 11141341222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 101166076067876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5435957257) (lf 1135030264486920288) (lf 5435957257) (lf 5435957257)) (node (lf 4362543157) (lf 8855337969871575646252) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 16510713964) (lf 3326251) (lf 3326251))) (node (node (lf 10330573028832560971784) (lf 7896107262643771342864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441906360) (lf 698134917183275016) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831)) (node (lf 3375481) (lf 140753326932048) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 1080971123422527516) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 105563585773596) (lf 128104447385737) (lf 128104447385737)) (node (lf 130855441318030) (lf 1130533258372415502) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663541484) (lf 9002749775282748817420) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9597722763) (lf 1080959575597277230) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667130384) (lf 864785697729937452) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 14564384921) (lf 15973179502) (lf 14564384921) (lf 14564384921)) (node (lf 141303352131776) (lf 130853024677926) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1220629) (lf 756690508969115664) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 9298059828740921819182) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 107762542051396) (lf 843843) (lf 843843)) (node (lf 3506491) (lf 1062940778772955174) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 11275534360) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 1130512367248523272) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 1130537662727225452) (lf 132506789388457) (lf 132506789388457)) (lf 3506559))) (node (node (node (lf 2617434119) (lf 117660831105054) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 9298167905236374257692) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461493) (lf 17181032462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337380) (lf 1008905283852566580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 1130522264732368932) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 127556503011396) (lf 3326217) (lf 3326217))) (node (node (lf 10537345173) (lf 1080943082922557456) (lf 10537345173) (lf 10537345173)) (node (lf 4362575925) (lf 131953475846196) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 108862053679174) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8707755023276515573828) (lf 3293511) (lf 3293511))) (node (node (lf 10551960965571011592206) (lf 9298023787849274884120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 140754333794312) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138821) (lf 10201096216) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 774711505353801756) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 1044920335097200652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 7969876220142187741192) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205138888510980100) (lf 123156577935456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 864790088797028382) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 891797948437413910) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 10066984982) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 16107724912) (lf 11745222791) (lf 11745222791)) (node (lf 3825524759) (lf 8855220876281263800364) (lf 3825524759) (lf 3825524759)) (node (lf 1810589) (lf 1130522264866586662) (lf 1810589) (lf 1810589)) (node (lf 3178789) (lf 127557845188696) (lf 3178789) (lf 3178789))) (node (node (lf 117657945956498) (lf 95667175669776) (lf 117657945956498) (lf 117657945956498)) (node (lf 12953575599) (lf 117661166649416) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 129752774836304) (lf 15369543845) (lf 15369543845)) (node (lf 3309929) (lf 140750776565830) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 810737553593761820) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487970) (lf 7379481341585722294300) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1044953874296242312) (lf 747682759824424974) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584211025) (lf 82472767504396) (lf 7584211025) (lf 7584211025))) (node (node (lf 92919001391241) (lf 1008900885470511148) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362461229) (lf 14362001438) (lf 4362461229) (lf 4362461229)) (node (lf 1777753) (lf 13154607172) (lf 1777753) (lf 1777753)) (node (lf 3129454) (lf 118758262374436) (lf 3129454) (lf 3129454))) (node (node (lf 9731948684) (lf 756688309945827344) (lf 9731948684) (lf 9731948684)) (node (lf 106115288703129) (lf 138550008840236) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348688) (lf 138001057972280) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 16510779508) (lf 3244337) (lf 3244337))) (node (node (lf 119307280507017) (lf 123154966773776) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 1130484879457419272) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 138005219835992) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 17181884496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 13087604766) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9298023790048298139676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192777) (lf 135250333253646) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 1071933684510752780) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 864790095440904244) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1080958479844114476) (lf 12148170899) (lf 12148170899)) (node (lf 15101272265) (lf 2056438) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 108863999754296) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931263069331474) (lf 85771570872336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564851) (lf 8265105211006091182126) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 1044942876092203076) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 1107994372332896312) (lf 3408193) (lf 3408193))) (node (node (lf 1269907) (lf 94568200896536) (lf 1269907) (lf 1269907)) (node (lf 12027664485213765386246) (lf 1130522262853320712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461608) (lf 135255903395950) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 89619861585936))) (node (node (node (lf 10134560903) (lf 131952334995486) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 98967321215006) (lf 59926403964941) (lf 59926403964941)) (node (lf 14161584277) (lf 972862741596012564) (lf 14161584277) (lf 14161584277)) (node (lf 135805928259798) (lf 91269397528596) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6346382602072256233604) (lf 1080971125838446656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 1080969474960392256) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 1130533259848810532) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 16510386244) (lf 3211535) (lf 3211535))) (node (node (lf 10537312389) (lf 810740301567524880) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 9298167918430513791028) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1044943975603830854) (lf 7047258149) (lf 7047258149)) (node (lf 3244369) (lf 1044942872669454404) (lf 3244369) (lf 3244369))) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 698140415009931276) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016824881924623630630956) (lf 108860778528776) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 734172511369134104)))) (node (node (node (node (lf 1138823) (lf 1008889885857701912) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1008898685977493532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107668906183) (lf 1071941932861472780) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194343) (lf 7969885227341442498568) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122371432583) (lf 138549740724348) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449468943) (lf 1008905279020367902) (lf 7449468943) (lf 7449468943)) (node (lf 119311441748167) (lf 1044920335768289302) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585663037500) (lf 7305658333195195957270) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1140973581) (lf 16913031292) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1130533259983028262) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 16510550104) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 7379508356586416799760) (lf 1253401) (lf 1253401)) (node (lf 175926223011896) (lf 8265105225299742343240) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274567) (lf 134150821412944) (lf 7047274567) (lf 7047274567)) (node (lf 3309933) (lf 1062968266563715152) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 8855220867485170778140) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040681671) (lf 1130511268139532302) (lf 16040681671) (lf 16040681671)) (node (lf 7584161873) (lf 9395896332) (lf 7584161873) (lf 7584161873))) (node (node (lf 6198790635083801870468) (lf 864786796906020910) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834159) (lf 1008923970718318622) (lf 7583834159) (lf 7583834159)) (node (lf 5973401625) (lf 1269840) (lf 5973401625) (lf 5973401625)) (node (lf 141304224686305) (lf 16510124068) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1543675923) (lf 7084234350616960499728) (lf 1543675923) (lf 1543675923)) (node (lf 105565532881048) (lf 98967723868206) (lf 105565532881048) (lf 105565532881048)) (node (lf 141302345474265) (lf 1130534360702631992) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 1153012775078117412) (lf 3424565) (lf 3424565))) (node (node (lf 119309428007061) (lf 85772107743256) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1071984265065775208) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 1105927) (lf 98966985670686) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 117658213859356) (lf 3154485291) (lf 3154485291)) (node (lf 1513271053890756680) (lf 16845537300) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9224480056519836713138) (lf 101164599672846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888523) (lf 900827139937992756) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 900815594260594734) (lf 1482805) (lf 1482805)) (node (lf 1008925627905540248) (lf 1130494776941264932) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 129754720993336) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 92368640655376) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466539) (lf 7379562419573154644020) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1071964473856475204) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 140749837041720) (lf 3178821) (lf 3178821))) (node (node (lf 10478164998020038606868) (lf 8264925054926368129048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430052551) (lf 1130533257969762312) (lf 14430052551) (lf 14430052551)) (node (lf 1080992018976014504) (lf 140754334679156) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 783715955024183312))) (node (node (node (lf 11208351879) (lf 94569275613228) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 123156577386526) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443449541) (lf 1130533258775068692) (lf 16443449541) (lf 16443449541)) (node (lf 16577773782) (lf 129752305074196) (lf 16577773782) (lf 16577773782))) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447589) (lf 1135017068535447624) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 963862688898400272) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 8855337980866691924032) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1071965573368102982) (lf 7852564549) (lf 7852564549)) (node (lf 3178841) (lf 135253084209220) (lf 3178841) (lf 3178841))) (node (node (lf 1351843) (lf 8855446045267516456984) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 130851011411976) (lf 139104127639725) (lf 139104127639725)) (lf 92369916723224)))) (node (node (node (node (lf 1204363) (lf 1134996726496591896) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 135250333237260) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 1044909887320621064) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187370119) (lf 810742494416699427) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 12885426206) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 1130537656955863062) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 1062931982679932950) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5435957263) (lf 1080987066810892384) (lf 5435957263) (lf 5435957263)) (node (lf 4362543129) (lf 7896071249239915102252) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 1130537658029604902) (lf 778271) (lf 778271)) (node (lf 3227943) (lf 134155988795496) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 105562780467216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151800) (lf 131956428636256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 17181139024) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 1062977062656868432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 963877533110681628) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 8264952078723155656732) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040648847) (lf 972862741193359374) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347177) (lf 134149814779916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7379454317793767399558) (lf 13087653934) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583670289) (lf 1135030259721961502) (lf 7583670289) (lf 7583670289)) (node (lf 5973286937) (lf 15570526312) (lf 5973286937) (lf 5973286937)) (node (lf 141304157569248) (lf 108862791794726) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14161191059) (lf 8264825971336519286800) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 7896071250339426730030) (lf 499763) (lf 499763)) (node (lf 140752589668568) (lf 140749837656120) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522871) (lf 1153055656032239652) (lf 3522871) (lf 3522871))) (node (node (lf 972878684850667668) (lf 1008889885857398808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953940559313576148996) (lf 1130504670667014152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 138005219967080) (lf 132506789404873) (lf 132506789404873)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 109964249595934) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 8265105201110486532124) (lf 15772000427) (lf 15772000427)) (node (lf 1990867) (lf 1130494775867523092) (lf 1990867) (lf 1990867)) (node (lf 16980549875) (lf 129751902421006) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887652990688889487364) (lf 1008905279020490804) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864357) (lf 1135002774884286510) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765570287955020955674) (lf 1130511269615927332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 17181376568) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 864770297587548176) (lf 10537312403) (lf 10537312403)) (node (lf 2056363) (lf 8265042163909842763828) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 135253084823620) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 1108019661100711992) (lf 3342661) (lf 3342661))) (node (node (lf 990895282651873428) (lf 8264952076524132401176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503909063) (lf 1130537656016338952) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091)) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 98967322124340) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 900814488306286622) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443285653) (lf 138005219278868) (lf 16443285653) (lf 16443285653)) (node (lf 7852466233) (lf 17181081620) (lf 7852466233) (lf 7852466233))) (node (node (lf 81604190059559036492267526) (lf 1135017070347386952) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 16912810108) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 17181491270) (lf 3440925) (lf 3440925))) (node (node (lf 5838675991) (lf 6641602564839673528336) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 131954281152576) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 135253219041350) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8781623064364780814404) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 783712100156686364) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1130504670935449612) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573)) (lf 810737553325326360))))))
set_option maxRecDepth 524288 in
private def p35443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443e8878766a2630ecc2be804d08260f22892c581224941361d985a3082e4132897c59b07a144b62a1908ca25707e411951298b4a104c893c5810ba5025600181008127024c0008094a24b104c2e651238b3e4232890c3a92231447e0858130a23b1bf4383511b84c60d8a84cc43f02611d6684c8758a23300cc1e050538b4e414a88bc29304494456373874b0ed242b2889c45d095944468108762895712ac392510f8efe1c8a886c5a91ffa442e2ad8620a21341cc3c55107852a0892882c3a90aee0f02255c74b0ed20f42254c4a909d612aa881c4c7209d3916018802d1c8944063c790ff81221b963bf86e4a1fb06bc03780bca1f716bc03983e4a1f3010409490c4a1ef15fc2e9506383de418a378c7a50de143d624e83e4a1e70044006818aa1e307c411290a301210c361248423017d0c261868347061143be0e585170d623f240f450ed8a4a0f5c251501f8a0e148429d4df980fe407a29ec1670a1e12120c9c5230a79063e0c98019031d379e7988eb905c639fa6efcddf1bf20b8c6f350eb827605d2305c507099e14ea303c60b0a96181a874c44b0886033c08850e78b1e087a0eec50f03b911be23784fca1cb177431050e3818e03ba870c64d0cd9437e326858b0cd94376283853aa1b7183422150d98ac600a286bc5490a96188286ac4ef088907860e681e08f231d2c3c846cd8d9a1e2a102c1ef006e09dc10241e18a1e0782869c64d1ff943460638110a19f149427e50c5818e03ca33bc68d0d8519ce33985550ced057e0af90c4846b07e42d88234a19b0e3c81550cb89c2139422145418a0e419229fc54109c214fa3a4c7c906861d543a450c9862a431e3e2873d8f561cf2862c50f1f75430e141828b04ba03c2860c1cd03c142fe1c78620a17b031c07850bb83a2073407850b983f60974014508d80be423285bcfc7066605d285ac38f073942ce08481308ec31b7c366c6cd0ec20f42858c45f0cad42be00d8564a15b167c1e8c3ab07a14276018909ca15713c422250a9875601ac1e950a786960d7414050a583f216b42b250a39fa61b7a850c23d0b5a01c4118509f80da418284ec1ef07ea0174102909b811e1c4638890998f621b82397c7a50e5d425e2de8225212b3f4c3c547718efe1dc2849c7af0e5542460928e3ea11f41cc3b5508d87560f44845c08f21131d843d786dea10f10341f98bc6a10b096c1524c7d9a720b7463e508380da1112840c5650d1e194427e507f8b0a18ec83ec69f0c0141ee2d085cea0f307bc80a8208a0ef0dac1cb47a98f721a1c36cc6d90f510efe1d483be879b0eac1e650758e1e41ce3d78760a0e307bc102506f80de02e2836c46b09f941ae0368073088941a62d085cca0cf0ea42b683ff077d1bae3758712a0cb148c29d506385ba15bc01d8206a0c3096c0668110a0bf417c09281171cb5417e715811f1c6d03e633486a681eb03d400780f8a0bb072c0bd81e88da3199432f85648d531e143c38750892b12543ba8708874f1a3435386a90c9a16142b243a583ee01142c682fd04860872060c3a7068a0e9205fc0c1001a02fa367c00b0da21b3a82dc0cb01e5416629790578d6641563df8780a0a707e411f8232a0a315bc102504f88ba129a826c49b07c9412e2d38232a09315fc2e7419182760642823c3b103ee014c01446f58f621bd23cdc7af0f3531266258c4909f94116820878ca087163c02983c88ebb1dfc3ae50418f621c4281fc64d0ce940f616b8336a03304f41b14719893619d236bc6d70e3103460e880d08e0b4064382470d841a00a236ec70d0a5e1b743c4502fa05e1c1281dc60d055540e62d88232a06f07e411a50358282062a819c13b031540c61c481dea05f1f043c0502d82de057c014415b82b605ac014502b84b60aaa0efc50f03bd406e80d852ea0530ccc7fb502783f216cc11a502586fe0e8a375c7a50dd5405e1c083a28f3f073480b46f78f3e1bda3cac7a50f29408e34686a8a0431ec43ac501f8b6608ca004c009000215cc2f883bf0f2a1e943ad501d8dfa1e0a394c7b70e51406e3da8782a0331f043d947758db21dd2806c1cd2019405e1bf81e0a02b1d743bf8716a0270df47f850118eb21ec43bc46ff8e6e1eac37f500d8a224032807c7590f621e32806c38d03c1402e32e83730d3140262ee8602a00f1cdc3d587b8a00b096c15350038a9219c22ebc5d70cf619f476945d79daa19fc78745d58baa15242eb4f1f9db63c543408f1ea0031b6c3dd4fff81a617a47f84ffd8b5219c27f2c3751fc93fee3df87b29ff31ed47f74ff786fa0e727f7c3711fdd3fd6199839c9f8b0cbc7e24ff383f607f41b14ff184b60a1a7f7c5050cba1a627efcfdf072d3fb63a786fd8f6e1bf27f5c20b07060a027f4c74f0e6b1edc39a4fe7876a0edc27e4fe385da3f8a7f2c5050bd61a6a7f1c25b07060d8a7f0c1c90a0a075a7efc7b50e9d3f761c281651f753f6e16683149fb3141434c4fd782da07127eac70f1fa71ebc38d47538dba1d4a7e8c13b00513f3e22e84848f6b1edc3da4fcd8e9a3f2e3e087049f931f1c385c7870e151efe3e087be9f8f0cb47e2c37b07393f0e1c182829f831efc3e0874c8db71b6c3804fbf9c9a18a47274fbd871a14440efc1cd02ce077a7ddc1cd03bd3ee60e4850306d6075a7dbc1cb0a3207a2299c0b5038914c629984d90a61) (ReplayFast.packedGroup 6 0x1ac2cf9106a4634774387522fa3be16f2916c03f0ade48ac1df875720423f4c3c68225056616f2915c403244948a603182930b32424a913c6230b9947262d091c88e2b1c5437b8150a44b15ec911d071202b40541df52218b1e08720bcc1790d95269e4d3893902fa258290fc37d073a0d44143521d8b1e086a90dd041040d4866039841b0175485e0238421017548568d791a4a42700fc2b785bd0f1a4104838921184ce43e2907c03f077d47862cc91e0a41b1cec18a520b8a4e1b1a904c59f00d60a548785207807a0ef2902c5b3021608c28e5c59707e60f44839878b2395480e15192018b5a40da84bc2a3212d46ce8d991d888db11d4236516b80d245aa8ffc4bd08b547be2f091eea29b00e43b5c4590eda1dac81090732299450e032912f052e450a8fec2630ac947ee27584f3089147e60a28028a3ef13c427d8444a223444489751f5852e18428f9c3cb088d47c62f291ef819209928f6d1c123b147ae8ef91a4a3d316842be86390b9d479e83391c1a38211628f2c57d0b9d0e861c783a0a3c7148c305493d897a12c449e51e18ada18dc2de878b1fa645a28bfc3d10c5645fa8efc78b23bb41cc85651db82c205128ecc03920cd475e3269184a3ab403c1dd51cba39616f28e9c9c515e605f45395171844a1c7c7e9879d0f1645c430846d38da604028e8c5a30ba5473e1bf8fbaa39b00f488251cb8ace0f228e4c63d0b99471e2a183bea38b3aac1f48ea88da71bc436951c3a2220f4a8e0c7450eb546fe1e4858b090946f631b8af4a37701cc3db51b9808e46aa8dbcce119c613f28dad021077945368a683bea367403c8d251b1a34a15b401e91af8f1a46b681083bea35716041e449eb896212f44f551a99f9607a28b4c06322d1469e2cc8224a34b15b42de51a38b560f92847c5970c6e0f44847845a9e7b18dc3178f3ca34300d41de519f80ca4572878d0f1215946562c383c89e7718dc31a8f3aa32313ac2798444a2c30384014515da15a167c14990f08d7b1af406050f18ed21c9411250978b5a08c283fc03d077d414628381929e3f1bdc00547c18b660f923dbc5a507c91ec62d886708f5f10548ca47ab80ba43c23d2c599212d1e1e2b491608f0b177483f45d78bae3c7a3bfc05922d11df6314915c8ef7017488b476f83de414207cc68d01f11d9e28d86ac83af07240eb41e5839607920f5c1cb03d5080e0f78202841307bc104420183de0802103c1ef040d07660e481d883ab07240ea43bb87520eea1dec3a907790f0e1d483c283d3072c0f441e78396079a1e9c3ab07a508960f8822487ab0eac1ea47558806464239fc7550e7d1c0e3aa87028df31d5437c474b8f0e1e1212cc74b04b11b9e3a586e68e8f1dfc3b347378f561cda3a1c7b70e851b563db86d489bf1f0426f47398f821ce23a2c7a50edd1ba63d886e88d971ebc36544df8ef6137a3a1c77d09bd0d0e3a383428e4f1d141a146d58e860d0a12cc72704b1002e36a800a8da71b4c00546cb8d96002a0eec1cd03b944be032912ea03f130c80f430d83720c32873c1f721cd42860fc90a0a1631a3c85842058aea0812856c06b21593fde1c78ff6828b073c0a246578d1e195a132c1fb04c908c60fc8230845f07e411741db839a076a0f1c1cd03c5087e0fb821e843b07dc10e421983ee086210dc1f7043508b60fc822c8bcf1a442f346a78d1a1a9a352c68d0d490f961d983e485ab07f416a421783ee085a355c68d0d5546761bc8fd887930ec41e4519b80f640e23c9c5af0f25414e03d9052a04f01fc81350438762410a8ccc0290aae08c283ec5450c210a2e2c2907c850b0a141a4828aa32f13942245195808e0ecc2c583c8a327186c3225191807a0f0287dc4190766126c87d518f89c21394222518d8b0e44ea380c70106861e1c3a3518b847a4626038823383f216b4119518780e208f481c47258e961c928c2c5a90cdd425e0f882950c5a425a84ad0950b79460e023841f21f912ae2cb84aaa303145c82c517fa21216f28bec4f3095945ee0fc85b1045d40e60fc9038a2f31a7c86f82d702a145ae1d5916a88fb16c481f446f88fa11ba88cc3a90ada44623b0c5970ec145de08a808ea2eb01ec11a51738b2e0f428b8c5450b7945be01781a3012145b60868028a2d7123c1e9510783e2441a1e0c3a90ada0f028b4c599222d459e2b685950c5a16f28b2c121011d177e2ef84fc8f231b9c3c885bca2c71e4437351618c6616f28abc1b322ad457e851808aa1eb01f487a446d88da13f221ec43d09f91e4e1d9807d09420f92225c7b10f25111e22384ed08951bb63d786ec8f3b1e943ce515d84ea15cc89c515b8e360b128aac59f00d607c414a9154a12707c48495159836a455e02180bca2ab176411287a38c221c943a587a2a2a7030c080515184ea037a3a0c7c10e820d0a892c5a52249445e0f891168a73148c29c514f8afa177431c8604a29b150c1e8514b8dce1d2c3b483cf87560f3a8a4c1b5008602e26fcc1f91bf1412e0d480bc891707e48254487890e138c24551478b4640fa8a2c3d1228704043788764a28313cc27684a2a1270894163871ba1261c6a89fc59f00d612aa89ec5a70482449e2109126a2770ec402683c885f30be41778362a22b445404851398bb217c289bc6530ce144d62468672a1eb16941d9841721e944ce2ab85590051)) (q (ReplayFast.packedGroup 6 0x153c9f58c131aa635cc01c93ed19da086c11c823b17aa36cc090840727df165c84653ed84e222b29f5d3e727c54fa691c876ea7cf09cc45653e38a9e0ecc1d893e327cb09d445653e3980230145fa8573043608e411d8ba7181e00cc20386330b2e48529f0cc17182615a41a5835d050e073c1a981d117f20a9c14a889d04e62fd40fb9047005230041d98c0500d60fb43d2489d839e074444e889b00514f7e1398bf4a7bb07440e79047180201140278ba717d6101c8d840f98a1a0e1c07c53db82da0cc40e053d98b0e161424053d78a023f7c34d45e38d22178c27e53d583f607e415253d38a064bc29e8d00d00924e529e7c5170392140c3a153cd88ba131424153a186024e829e5c26105554f262fc85f30ac94f1e33086670ac94f1628b93c3a68a415429653c18a064ec29dfc5032762407429653bd8a064ec480e852ea77707ac9dcd02f0a594ede263939aa2fb14948be844ca76b117429283d7098a12949d9c17721dd4ec61ba80d903b1387e7b78e1f07de3e1a9d7c10907c2111a9d6c0d301f604ba9d5c09902614ea61c686a6a74f11ec83253578a224d5a9cac51127294e960b28308a74702bc09953a18b1a087a9cbc511272d0ab6113824a85530ab41a882a8a73f059c0ee537b870a4dea9cec10b0c360aaa9cdc16709054e660c481c2a72f05949cac38d1f754d4e2849352a603142c98053758a124dd29c9c60d04424e461c782a6a71f1404805538d88ca05127fac38f1fe94e2e1c09022a7130dfc0ef538780ee08b29c2c50903254e0e6fc8446a703183c9bfc51f0d654df621a80d0a6f705940ed5379828e4c2a9bbc38f1f894dd635d9022a217155488553738a1641929b8c2ff0cd91d2616687490d614dbe11383388a7311ec29c52b98ca64ae29b6c5090d76064a9b5c37b25b91ea63d4919ca6d31ad47e481e6a07703ec81d42198b120862803d00705cd4d9e3e287b90d62136434d53658c1e1aba9b1c60d02160aaa9b0c147095e07129afc5a90c414d7635c80c0a6b716342c486aaa6b314343535357871a408a9aac61b021611229a9c6b7032509e606982a7055a095487c827903fe093a99dc43526754d462fd85f50ac94d3e0518132a69b146c358534b84b6042c152534984160b3c18153478f7e4d1628b86b0a6870e2407581db02ae058c04b80af21724c7a97dc38b25f54cf6074933ca683082c181533f8c1e1aca99ec0e300514cee08280d0a673082c12553378a3e1ac299ac16d09094cce0bb81bca6630884189532f862a4cb639e8708a5f7142497d532b8b160f22994c5ad045d4b8635892e10d094c8e1c49322a64f142498053258c360a9a97dc6b725f54c8e28592d0a63f03ac98f53218f66402a98fc1db050e0a040b1931aa63b0a1c140931b8b12087298cc20b262e1a7c141531784160c1298ac37d25b94c4e22e84a4a623431c189530f81d64032986c3df0ac94c2e32c8306a613051c7dd44e389c64192983c16d069e0c1a982c4cb20c94c0e283930189a2419297fc07700514bf61478312a5f717f481152f987024b7297bc4b10a614bd63588fc903d54bce3df86b0a5e3052c0eb52ef8f864bb63da900aa5d70c2c974c35705054b9e1ce92e586a20a0a971c1711f753fee7fd8698a5c31b643e252df9ff61ac296ec38f07454b6e2758480a5b30ccc06052d78b4e08ba96ac58d04314b4e3dc86d90d154b4607590c0a59f0a0474bc25f0c0137fe2408051232937962c2866d0ab618026f1ce971bca01ac0348de29bcb3a5c6ff80671bc93a5e02d805d00be3a5a844c05d07f2167c048908907a54b362bd9252a59706a40c852c98b064b1e022821aa377106c8dd52c580b2046c04552c38342494438880929fa301d47e852c1824e024a95fc59f04494af6929812121354aee09d84a6a57304f416a52b780ee480a95ac0310242426c94b52b38242024a958c5990ade4abe31b85bca12f01dc84b52ad8e821ccc17452ab83021b3a950c02f25414aa6025821aa54f0b7410052a58af20b8c04592a38e22081a93dc04f24f5483e2bd920ea54310141df529f8c9e0b5294ec07b22554a6e027858d0602087294cc56d24c54a5e2b79252a52b15b4931808ea5271d3c1cb52918b2e0fec01885e58ade1262132c5e504c94a3e0198090a51b15bc2ca862d2472494a8bbc02d00b245da945c2371bf14a2624e84110f811e460168595024618ac24cc791011d125e24c849709f91c5638a8206a2ff16548bf52878af641c413390c4a50b09c416252838af2494a245c23b09154a062c0925c887b10e421e51078b3a441a93fc45924fb1d14371527b848a160c93cc2fb043949d616f9274a4ef15fc2e652758af2081a939c57b077d49c62cd802d02464232390c6f70e4149be2c0926d883a174a935c08f24d3428c1125267a4c60242932c5a5082e174a931d1ad0dc149862d385d2a4bf01ec245525d88260f2292dc5b30461496631b83f30b79495e0d7906ea4ab01b409481af0171494e01b827120e1494601e924f85ba081a926c423008a091c87e524b8b1a087290dd21b0f1949261c18ff0a48f160c20d92458b4a174a921c16d1f9d49060c38144a47f01bc0d680bca47b01c4245523b871e3f1a91cd0410f1a16f2867c45d219d48de01f857b077e0b743af86d7040d48d601f857b235948961389224a467) (q (ReplayFast.packedGroup 6 0x68c0c58c52a07f165427d84f109d213dc37086e50dea1e3c2de856f17ea3ab462c802d24e2068c8bc91b7026e16bc64384a1207d4a6660b8cf118f24a5c0d193e2a3ff13a427b8d271ab6358c8ff8d5e8b7312bc00483b90d0219ec2dc84e909ee2ef45ee8be517c247fe2c2864d0d3e4dc424145b98cf600cc94c91190eae40847e990730f1a459c2dc91a50c6e47fca0f942300be508425b8090a847508c6bd51ff80ba089415c808e8b734a6488c90210f1a459c3ad8745077212bc27484f70b2e16642dc848123fe508e6bf8d050c9a1ec28ffd41f024e47fc049529980664a62a10c05f07a5507e6048d9322ee10fc61d541d834a506e04992b3024e3022a0cc5dd2149505e1d883b3085550560e7849d031943660e781d10ac24362a09c05f282306940485133839e0744899540f8aa61822a06c08f281746d437054098afa501e31c85cca80b160420e9260a803163424453df824a2612004c00919852f5602d8199011523260238043090500261a5835d050e232400493df17622f5413a93ff95964fee0528985024a32da5eac02b06960d645d38047008a010c6008ced17ea4fec60785a117aa4ffc21190f7015209244e78bfd06060ca458a53ff89d213dc24153fb8ede1c5c3ae9067181147068e083bea7bf4f7c5f853f980be18cc2b483fb0b2e12629f5c40d087e35ba9f1c7170dca4aca9efc12104ea020c1a5835d050e04cc4c2515d864e34fa5eac4e909ee12223cbc759011d08163cb875d077d00265ea88c90056002410293dd04e615d483887130f2a45745ec80471aad45769ee857504e64572102c34b06ba0a1c146820527be4f8c5d3812517914f8e0228ca2a7bf15cc0158d1584e641c468a8716a2bb176431485f0840b00ac8ae8629040a2e9c0238045180233b45fa8573058a41c4225d0410e5908163148275058a1cb422590410efa08149eed3dd00a6011c5da53dd9782011466e515d982e2f6413a8acb014a2612004cbd5051a2324015800919da45742ba90710e261cbc8a882c50c5218d46c9400986ba0d4c5ea82a711920d2c143800922a3049c0908c088013013c0e881cf208e0a34015800922a218a49ee93df04ea0b14396873108961b943be808b18ca065c0cc93e1a1e6322a9eec62903a2073c823808f0dc21b8c810872f27c1454660b82751596084411b8b15063a34d2004c1d1039e411c00393dd0012024c37086e320421ba439793e322a2305a9f1c62927c30b1413a8c010ae60efa004c05b03a2073c823819727c2062c31485d917de322c13a8008a7c3017c63c8d7703424a2c69a53dd800e4f7c9ee8d570802364a9efcc01080230229eec62904ea0b1439693bb8dd2037a8aec02b19da2fd467881210c520b14396873108961ba4372877d19ba014462c915d0116001c06f515d839e065c0cc8d538316321a5eacbd51aa6328a6c7d163011d354e6a98bb11b1e2f546638ced0c520814389872f02420b1414a8ca709f613c481384429b8714649dd4d8f91922f546638ced1b1d36ce02e91069b1f17643148bf50aea00ac6c790709aa72fc4464834b06ba0a1c5ea8cc70c5217646768d530aea08146c7c7130f2a17c26b9c297022e0b126a9c1d116162b2c14b80a5022230aa5eacbd5198d304e2d3823097ab07440e7904711920114015834b06ba0a1c2ec86291826354c5d38bd517f208c42c985a727ba303a6a9c62904ea354c2b9877d16162cb43cb82950eba0efc6b98bb9080234226b9c2310b4e19126a9c2751782354c68082310b66169c6a18d4f00be0fec2b487911a8d354e14a8ac2982718a4027804503a2073c823802b182609d46a98bc118ca04846b98d01052a167402e82c50e3608926b9c1d1039e411c11b823b1a4e353c0d085951ae61e1c8b192b29ae70fec8138d429aa715cc3be87971a2b1d741e14c138c5217640228ba717aa2fe411d8c0f0b2a4f725eac2950b3a01743d1c7a3044923261a5835d050e073c1a981d11b1e45740fb81ff208e4fcc01483b327fe2f5413a93e3182e30046028bf927c20a9c3148295181e232412385cb174e0fbc45d4bd587660d741a98c131b86354c6b98bd5054e345414a88be97ab166c01c823904762f546d9812107de017c047862d22c646928aec34b06ba0a1c9f68ced99da4f7c6094ced84e209d46764c4998920a5c1498d18989313ec27884e909ee30bc14a8c489b1f0d2c1ae8287039e07449f58d8f27f250040fb904727e600a41d993fb17f22fa46008c0500c645741f683ef181e091c5d3540186a60d2c1ae828727d64fe41528d8f27f65002a01cd01052630d2a00cbf917d22fd4149827311394ffe1a5835d050e4fb29fec3b308894fce0e781d127e54fe66c7834b06ba0a1c9fc93fb84ea4fb29fccc090c6a4fe45fa827327d94fe621f8c051812073c0e881f7208e00a460083e91112243c47b861b0b9604440598428a7ef02cc2e58428a7eb428c04753f3843607dc2a78028a7db073c0e888ab115a00a26c7c34b06ba0a1c0e781d11b1e00a40fb8ced182609c44554d8f86960d7414393eb1826363c9f68cec9b1f34541d98d730b3e0ec46a980390a9e086c6c78db3048e2f5409083ef2119363e68a83b31ae601ac2cf83b11aa60fb42b68d8f0e8e0f426c7c59f0f1e49646c753f1a04244129f5c1cf03a207e401483b10766) (ReplayFast.packedGroup 6 0x7dc014820d23d1468601683b3039e0744a1481f70052013ca17805d011e1b8436f90211fa6441c6ab91a118f150bea1481d1039e0ecc0fb8029009e00b46848d1918ba18bc93f942d81262f540d18c8921ea3432a14c02d285234049128cd4a85300b402e808f0dc21b7c8208fd3220e33c49668d569a4b454446385a500120d740e7834b03a2411c2098281284e50a402e8d24a85307440e790470afa50a4692cd091a3233543178271164e18fc6925429805a023c37187450dbe3f4c88385cd0c4611646c954278c724492463c17906ba073c1a581d1181e2f446c58d110242509c6db88c71a9e411c1408ce9049e09c48bc896a918f509c6db805d024200b4200808f0dc21b7c8108fd3077e150c3bd88c6a84f0174090802d039e07443178295220e1c7c391872f0dca0b140478271080233a48238d4ea84b04ac4b65423805a4892a10c1cf039a013c17d81b702e9507e8798c96a7431694226520397f2346468291ff185d46f601680331801268e1a58353073926564ca903f13020acc4d1503f855e0adc4c4499592fa265415e898a9c8b166c84646eb8dc241049668d6281bf1bac06f4d739faa441a4acc031005a2fd2463c43f18851f5602793a08b730a9431041ef8476173a0bcc009118e17742dc83e706ba073c1a5835909ee07445d583b10b0e411c1408179174e2ed45e4827107e610240928bc5179a16ac21f91a3025a126c3e985650c12197c32b417986960d740e881cf0b722eac8238281118e0f9c207840d07f645446c38c091c8a3ab46b381ef04e24a5c21f91a30e1e1c5c0968c3b093a1b943ea8959018a016464981792589231e2dc81cf03a2231c8238bab9756101c2068d4697572f241ff8bc0918f16e40e888c7174e2f645da8bc90c5a09c494b81250e261cbc6b982c517560a3459dc1330221231e0e781d1081e101c20683fb22a2351c6c38c091c8a364c7568d67076218b413892970e261c5c39786e5058a0a5468481f9251200a4649805117aa31aa461c04f18ca04840168d5706ba07341a982ab186a031402c8297118e2b7451b88c304222cec0a4814b0d9e1b840454d979b52459c6a54c9ba2ce15b48d745b9976216e40049151193630346048637207d326e5d88c9b1b2e50bc31b8cb69b2f07440e78c9b208e00242c481f7176200b48a8941f0b720ecc01492030bba1814300820d237a508c3709021284218dc6a38d9f220a1a7c6cb5421a2f225ea8dec5b71b0e10bc8de520383a2073c64d904717624544a0f85b90b6e480c31b9421085e2e4aa10c5b91762454464d92030c6e07440e781f7076600a4027904703fe507c004942718ca50843709021284a27bca14813312f550a62c4820d0c0a154c26984c707c950960cb81992849508601692b317aa065c645d4151915480e0e881cf208e361c6c98d470c5a509a64dcbb122a216e4a1092031946326ca16541f976216e4004862322a2507c0169429285e4fbc901c4fb09e213a427b91b7256a4a3402e80591aee34149018c38a863350c9488cdca85f00b48a885b7039e07448238429285e4fbc6a1542f805a50bc6b3859700be363aa17c1f7039e07340e891d923661d7c47b8af114a2165c373802904224acc0278b5d029631a2a14cbb1001216e4a0f81cf09d213dc0e883b3285250b467281f7208e00a40278482a85b4ad494680591b5210fc61f5429801216e45d8941f193650a4651542b81ae1b2aa14c5b700122ec42dc941f28521924311915119360ecc01681cf03a207dc8238029009e509c6ab8c650b2a50ac2de856b1ab61a7ca1694311916066402d8bd50dbe3f4c4e39107285e3402a18c58904220834336855b0c1150be0e881cf208e357c24d84d30f8150b60e7849d032950ae016878d0f1e408437292b317aa065ca12d4152849509e1d9802d28561e343c790210dca509c8ec92b317aa065ca0a8c92a857459c8f68d92a853454464d83b3005a073c0e885dd0c7616aca1186e1204233f40fb8589208e15946b191d9220a365c3268d9aa84f073c0e881f7208e00a40278c6b23b23192a12c1cf03a2321c649904723b2322aa11c02d256645dc047819700b65054a114c9ba52e4ad4946871700b2016c37292b3032e505464d9423887e3092a0fd1510c46303481fd41f28462fd42b78031284a1b8437290210f1e509c2de8c010b2a104460b903f0936468aa13cbf5006215bc1df5425a836023c0cb805b2849508ea0f83b3039e07440fb8589208e00a4600802b009e2faca11941b17aa065ca12d41517dd508e37086e520421e3c8829167234a306c60b85990bba307c5fc864d2149507e0e781d1180a507c2cb805f208e30040198d8f9b1e4692a10c02d27dd507e5fa8c052523017c94853e38ada48529b8c4fb09e2110a94cc06b0f4947fe0628117228545e621f812ca28b01948a24c53893611f22dcc00906ba073c1a581d10b72314c5d38bc10b0e411c1408bb5251a2f642ee867b17ba2f9434f863b0c05354e0e792b3032e067c6a94c53895e00241ae81cf06960744340867b23fe411c140903f18a6306c67a92b5251a017402c8dcb1a3a480c626503f983e33e495a928d00be01646e78d7f087e313a629c1d1039e411c23f903f184633f462993e3252d40fe23f81d1039e411c34f86070c4618ec94c903f2836314e0e78197033e)))) (q (q (ReplayFast.packedGroup 6 0x17442be88c707ce0fd44c48d7713b718e4834498989f613c486d48c7a2a205e40e385d1118e301402f81cf03a226245fa9047237a300404786e1204244b41df498980be00241ae834b03fe00c4140808f0dc61d144ed914f182d231e0bc81c70ba200241ae834b005a26240ff81ed0502231c6a1914f24e2355a463c8c713120d2c1ae81ff05024fb41e38b24931305e40e385d1001213ec1ae834b09e213a427b8a23050246dc93889889447231c016915102f2071c2e881cf03a2411c5118d43162608ec682805d28192c4e0e881cf208e07dc0e68acb15e2285444484270052013c1098c6915ca052c26989c6944700b48a8805f2116017c0e881cf208e00b48a88179038e174404786e120422c4c11d8a229627071c4ba812d09f613c485683d10a86110c1df90971a01288e85683d1238e34024edc62f08b1231e0048179038e231c2e84989a29e33c2463c26709f613c48a784428ba3073c0e88c0f17a2362c6b7802d22a20fd402f85d104e233a40fb90470852353c47b8029009e31cc8da86e1011a065c0cc941e8ba3303c5e88d8b1ade454402f83f5005a073c0e681d1118e33a40fb90470852353c5288b2511ee00a4027821318e62d740a585d0918f017c1fa802d118744b495e45d1a81602320e3c179038e32fa0f6c4012449071e2e8800906ba0d2c2be81c70bba18e48f4823b2509071e2e8907d001215f42e885b303da0f9c4c481c703da2f946b184011b3d1bae3758d4b0802361a375c4050816351a0f6c1c703a2073c1d985d103f200a400481ed082e231c461863f184634fc6d881a528361b8437590211ac633f402792071901230e463915103da105c0e385d11186308c69f89db0126069465d49db9b3e276c3178dd293b71b848208d63259a2bf411d8cfc9187231c0f6841709d2071c0e881cf076617440fc80290056002427b88c317fa3004606941d0dc240848828c1b0d3e37940b984829187231c0f68417038e00242be85d10b66230c6a38d2d1b0e50743709041259a07bc75648c3918e45440f68417038e07440e783b30ba207e4014802b0b6600244ed8d571a4e288c317941b0dc24104589823b118648144bd4b1386ba0d2c1408cdd0c0e49d434f8d5a93b70d741a589db1b5218bc57e823b050233941388b2c93b700ac4ed862f1a6a5074370902124e6481c678804f18f1276e004857d06ba0d2c2e7823b05022cb430382710d3e336433f8cf4918f07b420b80090afa17442d9835d06962ef45e688c717ca19fc2e78bdd04761a7c4e6c2810c0d07b600481ed17922f6431788c7172507b627884fb089217448a881ed047645720f6c5d1038e0d741a5828103da43d45f889cd13b6508c511cd27034a352a4edccd9034a33924e6d41b0dc2410465792cd194507b68a884f109f611244e68bf104e207b24e6cbe11305260628f92f483db45447568cf119b2321c317819d24fe506a0e3c0090afa07440e783b30ba207e401484fb06ba0d2c2788359208e104c028828108922cec8a889811a4a41f418181c70f2607040f689cd04e23ab46728d5319e21b8c317874508b1071e1a5835906061f0427884f7094e05dc0e39026939b07345118b13139a052c63781a518c107b61a5835906062fd45f58bfd03420b744ed41c781f6071c0e6810b12c225344c1899706e20b3428f8bad03d9457692d810b12e541f611f8df89a4b07440e783b303f200a40288413208e16cc692823f24d9349607d85b3038e0d2c0e68359060640dc0858961129a260c4cb8371059a147c0f58bad8e0e1b54134826b17e9260600485d106960d740e881cf208e0a0459d9151130230242058c0d209a307a4c0c4f109f611240e881cf076607e40148051208e00ac1a5835913023ab46358271175a414c1818d2d05ba25fc5f0c10b204d2eb66498bd50dc241049539129047e34b24c0d027082607440e783b303f200a402890470afa16cc0858bad19e209c49138980975b104c0e881cf076607e40148051208e15f42d9862f130209c467e89898c7e17324c0c9890c7e25ac1a5835306b208fc181839f12fe45744c04b3b83a2073c1d981f90052014482383b9174e2f245ec93dd0c5e09c48948bad06960d6411f8bbd06060b7458c88c78c7e2f922e8c1cf03a2231c59d8ba717922ee40928d250ba22f6414a859d0c5e2f848238bb5006e09c4162872d0e5641043cd907d20e12f865e48bc107fa2f348268be08ba334941f388c70b4a0ecc2e84d25918e16941d981cf09d213dc0e88d25285207dc8238029009e174420b8482a85300244638d250c7217742be835d06964a1614086049a4b2cec5dc8bc9118e0d741a982a717b20a543178ad9168a172c5a64b3ba2a2231c004857d07660d740e7834b03a22cec5fc805d1a4a4a148de808f0dbe3f4c8839429182d4a166928b3b17f201748a881cf03a2411c9428959182e509e04790a3220d349659d8bf91812454446381cf03a210042058c01181a411c942847921ea256460b8beb17de06648af4b3b9a4a0ecc46385a516754a16463942700112cee1f384fb06ba13c41a981d10ba20a9c59d8448a343351c66e862f2509457e02e915f220d1746004857d06ba073c1a581d10bba18e430285d1050208340fb80289a4b454446380090afa0ecc1ae81cf0696074469291a12853177431c86050502) (ReplayFast.packedGroup 6 0x12c1414c95839a074407b4c87839e07440fc807f0051231e2bd803f0a8f426c8384181839e074446340ff83e21bb47e9822501fe151c0c086ca99030a4c4c74c6f8a3e07aa634c3f527d531862b485bc98032eac6c78d4697eb364c8838d0897cb14141bc869a97c33f341cb4bdd80fe496a25ac4b502fa32525ecc3f3211d2f3631d8cd0979313ec278844897830a4c4b64bad8a3e4cdc7e4905c96774a5c589c44b058925fe8b1878692930fd49384931852a456c88348fd9e3e054243cc19f091e42222e8c00917e2045c0908c2700da2ec20bcc62d11f902b601f9224801305e400488790ba202b44988d8b048247a2498c879015a24c481c8d9a926305e443c81f9179a02b46a3856d181200242e885dd06ba073c1a581d104720a0459d8ead24a641043c693fb00520ecc2a78d670c0a0fb42cb8623234902b60bc887903f22f341ae81cf069607341ac81d117e204945d68241047a08e41408bc1076600a402180a5015a02a418189a517920ffc5898c65129224c40a5897e979333a413893de97832f046a78ce91ade00e4138857b20e20fa480a4bc189f613c427484f70c6e2f645e091d923661d7c2cb86d7252e46da5e0cd4319ba165c94b856f24712eb60bc887903f22f345d68bc117922f661f983ff1a852f260e881cf10f207e45e480290ba2425c5f88125025e1f8a5e4cbad0c6e21e40bc81f9179a2fc4092835d0696011414091ed17912f065d6887902f207e45e685d10b5a08c45f8812506ba073c1a581d1076600a4022828117822f248ec875f0dae4a5c6514bc9808a2c4c5e48ac8978318dc1ff861b16262b3a5d6c00910f205e40fc85d123d2425c5f8835d039e0d2c0e891f7076600a4022828119d209c49ff4ba7a7fa00a22e8c17910f207e45e68ba70ba208e45e08bad17ea303c60b8c01177b00fc2b783ff235e459a5d6c17910f207e45e68ba70ba208e45e0834b06ba0a0427d84f10886049411c81f9179a13ec0e784f103a20ecc01480a5015a26942248111051a2ef49ef83ff17592f066048d471b26362c756928d08060fb46c38d6721f6366a2e8cba702f221e40fc835d039e0d2c0e885d126e20ecc014804505022b2a5decd4f19ba355c8d0844b252d2ee61d984428ba3099c5dc85d116752ee602293f28ba307e45e68b130ba20ffc6078bad84e233a22e8c1f9179a2c4c0e781d10ba22ef41d980290056010c5d6812504e233a479e91e6975b303c60b8beb0c6e16548d84ba789f605e443c800909e215f412085a71772110a59dcc0904e23ab2589cbad1801276e31f85ce90f305e41ae834b06a6074459d828110f22e9c4ed82a7162604425dcc41b0ba52c4e0898b1317822fc2589cbd91139276e43c800902f232dc59d834b06ba0a045898bb913b52ef627d84f109d213dc6028271236d2e9e43c8b1306960d7459d8281196e05e40048bbd17722e9a5dec9db174f329c14a8cc693b713ec27884e909ee10fc60291b71ade09c494b86370e2e1d748ec8d431b062f3431d88b090f30d2c1ae8b3b050232dc0bc8009174e276c624914f177a09c45e892970e2e1d7443c91d9280521e60928587008e2f343e9887901660f225e8cc43052634425deccd5052630aa4edc35306ba0a9445e8cb7174e04941a9835d054a2c4c1a58b3b050205e400481cf03a22f345de89db00522f445ec827119ba0ffc6744bd992fa02945614bd189f613c45e24bcd839e07441d8804700512ef665b8ba7024a0d4c1ae82a5162605e40e781d113b62ef40144bc5a29e11225decbc9134a029456b4ba786ba2c4c1a58b3b050232dc0bc800909f6073c27881d1180a2fe45f483b308922ef4014804718022e9c8a791e1181d2ef665b835306ba0a945fc8be9023e0a4c09787d6974f30048a783ff181d2c4e58983cb06960d7459d8281196e05e40048ba726e22ee45de8bc507e60fa46a74bc5824a2f145e489a5014a2bc25e4c0ad014e25d25e2c125039e07445e28028977b04940e781d1008e00a45de8bc5978a328c138887901661f4a5e2c8a7178309c46514bbd86960d641f983f119d2368c23b847904e236ec639830b05c622825dcc00906960d7459d8281229d2e9e5d38bf8976b477c9584ba7839e07445d38c010b0e011c1e4802907ce157c9048605182e18ec6114ba78b3e0fa49048c17229e303c31b91ea96272e9c2ae834b06ba2cec14080090a9e181465b817906a64c945894bad84e23372589c55d0a9e18141d883cb09f613c40e88111088618ec6b183e916252e9e27d83cb21552cee65b81d1039e07dc0bc80450052276c5f881d1039e07dc0228029208e32bc09283e90fc62c4e47b80b31111276e1d98cb2918f07dc022802891870d741a981d1022210fc1534879839e074443b8879005117461e59370838f0b7c5624179918e2f240e38d6700be276c8a88c0902f2174427d84f10886111459d91231a122c4c4618eac9677071c0bc85d100120f9c4c449db839e07444ac90472379231e0048179038e17442be84fb039e13c40e888c7174e2f144ed8bb5208e2f0401c83e926e2177431c8601088a2f9434f8bdd0aee0efc3ab9073215a2ee4589c23b212d001e1f4803908b245343b680072775288e198824a93b7071c27d84f108860d2c1ae81ff050200240bc81c7229e17424c4c57d13b5231e0048179038e)) (q (ReplayFast.packedGroup 6 0x1645f48c2b8236023a5f4c6df0dca3f4c3c791a717d1307e6178d93180301743d24bcd8106230c6c981130b2a18b4684805d1801179616383a7076603fc64380490bca31ac5e68d930b2a18b48d84bcd887e1b5e08d8c3a8bcb0e9c2b682c724c615b48d7808f0bca10fc8b38d928bcb016461d42c7874e03fc2f28bcd001a0134024804b183e049c31b8c2b087e30e42b691af22ce33c463c92c31b9e34d411a828d189e1d6c3af872f0dce1b5c1638093040e0e4c0cb903c989f459c88287551b96314c6cb4c3999ba31942b78d570b2a16f43c786e501262f540cb93e0985718dc0268127009601241d98cc3187233746328c350ade016404786e10dca41043c782070b7a0b8c2ca8d5b1abe30ac6ab4c39824e012c1d9808319860734627813101ea099c63486e10dca41043c7876f22ce441461c4c69811e01646134c4f8ebe1b9c047809300b2016c0cb90f3184930e66788cf919ea30ae2ee864d0b0a429260fc12701fe2f34024800d0bca0e9c60f808f0126017402d819718ba3224a0a81a31a19307e07f8bcd0096013400985e5074e1b943c78c1f18561b943c786e120420ecc6618d0117d217742d591051a3a1614690864d0ac930ae372878f2561307e66e8cd50ada18dc2cc85bc979b0e9c1d98c870bca03fc0e681d101ee42ec1338113179a1dbc38b86e5011e302602e8ca6979b42ec0898cc303a2073407b827f04ce0ecc6438cd50c6e0174498808f19e21b7c7e9877f179917961d383b301fe020c66181cd03a200ac0198031005e321c2f2918d01ee104413f8ce51b3e31625e6c43f1799179666e8c650b12358c13f821f05f609421d3c0ff0106330c1d385e5005600cc018802f039a074407b827f19ba31648c6847908592fc607b827f1d5917960e681d10bca2fc408980f097e32fc49f78d6697e317940938bf10dc2023c02f8cb297e3049c66184fb039a13c427484f703a2410407b826704fe1dbc9f791b68bcb330c2ee85e50096003413380e917e241043b78ca297e32fc43b1917319652fc60e8805f00ba01646828c39054604422f2c04b009201340e680f502261794370808f0126017c02d819721e6323a2f2ccc320820f04632943119ba188c2b782070c0a0b8c2c28d5a878340841e043a781fe0e9c08981cd0bca017c2cb8bf1217603d4015804b04ce33c43b7907507a12fc62cb81cd0c5a2fc485d80f500560134025826719ba15bc9f44bf18b2e017c36691668bcb07346bb90bb19d203d4015804b1a86099c6709167208a1dba1d3c0ff074e07e45f893ef1aee16543168c9b1986073c0e88d43076201340148c0900ae1792607c26701ed2fc60fc8cc3039e07340e8802b000600cc0188bf10c5a30248a18bcd00ee00a41d887e92861302627d81cd09e213a427b81d10fd246da5f8c1cd03a21fa46784bcd839a074461587e984fe03da1d3c3a7198e166402e82950c5a45c21d3c0ff198607340e88d051a3218b49488cd504fe012c07b40ff801203fc5e68077074e313c3f48bf91a0a34649388d088fd300245e68077074e03fc62787e917e246f4016802f180a305c5f592990ad611fc60d4bf18012015c2e8808f0dbe3f4c8d382950b3217448468d768fd3002402b85d1181e34446db802d284d0e9e0048bcd00ee03fc2e88c69074e35bc6078d11005a448a1d3c0ff179a31cc63487e919861774004801b003a17441a584e917e2165c84691bd005a161c60f85a919260e9c3004bf181fe2f346398c690fd2330c6bf85a91926360a3f4c00900ea01dc02b828d020e1fa46b78d0517e2469a3f4c00900ae17441d587e9181e3444016859f24d51fa600480570ba2020c0e68c0917e2469c5fc8c89256a18dc0168cd512f61fa44a989ab011e094421686df0dc650843978c5d058a04dca154bf18012015c2e887230dca2fc40474c099812342401693f5234d31a66348d8b07f6359a639cc7317e300b45f84c738ba2002407f8bcd00ee330c31d8d83192e31cc8918d10992f165c1fd85d12119324e2ee863b0c41313e62783fb18e70fd46c54c4f9ade10346b34c43985644bc6784bcda3ee03fe2e880090106330c1ae835300fe01e415280ff214e093c0968bc912da2f344b582b312f52fa66888d1922ce340207fc083001201fc6f2825100f201f402b85d117d203fc621840d187503fe0418c4f081a2eac2078c93181234246c3802d018a0a4c23c80ff18d61b7c5ea4c4f981e325c6888bd11b1600b4062840b01fe368c36f942117aa31ca5f4c07900fa01fc02b8be9181e325c6218d1117a2349a5f4c05700fe01f403c8c4f09f613c45f48448989f30ec6498c091a12405401680c5052634925f4c01b198617742c4801d0b56159403c807f00ae18dc80d8c2f17d21664016808f0dca1e3c2de8c4f0ad61934626501b80fe405436f8fd322d2329a80ad17717e13cf680d869a9bcb002403c807f0ba2020c6f28bd11e7a01e41ed812d12e53cf62068f1f9a120a4c61d4de586a6002403c835d00fe0a942e88083284936ee1f390429b63198c32b4d638096358a4edc57d13b5367e23f867b19e9363e0d480b69ac7162413f821a9aa704a40044d4f801a01040044d3f80da47da696c75922dd1c562bc82e30e29349e0169177018a349607f86de99fb09149324ce9809a42ea66cc35d069607340e880f101ea) (q (ReplayFast.packedGroup 6 0x321c0148449196e32bc1a9835d054a0ffc1fe8da3187e343431c82931182113c46246d7995e32ec1f58cb2896b0b1c6a7818109f6073c27881d1096a1b5c5d38c2706a607e49ea88b90526329a36bcd4f09f6073c27881d101662e9c1a981f927aa21ec6538293184d12d61ae84f106a613dc039809b00e201bc04c8097054a129456b91d3100d0b1e6a782c7082f42ec00442c7858e353c0c084f109ee01cc03880a1013e01b403784a5082e0d4c1ae82a512da24bc4ab897702fa201a163c1810dae00242e8835300e20d7403682a5096a0b1c03984f109ee01bc2528bd10efe201c4b9809d134d201e644829318491dfe78f83f3081235aa25ac07309e213dc03784a5131a25b44c8895b013a12d449942c78dae0024661898900e60b1a36bcd4f217517962bd86d683031dfc2f28d4f00e6002485d85e50efe01cc20c83b31a9e321c0e881cf005206040048cc3231a44cc1f2849d100e13ec27881290892262465f48078012353c2db87e9025232bc65b8883015e0ffc42e8807118705ec641488386a60d74152888310f60ffc78f47e9817202ec0dc824c8eff03fc5d88d4f1a7e1dfc00484fb09e2111408590ba8eff13ec27881d1088a354c08846eb80d62f3236bc03f2445179607f8bb0875300fc2bd9070858f13ec278806d089903fe66180ff058e0f9c4c483a926e1105e85d85d0875303fc66184fb09e20ea4004807917d211221d4c2c707ce330c8c680ff075201e42f286ea87530b1c1f38cc301fe16942be940717910b1e163877f19650b1e1d482c701fe330c1d98c8722621fa420b88c30226302465783b3190e07440e7802903ee1b5c019808f0dbe3f4c883843f17891b5e4ac8d00882f0ecc1638c87082e017402c8c2e882f0d4c1d982c7190e0d7415286d703a2073c3f4802903ee43641d480ff198644c420b8639118e30d4680829311720f5c8c28d5e918f0b1c07f8cc303ee16942be81cd03a203dc13385cd118e0f5c33a8cf892b307340e8895919a91fa61d480ff198644c41d982c7190e07340e8805700f22fa43f4841697d316942be863907b6173220bc6d7178a105c6a38bf500664fd25e2c1cd03a233c46ab8959981e231a20bc1cd03a218bc607893119aa231c68043a9998603fc27d84f10012105c03c83a9214e2f1220bc77f0012174402b8cc301fe3014016808f0dbe3f4c8fb80771a0a441c20b8d7687530b1c00485d100ae007466180ff0afa020c1ae8353190e01f403c925d054a04b48de808f0dc22fa41d48bf917de0c3c5fe43a992b234046448c2f075203143ef92ab12c525664ac830f190230925f4ccc3048a47a45e44959990230c23bfc0ff17d21dfc016802f17d646f423c8c0d12b249ec5fe847f0cfe306a5f4c77f0062328c66182c7039a07443f446d7824e1b5a3bfc2c70efe42ec02f8113011e1b848208cc3211a150c64a826704fe41c46514bab803a42ba3bfc3cb198603fc004877f082f177431c85a1082d1dfe02f85d1011e1b7c8398fd3198603fc2be877f1756169c84685430b36305c95e8c430476173c31f8dd297570f2c9018c49257d1dfe02f85d1011e1b7c7e9800900ee331c8838ca6882f13ec2788621021e11121acc77f034243fc38b42c7858e4dc407f83590b4e0b1c66184fb09e2105c151844486b30d64163800d0012012c0268cc301fe0d740e683531a023354682805f07de4dc42d084171a120a940858127118e099c07a435980ba0b1c66180ff06b24dc42d08417051a2eac6bf8bcd8b3e43c25d5ccc3058e03fc1ac93710b42004c2be80150bba15940068009009a00ac3268bab024e32da5d5c05d011e448c3708d4327e235ea1acc00d001201341ac83ef0802359a1accd4307ea351a163c00d001203fc16383590bcb4134666435980ba16940258049009a00ac009800d002a330c2be86eb06b2179462c8c6b024e023c46386df04ce3f4c883914f18f1179602686eb00ba012c0158cc30bca1b8436f90211fa6441c5d58127179a4a846728da9118e099c8a74bcd8096330c2a1857b044a33c41468416975749cc75645e5811e45bc0938d86882f177431c862086b301746618c6519ba351c2f2812722be4a946ab8d5b0bba15943268d5e858f330c07f800d0012034c024804b058e2eac1ac8416935315ec961477f8af6494220bc4f709d20034004804d0092120a1acc5a5001a15f427d834b09e20d64826841728121dfc224830301f6409c08589a9024e366a4d4c1cd129a25844cb851f06e207ac38386fd03b20754281814b1352134449c4bab858e03fc006800900960124026802b1a02317466a857b1a12049c931942c858f03fc0068009009a0b1c20086eb209a366a3bfc23f24c917960d185e51a950b1e0068009009a03fc375904d1abd03fe0418cc301fe0b1c1f3918d175632fa2f2c1970332322a1d3c1f7009600a2163ccbf01fe330c0e681d1058e0e9c015803117e10e9e16383a701fe17943bf8c3907662f323bfc0ff074e0b1c2f283b30efe2f36643804d1a8d1dfe1d382c70bca1dfc0e781d1179a411c7568d931a1215bc6004bcd9a022f3402e8c350236023c6248be88eff015c03f877e8bcb0b1c1d385e5183e015c3bfc0790efe342260fc5e5058e0e9c60f8c399a12017421f877f9876046c9fa877e983f17942b683b9058e0e9c5e68c49183e) (ReplayFast.packedGroup 6 0x4e1c03d917c9b3f46442524cf9986a2e848da825b070603541b690af19f20a0c1058d9f235e4a4a67cc36d0bd2372c34d87bd0ea633e2857c36d04b60e0c4dc89c90a0a082c7f5828301a617a485751b5856a2d2a8d9c51f20b945760a3915ca35f0c7c4e451ad859e04ec18151a786da1a625d8c67719a503565d88165272a03528d0c4dd0d612fd6542909516192ec65fa8bb106622bea5d8c2c117622e7a8bfcc0115792ec606a811317622bea8b8c321072d45b628686aaa2bb034c0ea515b8d8e3b7a14dc29b0d5d45461a78c04a29f0aec59a40d581aa453c1988b04a29f1b0c1908ede99cb0e0c6728302a29b082c14251438d564f1c1318db6a267366c252513187ae109a896c6a11fce4f1a88bc6c701f1441610883089a9f14341c38d4e97630e1c10585fd21862ec4853c1690605353e33486aa81ab2fac06a831706da0e5c3a783311a9e367e1b68d9f214e285a6a7c3311a9d43fe56d80fd14ed43c603680750379439e68887c882ab0f5c223414f83120f74254400582aa00140a750db9f9207a206ac0d517e9349e60086fa97eb0aec59545db83fa36a206ac36d17ea03540b282c11a42176c80a8abc81ab2fd406a825b06da349a5fac0d521b6059412d838306da2bec1058feb0bb64e94141830301da1ecc2c285f503fa0d3c5fa8c0110d940ee9bf903b18dd436e12d838306da436c1058feb0506034c2f48dcb0d361ecc3dd86db134e300450450db86da285c85387c321b34cdc53b4d27858234846938a651fd617a428280d3215f1a6c855d001134d429e3da86fd0a0a269c34d80d30bd249227f1c34f0605196e3da86fd0706141460489a70d360d5c32d40d59fc603546c3509ba66e2a1284ac51f1abd405660087b281ab40c431182b501a9176e1c1820b0bb51e6680a8b528cb7034c2f4828681ab28d4282836d06420e5c3a780d5212917c65868cf11469176e1818309176219642f486968a7b082c1264341898e117429e42598a0a1a6a06ac74f0f6a1bf41c18267146a46744d383410cb603542ed82590f3217c21a0c74f0e9a072460482cb0e810a6e1a0829b062542563da869aa11f043c8b6508b828e0594525907d8a0a0de468081d6a0eb13340e15069895e070a826c21302d20c22680d001233913b62768d00a08b084c85e503f8cb21a62118c07b046140f61958be117d140e61848c31090d406e0b68308a02f1774141501581fa2af27f1c2b505822d4a6c9c35706920d746c949f393e606144df4f1f86ae0d241824de585a2195a6e9c305060e013c10d4921863e274248fc91f124215926e7c5eb1655372e2828a589b6f10cc2f34da9859e00a26d1c70714961bf46784d9f85762b326cdc4f30885365e1538d7f055535ee7dd8d7b2181364e7f991fd06c5362e4dc905d1411361e15a82bb1619360e03b90389aff01dc8954d7b809203ca6bbd0c11f7601248624d6fa0c243447f54d6b85a20d8a6b3c3b1076610926afc0fd03d507960c281e49ab715342a486749aaf1e543894d5386c63fcc12f856497730ed45dc4d3f870634fa6a7c2b515b5352e32885649a8f096c1c180ff1fc60a026a1c45f091134fe1418d3585da0d8a693c383056a0b046908b530416326a692c17103c534861608b02981b143c6064d1986563b7a688c753072d34360a38659090d3426269939a9a0b082c5d883029a03097c2f34cf986560e5a61ac385186933d60c2851d03d133c628293b099d3096c7e14ce586ae0a22670c6130c2e159266ec3851f7533561058252998714942244ca78706085464dc25b0505185630a86190ac9325e5fc9342992b00ec9524791881a1e424adc3ed12b52f6608f8bd898c316646304c9386da4f5a647c05d2821322e1fc9412991300fc9154c8787e645fa641c59724b131e611d925e98e70ffc8d94c6b87fe4782103c579040d31a615a903e83db00c40f64c6588ba4eda62ec10727552f560178bd498b30dc49784c5387064c5a627c03b254d312601b927293d712e44f54c4380c6445a12cc1f304b1269e1bc89a6987f16a46494c3b80d64afa61cc38925a130d628792e288fb127c23e498980fa4a22308c6290b360a5c2ec861092b316244c442f585ea2562618c053243930be1c09374984f14449d44c25848e4b2260fc42123711f0603f87c09837014c8734c17a08646341404c0fa1824f440794c0d9f764304063902c82df05bc0f14c0986f2141437e87b503ae4de48ce4c05870e05b433483069803147c9794bfd8a2e14b25fcc0eb26f52fd60b2833106120c0c32782cf0aca18645d34bf18f0214b224ac49503d12fbe1a8834505052fae1c281de91fb031401a88fc97d314740be81e897a3146429791810f0218347e590cd179b03ec0f54bc98d72405a5e2d0550d612ec61ab834704160a0a5d3c2a70556031c97f4b9787064ba418249a78a0a07624c8c0770469263636e81ea9313012c13f821e92ef1614a0c495b806615b49338597006615b425b91c3077d256609e929e918f01748d34883883646e2403c06f25951dfe25f84bd096e2e5a1d3c1cf03a20e9a29dc49b0ce513ee02680f6840f0b8c10344b5807e46b20c0d095044903fe07f818117610b1e199824a83030b1c0c0806d1aa506066618181096a13ec03991f689f70f9c6a784fb039e13c427481d10012463429d86d70766))))) (q (q (q (ReplayFast.packedGroup 6 0x504e38187bd201549969328feea823160c142540d8a4a440a9f9d3f31fdd3f8637e87b51fc20b848ce540b8b4e35fa7ffc3790a0a1bf43da8ffea80f0b343e187c50e6a066e39e86d905d20c540cd86869fff269c7ff869aa807095414353ff8a0a4bbe9779336a7fb1bf40eb522180a64882996c1850a3a0c5499681e8a7f7004416a53f58afe19b29f9c7bb0db63162938c50506f249c44d353ef850e0a0c925c04b24954f86010801301e14f7e1db83b1090147b602580490605179e7808df3023a397206ac0d50bce47b29ead1b313ed2486551817b13c917c6600874c8bcf24842f885e705fe4fbc196931685ff0e3c5e440d585fe4f5406a8aa3130203ec82f53d5a6ee17c217fc921272e0bfa9b8c017001a03ca853c211214d453e28f81e8a0df16fc1ec8428924324848378b8b0bce453a942d375008a0c0a837c921157e4fbc1978bad13f1248661a892120de47b62f3937127aa0aec5d68aa2a0df179c9ef4921a50a24826d1c32123d93466879906e92434f849f78921154634644df4921a7c24fbc2f38c3512424f5415d8da323652486590892113a20db47e6c3971f9a46ca9f8c6c31dbd4fbe2f893ed86f642d29f0d3e101aa2df29f5c6071e514f869f08385216a17c29f0c5e727be3f142f885e7071e4f7e06a8b211546292c6938cf0a7bb35ac2b248fd86f23f8447e89a6a7af0f5c6cfc5251b3d4f564f282bb13a14eee0bf817b156d4ede11093a98c1a03ec1545383a7060aa239fc73f0f59439e87386b2a74b09849be53a183f607e4153539b9f921ac29bcc433219d0c469968310a6eb0c0c968821aa6e327445d68a84a2371a4488d461d8c3a187c2b24d6b8d1e35aa9a1c04900960c2298bcacd057e2c0a936d26d05550bfe2f3931684cb0bfc61340cd819a099298bc11301e94c362e58648a5ff11742448485098a4632490c92116414bd6224844708664c32483c907121600a2954d2d125520c0a978ca8b2366275a968c3030b1a0c1a6c3cd8725a117c661a85f09ba70c142c48dd2a59b09341298071206d2c3693f89be8be317c458685e7056a4b32586c5f10bce361c5a045f18bce17c495a85e70be22d4c15f8b0ca5d31f1c3858be88be3223c2f8510582d244125fac075031517c65fa85f085371efc39c829b0e814b8e0b08306a5a32d04966c2b1164117c62f38b550be21bec3df933715154b2e868800d21c534663618d18a59316bc33852c387be110a95fc6db0f8d4ad615c82b1166534066808cf097eb179c1588bf50e161f1c84d52718e0649c2475c4f509ce120a17fc2ff2729179e2f388eb256a17f488b4fed9fda0e5a24ac51d09294af6868800d217934866908aeca56b23ac1c1866922d949fe07e8980a4eb01b403882a4a4db187c89582a485e70d5c17982828bcf0e0c47585e7065a0e741968383069e0d4498c80c0a38f4b941cf45e7a4da179a845c68d070634fc14184e905fa1aaa2f3cff70bcd35be1c1821323d533e62d686208ccf0e0c33385ff0d49179e2f38a76911f1ae407c45e791d6044c56d90950a3e1c2c3e391fd111e22441c186b90bfa0e7c9ab86a527160d44330866709c2139414182870d6a084c30690bd0c86179c9d0856491d733e44758d6f071e2a8c845927f2569422e4758d6f071e33e4551834f238e0e0c95a820b18a60c0c32c908b24e94ad667c88eb1ade0e3c57652b181ca03426b7c8eb1ade0e42955c3791fc135be9428d6ea1ff2a2c5d689d69adf4a9447592ab204e0d441c1811321fe082c14180c10c7e18ec1298d6f088d4aae475835107064a9487f820b0506093431f80c0a54f4d446db85649adf01b46b752a58d7e0302944c0fb130123ae4758cf916f9436e28f90db26fd23ae4759285865a49b6197926ca4e70fb470a48eb9fee23aa735ce6b023638a2936ca77175a2722475c8eb19f249b4551927324ff0cc493acbad13c949ce67c926d15d949c63de869ca4db23ac19690fea4cf03c414052658f66497e3df934c8e0b010405b46958e0a1a5292ec06f0315496e2e08564a4b341848688286a1ff43fc4c08a76a4a30f5c8dec525088545ee1ab828091d733e44754ebb8d863c62475d251041623ac1c1839d16823aec12985a7206e01dc55180fd229b37740938e5a9d7723ac03891bd24a20e0c1ce8b4102262a8c6b780fd1cc923ae1c1839d16824944105824d0496044c47589e506463aec15c8293052a2e2472b8ed90c72172c036914d1ca7010405c48eb87060e745a092510416093412588eb022602a404e8aa31ade03f472a8e5705720a541878b891cc2394c31c91ad22f549461c1839d15d944ce2929132a47310fc77f522b80da489e90e80b6a44b168c338522380da02ec90ec00f022148160b69203898e06fa900c51d269a061486d51fd95b62c0c8db8a76a3ef1ce437d465b86f2196a8f6c32313c9471e67c8b8b238e0cb458251eb80820a022e8c0ff0ba233662f48cd8a3cf096c152900501f618348d7d1af18dd2e5e10a8b96a3130aac8c482a4a3a701c489551c7957e33e45c591d3238d47867e4933ea3a71afc4c080fb01fa2d541c7861b2055471e67c80c11715470e129824d237b01c411a51b980e248028dbc60f236b42548d7cfc926fd33e61c98cf8994f17ec653517d82f60c528bdd0b9050534962878d24a15f45ec9949027045a) (ReplayFast.packedGroup 6 0x348456693ff0e922c1412b838125ba2b6a6c5c29b16052d3e3e1933e8e4f143436886a684b30de437e87b5134e0964069872685eb249c166917d0e750a6e060833305360bd24dcc7490f8a1cf497e429b81820c5c19993bb256a0a6c0e6837f07464b741a88355137214446139357261e16147018605169e063c4f985dd0c1e3a424dcd46521fe03ac307828705023cb42ee820f0c010a6e1998d211b160a6c7ff90ff071e349c84089b89fff147c1668333062e349c4dc837126ca1d244c087c505321cf4189429b87020b346908333062e28244df8371276e3f2c3df829b0e824bc43578255071e4d8a6c5d3d5266e147c3e187c70f6a1c2c8d98fff1b154f5650489bf27e62afa9ddc19b133624fc6938964a18f431c49353b78df61ccc1b8814b18b20ba427f86590d4d45fe166917c969f2ce4545917f169d40262be9008a6cf16343364c658a1e31921acc03306b14c5e048871120e146d6a1a91b50ac94876036921d01714b862c4821ea5ab00645fa49f3a77627ca966cae706322bb294fc50f090547f6076816303b502de02280b68033007c00c81109a973f9c6a584fca36b2eac0118110a343093412580b50b9905060a0865305a945fe166932ca137043c1544d218392072c5044cf18a1a12020b7c50f071203b40b7419b99e2066c6904cf199e2066c98a91fca1030dc49984e6b80f640d2701c58528d933c60cd931684333ae496a82190d4921b62f58e6a8337066c06a82c116da0d9ca11917f0e99098e1b382e88337098c0cd8b7c8e531efc8d0909a8c9f118c27e464d8a1e433a30ad3711ca509e62d79080833703545b28cf106fe066c61393570b0a17a42fe89d70c9a0e8418b868d039a0e3c7f985f30cb2144443681cb059a349c40c89d106de380c39487350daa0ba412a814706c6078c32785650c2a170411482789c07147c3e187070e761ad463793b70625349e38491b2961b0aa411f864890db4d5c436868d039a3fcc2f98c270da2186c2e086488c9b03543268b3905622c5a326cb0d059a349c32649d786664d72326c1cb0c9a275c4e8917d0e0d349e0cb87090c992c3654582b11509066e678837f25ba03540608317066643fc5868b411a4e17a4701819aa2fb095c1b786d483372afc1b9865d059a4d9c39b819a9a4f0354060833321fe2c345a0831722fa172c11f82491a4e380e84a87098e121cf44934d279a4e2aa404482951c0545f606a8b410c8618348da8d269cd7197434b4d27957e0dcc32e94070d5d2d065d68a96924f0b3418d917c8d3b0dcc34e47998a921624966464da12a4bc2131ccf101aa519c613865904c62d6c5c48aa30a3e46dc5a0879928ae0b349708981266e516407d87c516ea1cf405a83131cd608843268ffd05511e6606a8b5b285a50c2131ccf126ae309c1c6868d0d26035413185f70f3216140e6838f04b63fcc49383630c9e1594114861d2009098e6139357071a1444693838f04c50bd654b8bad13bd098e06a81130b0a073430285dd04c6446c15582f5253e078c00890c4a65f0dbc99852b596da2af44fb93d5059a05ec9974d27984e19646938333256a51a418e8ede9a4f4ad4a3490ff063a46dc54289bf06de349aa36d0cf08661812974d2e9269951ae18d82e8a8d3035415c8b38a8cf2df4a3293150f331e640608333057243fa3ccc79913022af2a32c6071e52518e5d08dcf9b9e2e7aa26c4d30a65249e493944d28c30e2c1b1542586e25092a01c0d32805517e107824ca8bb171c92d545b8b121802a2cc5bb171150d6010801b0221503618d83148e4f17a414242e582960dc40e4872705c943ae327866c9fff3fbc4fc4e8d9ffe1d3a32ac65508ca0b52738c177281933c606a8cf128ae2df47388a3f152e0daca1a4e7186ce0e5c3a687bf266e2ac2490ca4b13ca24840a58e8d21d639c2a2bc31d06422d6a875d0f321d5465e27091968ca319cc32884a48caf119c32b54559c6a049476854539a221acaa28ce67023e3c32a27c68f05a60d8aa26c561004e0b52a21c01f002203c2678d44319e203541c7944d147e28248f38221059a0c749889336a89b0e3c06a8b6506e24cc4558503b9f961efc81d544b88be1212a24c6bf2629511e18d82e4a88b0d9ca115443969649fc55854418bfa1ae47fc543f87ae10b2a1ec68d0a1a1174263843d094934461bc8d10a8770c947f68c589fc3083405482529a231f0c3e48fe11a2150e60fb81f9049950de02080f0a8571524310542186fa0e8a9f9c50527e533c66788a2928562a1459080d5162e0dc4a1094358be20e5aa19d25f0e9950ae67880d5162e28a41b8942b071e4cc45424cf199e20aec5be5431866e456aa16c32706522792998c31d059a072c28f933713021d243e280fb04aa1cf499882a499e333c4a1686b9057e2e7aa17c64d0ce150b6a1592f919e11bfe37f81d4a8572cac1588b4aa56b4ad45a95429891e07a2a13c7c3266d50662d28564a82b1964a0a509b859a0a6a7fcc50d2715349ea0393648e4f1cdc3934cf19742296467880d5162e3fe43e1909a99e333c438187bd01aa349ca0c53fb8ca64feaa12cff90e9e508e1938396a8430c645904fe186f23f8214fc46108be0b52066c29f01991c0638081d4a83f1834356434384d20d0a3b3c60d0ecd50762c1821ca8373f2c63754199fde2a5aa0ac1ff05cd)) (q (ReplayFast.packedGroup 6 0x13cc2728484978b0e1c355466b978a14ba328c34f068a0c1222fc387225a1aaa066c45f0c3610fc30b86130882033431d8c351a9e0e0c92c80750cd6003c822948521860d5c10a91b521622ec43284a7183ee29c2822c3830506411414352cb8a221aaa066c45f0882184c30b843b0c3618f431d80cd1a9e003c3358ced06f60e7495b834f06a60d54128937508da175a676c5270d8519ae335866323692eae269842c819b117c066843f0c3618f431d8d4f186a03d4a3292cb06f60cbc1cc832d001e2eac2a68d6b043633b44b552cb88be18ec293940e975703d4a329485299610a41d883c50fc2338222fcbab0a4e117ca5f86c31fee117c5d580fb259618fc66a8c35257a51944c08956a597117c5d592caa7ab50c49e252cb8a4e52fc3618c35257a487a8edc4ef09f2110a6e9c50115fd117e61a80f51ba6043c5d580fb0a4e519400494c527da1b0c33b94a91a9e12bc31f845e9ba730d4a2591db001e2eac31192cb07260dec35c839d069e52249ba8dd302da11ec9ea548984a201dca5852cb986a4b2ca259465298a17a407f91db175603ec29386c30cee52a4257845ea89719148edc63f1a9e30d49659465299a149c31f8d4f0d860e4c61a8bab1fae476c2e594c728fd50c6280850314a9505e2288a5082c30044167816126e9117e33494bf296651946a78c351fae117ca6494929a4b0e14692540f9a9e1b0a5d8c4af27892eae5d8839306f61ae41978399065a2eaca0784af2985503e32285e901fe503c2fa85fb282e51b4a5e5417885a505c03c83d920c235aca18540f8c8a30d431193d5a81e03d46bf94652126350e49e943f298d2eae5d8832d07320cbc35c837b0726149c61a863f299e4f54a5d800f257a4964861828700f2085417e82fb04be432c5d584d708ba52225d5c5bf083a350c5d553d5986a52ec00792bd24b2430c143801d00f24f5410a82ed05fa0bec1ae835f219616fca258d52a99f476ca66c4af28fd476ea4280f528ca476ca65d3c5298f12e4a6351db8c4616fc6bf9093127a149422e83d72626128c8658075206650bc24250f188c2476a5d8c527186a03ec5d886c31a9e19a428694bf0c7e03d4a3294c5295212bca64816d21e212140de845d08c20652a64c4af0bd203fc25c845f298f12f449c54c58a06253a22fd41708bd530e61a947fa90a4f12788c42f28fe0f1c34885e11b51117e286842d087a0f641eb845f279224f40fc8f10a9831b0ca5fc5fd1a9d52f6a378f00a9770e0c086825b24920a0c02580f0a09b0e0c109904d05e60c0aa5cc3b70ac2155c33884aca96f0dac0ec4a7183f60a0a535ca7114d6255aa5ac5890c113abe7808df31e1e103475754b3a6864312a58c2510c8a503c81b54af8bd203faa54c5170a5a1e047e594a8a95b12e459254ab89722942a54cc6f12c5366e6cd84aca94f09cc1388e4ca8df51bc57854a588a212f44f454a38afe160c182521b8ada4a62849cf011be63c4c761812700ba3c5614a859d21253c467808df31e263b0c78a8f0f00ba10342b587a49d5f3c3c6f98f111d863abc2b48c610062486aa50c38f204d0bce1c182f2a93f004c00a949d870e4f1c355488b9116480442651c1a25247040198ee4a383188c31f91291e223b942b991c0a93737741cb5499a62645d4251549782ee4ee2a44c2fb291151363ed832b0f95496e198816d28994416198947904224414129866b0cc6496a920c461248151e60fb9478a92b146436e81e6a92703d46f98f011e1e519420689a4a9230aec15a889aa3db47b407b5489a08652228edc2cf23b5523e2808503143552362a8855f0c114b1e2c492c6a4830b3c920540f8a92503aa40c5a52252174c2a8866b090e05cca40548b859e05840c78144a9130bf424453d585f64f52a43c11b023e37c2a42c5010a062972a41c501136552060b08028a8ff10bc1e28608a0db1604240400f801e0034088447388e641b2971c66325c5354e1c18d52a8fb07140e18159032951ee4f58f16a8f307e412552eb87064baaa3bc043061551d67898ec324123bd27ffc32114e138de6e18ffe9bbb0dac1b4836d1455376e6ee81191bb638da8fcc1b3035a47e26edc1151be1046608c811d1bb551ce0398045017540be81781e89bbb396c71581231bb94ee628c93b903d134d606c8a0685ef0bdc69a54718642270a05bcc31016e10baa37c45112e951b625e84b9138951a62ca85bca8cf3c0c768867d1e115196a328e37024237c2a32c125024e376aa2cc35706920c2aa18c565274246d2535c2bb14d550b68109120a80f140455a4ac38a02469a4b6c96d15854f5682182fd090d4eee2808b80a76f11445ca4da99fe636a41b1453d866214f287fc29705263b1a561cad521fe2b1a4b6cac312d9288e1058a22a6c7255c53882b514d93ffe7ff8a70931b14644c652f189722a7295ac451168943fe1588970a1b303ac0994fff9b8629b41578a6a9d231d2c298496d9d2225b2561c2bb056a2b0a748c2af12d5380e2b085570ce9362e22484fd08be18725a7c0af02610a6e14d8ae71c060dfc14d819b169e3a444bc4b4f9b16380c1bf829b25ba29dc5668adb0396147c166917d169d3a4607581db204a0d441408287009e4c6a701c29b15ce0a6c50b83711a420a6c53b851f059a380c0609315062e2b6c4dc90d89c070a6c53b851f06e2) (q (ReplayFast.packedGroup 6 0x177e9ec86010d22177a79ed11d03d13c4e19792a49d231d2c74847518ea20e5a748c4b90a611d4674887509e230d9c4a54ec38b82191272ec5310d52508a703c515096214b26e5c37103ad304e03b8c129b63450c2234d098a1e34224adc05f12b52f660328bd8991700c46454d678a02372a103c03b040d354e1b893d299db04349d2465785a6195a1a5c35d01fe17a41a58286974f00c475649eb8b3248b24dec03f250d222e9d08ba6910b0e0c98c476b87124c7a2e2c3e90ed5156e2808f3c816f30d405b41438a9e174a05bc14309da02da274c3c721e200a2176c36b0ab502de29381430d8602dc31f8d4e816f050c05b85270262042c1c886c3020a04cc17686450c2e184c8f884e901ed0bb60a18ced09f60cec05b85270262042c1c886c3070e19dc08281330bd217cc2fc91ef01fe03dc6b58ff305ee005402690f30aca093c83785b30b620bb4292911285db149c26b947a828733b405b837b065a0e640998131021226f46d88885095e33b427d80b70c7a18fc53881430b7e1714176828306ae0d741af9057095e4cf46a9846729160f5c87684eb285e40cc975414394e212bc0a189eb1ace15342a785490afe1494338933d25d6119495d4885895e02dc0988109026613eca368885085a50fc21f83d91116191499e827d26a236de0e7944e85db09ec1768db709de1a3c5dc85649acf160c17685d30b4a476a176c2ed04f60d8c2788bb9074d26f66d884af19da0cb405b81331ace18f40988105021203ec27d80f7002a01348798e07226226044de4e07895e27aca4091329b631ae4a3f4d6799da0cb405b8131020a04241cc86b906f613ec6b38645087e523c7034d678bd203fca4793c5095e51b44428f1099db02dc67690d919da52fc67680b71ace18f41c1863b14e2184c30b84fb026642cc07180e919aa0e0ca3f84af1cba51b4442933d0bb60f1497185649acf02dc67690d919da52fc29386c3016e33b46d8810b02123b0c6b385c1206e4ce26b3c0b719da0e0c761863f14e22e5c6d8810909f6359c1ce834f28fe12bc0a185bf1e26415e1d883b3084d3c4e1c1933d25c642c20a1c4af0ba627ac2ab85a50b461494899933d0286128a761cced070613ec3228cd5290a359c13f839d0ca20d3c181847f278a3976257842f28d92e5e2bf8b968f3712743cd4e07a78a12bc216946c99db02dc0998131020a33b461a8d4f0d3e4d0c07b4ced9c0e33b24dec4b1097a26f2703c0b71b6204141bd8d67073a0d3c7034e3786ee1a62425c5010a06212a703cc3523d937fe1ba81d89acf04cc05b48859ace12e444244e9870e0054009804d293e012c9e384e90b224f726d8c131016d366e00b800d01ed262e0fc91988ab73fb40ec44fb8a4e156c361898b016e04cc9cb8131018e05b433494bf09f6121a6a1c159248132ee9a387809783168c6cd498b816e04c408580fb0266031c293855b0d864e5c2578d4f297e17cc07b8015220a38dc2818a148ab70cbc7eb8c350d72533222fc51720ae14b2226c477060d03361688db0816f02dc25780cd12da30d4a6293c487b71494226422fa8f2174a05bc0cd016e117c2ad93ed07b618f430b8cd5045e25b45e08fd71a850f6e22f8fd708be02dc2ad83db19aa430a1edc0b70706117c2ad839d06a20d3c1c980cd0c4618fc49e94a30506169410585d307ae0f6ca3e8e0692c313bc27c844888bf0334311845f12c224f465d861b0ab60e4c196832f265225b4a63898a99770334223845f816e149c65d845f0c3603344b6855b065a37e46ff8bc19cba2f047614cbb865e53024c5cdf31cba3c3c761811b2451156e05b84ed8a4e530222fc45f016e033431185270c8a17f43618393065a262a22fc3b3019a149c31e863f0b4a465c2ad845f065e0cc436190f71789117e1d985a50ab602dc1c1863f14e218f406686230a4e25b4a638cbb197a117c3618393065a381a22fc63d232e169431f83b308be13b4a4e455b816e0e0c31f8a71019a18f48cb86230a4e17142e590b10ab65274361839313170cbc7034961885a24f631e844689d7149425240b789d63f5c05b479b80fa0f923c8d02f0a5d179e2d985648a8b146437d86fd1f961e0c0f5811f0a5d02de27580cd0c460b5c29385450c7618f46a786c306f630d41ce896d016e531c6f98f011e1e10349ea40b7885a528412880b68a8b03342758c350a8a179ca6380f51bb5179e06685e71be63b4c78087911e1e10344b08939033a43ba3c8c0cd088e188c31f85a513160e4c9f690272125151622383d70a8a25b449e454587ce188c2f38df31cba3c047898059229a3c3c2ca80f51c7245dc3c886df0a8a1e6c8fa514d87ce172c8e0514399860f92896c971065624ba4c5c4470766465c29386c3070e39744b68ed31e260a5ca26914312660cac4c54eaf886a330a275c0cd0c460b5c275832f065a44b431d863d0c364ca44b680b7298e52f205bc42d07ae0f6c05b893d1d5d44b6275832f065a430e1c980cd0c46381e2238df9212625b46ffd4c707ae24f24b6d487229913ae06685270d86353c334850d0c7e18ec61a896d1bfe524c2758525266a27aa4b6cc3501ea376ca62844707ae25b4198893d278925b69c1896c9c0b38141f68e06a163159412f92a688bf17f41c185a5089229c4272843308bd37fe6a786690a1a18ec22484f31bfe) (ReplayFast.packedGroup 6 0x1a4427c836109de139c6b4911984f23672823d047081a101c6a450478b3216f488c86371a913736203912085f7017495382fb081a0fec650d169220e31ee6ca8d69087e30f217dc7ab0d1e1a3498f92a705f60174650878d20424904883912118f53286920805d220e16642de8c7b0066231c15c8c9da15250b43704c7b8d1e35847fe8d588efb1a3c346931e85f7017495385990f56441c6508d950c6e049c3be82fd05f6373463d856b005e312e2de916321511df602e910722d2312c2c783b10d2213e41b084ef09ce07dc6e882791af244d48b28093183225646e28c610f1641cc3be817f193a01d482351358dbe41cc89a877ca08f01744ac80c71b8a411c630813b0f1e31ec372802f011d32869539169263201743d585a9266a1d8402e916518a236746108637024e023c049802f032e31fc17d89591e4e31843c590730efa12340bf8ca100ea064299ad3190b5216ac6c0531f85fa4d9a98bc5ab1ae14b263148930a54f1eac1228cc0a51f48246dc4d3784ce4c6402e85ab1b7234dc608827f1b6a3634912c629024e24c269bd3190b5636e4133805d024224c43178d8c8f5734dc66087ab0b82168c2b88dd8a2d70c8418e8b568f5707dc2c18d65244a32b498c87ab22d5492e2008d68a2d71a3c3388d808f57492c01983ef22d6348c2cf87ab0b9632349048dd08f57173419187ab1bb20a5431e8dd0a4971a3c3388d60a44b34dc1e98bd3244a168c5f1522597c645ae34786709acb1a4434783b3283134de1e985b704a134c698c858f07621a4427c836109de139c0fb82790b5637443128f269a5715c46a04c91805a048c0474c8d8d22188414686ea98bf101c9474571869a0d54346839d0d811286347922487a71a3c11c824307a612842b88ccf2592317a403c8071a9a0ffc6c44c5f98be13bc27a84a50ce5317e87d8c8d08ee324462f8d2a992343ec646847707e634bc33e8d1f061e327a646cc9107da3234681830f1a5133fe23d8c66992334ac683830f1921326669e867d1ba9317e33e8d7c900f100c2048d488ae315c499483d307ce15c43c98daf0ae20f4c1f382430f264aec250457187a615c425046798cf20fcc1ff8d448cf335a41f68d488ae332d41f383ed208632c2250c24719810f4e12383d30ae235c425090fb1b7d15c61e98247263e08e48ee8d128943091c1e9924b07661a4427c836109de139c0fb8d6509ce13d495343d3a63e41cc7e98243047233fc3c6902107a612842cc9169100e15c4033830f220e30cc69b8d3122d610fc69545718d1e13bc27a8ca10ae23244252806b0cf2441c2d48c9c8ae31a4427c836109de139c0fb83b30b5e09e498c85890b1a323464c8571193d201e4038ca121f642b46484807861e34f487d90ad1a55128611c8ca887a708e41218cff0f1a40841e985930b32201c98b43d384864c7c7e9868f266a317c8b49375274241cc7e9910709421a3c1e986790b5242b46bc43d3891a127c1e986811ad912863478d370b5219e424684a107a634aa9bad31f1fa6441c8398c511ba210fc8568d8098bf4cd411c931f20e6317c1e88d0698bf08e41218cff0f1a40849ba8d22900f08e41d986910d1e139c27a81f726321594681858d1a3e473462f8807093a12029bac3b30d2213e41b084ef09ce07dc2d78279263216242c68d031a2e15c468f53358d1e4cd49ba93a18b5e128433c537584724dd299ac239266a348c0358d80a6eb32d40358ca8a687342c0358d68a66b090c69e93290d0236ba994c49d035e063a98fc78b048608e41238cff19814c66348868f03ee0ec42c785648ae315c41dd52a78b1a1202925c3b30d2213e41b084ef09ce07dc2c78d6584f236fa67fc69109f20d8427784e703ee35941d98cff0b1e09e49534cffa49633fc694859925c7469431b8d2ea4970ecc34884f90d1e0d8427784e703ee492c13c85650b5635848b38dd0a49716242c6924b0b3219f468f524b8f0e19f46e34d65a4964b8c98b8d65051a4c646838d030ada320c68553198dd635148d286371ad135966b293178b2e16646834d658d221e1c98b85a90c42188c8d28d55187e359298bcd611b0215b46418d9ca5c71a4434781f70762163c2b285a9254f4a9c95dc6811a794a9e69e867d250f36bc23b8dd4a497492c6958d7922ce19f43408d451afa11dc6b6524ba49634dc33e8dcd250e356423b86811b554a1e2b68c831b29492e2cb862d22ce16f42b5924b2412340a925d20919fe347c34084771a1d49062b6856b1ab93f562cf8c431faa0ea2837c38120dd112e038823d01750606035818085870ea422582c2a45b09cc838522980c60a4c0c049b1936217ac4d951f586fe076a0c0c599030147c628093c4a3df183c8c0455b86ee17ac2ad50798af641e28e0c273262d440617e924aa09700cc2cb910123493e46037804320953e0631789309ed73e047c78f6b07fa3e427cec06b052a441c38dc71b05853e068e08f8107d23e728e0c3cb07e247028f6c881063221fa8b2c02d22c9471e018808ea1530174047477d8b3e42a2102c039040a1df28e0cf7907d63e3a8ccc03f0411465e2838480a2ef14648a6c52f20ab415499b514386fe0782882c9b108a22e4a878c37b0ca20e7a335c5170cd541e683c83c2a1b3113c22a89a4a1870df48e3509382f64ee2837c6bb0d4d3f3e28384c31f9d)))) (q (q (ReplayFast.packedGroup 6 0x1b9c67f8bcb084647446ce4cff80be33fa62fc14718bd31de3c3814709ce13d4a008c769997419c8078cca98ef31b417d86910d1e07dc63b8d371b1a222457e85650c4e34e66dc85a91b7d34de2cb8c6d0f0e034431991b098ef1e1c06886231a6e188c63685730f0e00f41e580d105f61a3c0fb8af111120efc214875b008a1e5410d8267227233846dc4c6d8f0e0344348868d18da36442c486010c4631dc6c68d378b2e46c2636c787028e31b44754d1f85f61a44347868d03ee358c2c48c110aca16fc3004c6d8f0e051c06884e709ea12242c68c6d05f6034468f84c515e134ce85291da9a3f163406882fb0d221a346998d630c02182431182671a3e308409280069a3f1a3c8a38d1f0cde344c2d4928e9a6736d48a38f2698db1a4434685972362188c31586011b92371435f901f23ae3c9a3c3c0d105f6139c27a87872536120465c8c6d00722bc444483bd098a40843c68d371a8a34e46418d329a8b1a44347868d03ee160c2b285a30b7e18047934d3781a2332c69b8d338ce636fa636ccb905f61e1c94d84f509ce1204068868f0d1a34dc69c8c6d0bd22bc41dd84c5099e40843c68ccb1b8236fc35f91850c89332e2cb8631234931b617d929b1a6e34e40688c6d17ce16246da8ccb190531b617d929b1a8a34dc6998d6318da2ffa699cd330cfa36d26a2c2fb1b8e358c60e4d398ada15dc6de479780be00cc89081270f2d34de2c180d105f61a44347868d03ee2bc444484cf0aca168c2df86bf1bb1332e3c6878b204241cc6654c7f80720efa63bc63f1b4131d69048dc498db19f4608478798da034417d84e709ea1224475858d18ee1e1c63a4c7795e213148a38c7e8f0f1a4434685970f0e2fb463986230c62180463b47878ada034417d8d6318ee47543c34d2b80be00bc67fc1a10121332e1df800122e5327e34787b098bf139c27a848897cf013c93c43b985f64a6c47540d187ce034482183b9175f2ebc1fa83ef1a912ebe5e583e917850ee606883e720860ee45e3924b1a891c668438bcb07f635a2068c0d100da13bc1dc84f90889034602283b907ce0bec05e80d10762153c2ab821d07ce0d341ad8c9f0cf22ebc87b82179ae235441f48d8c81a30f9c17d8045017a0d341ad80d11996317c91040d185f60f9c02280bb0e32007c05e83b9069a0d6c0fb8c9f22b206e4068933d2552085a068c2fb008a0f9c05e83b909f20d7c05d8719193e06e48ac867902261a44347834d0d1a0d6c0fb80d102062f9c9c3928525a2099c14385650c02188c67f8cb107d232d267fcd8d1a164d0c2d089311b291c6617d804507ce0d6c27a81f700521c64665c3e70772410c64fcc9f199635b41f48d8899970ff41f58d68993f35146a483f11a992f9e17d835f069a085c10e8589050d1c6687e915902890ee61dc871917ce256c6dd880721f63582633c29515b9317e23b8bae8e330ee418087191aa230ce18081f70b1e0f4c68982fb1a6e30c238cc3b9081a103c38c84ef076607dc273869109f20d842c791188e331a3c6a687191ac12f9e0fb83b91786163c27783b309ce1a4427c836107c709e45f143b987661a4434781f7077215941f183b912b60ffc201840707ce2f2c0fb83b305f60d7c1ad84f5008a51cc10d8d8921fa45640a28029267a4cea5d7d15903720c1a1dcc95b07fe101c1dc83e705f616345e588071b32011403980bd037219f4697495b99820c060fb85831ac90bee18082fb046e08ec0fb83d30b1a3304665867d1959179e2d88d8086030c0465a447d8066419a1e9c6910d1e0ecc2f3430188fa0f4c6198bc312b60bec11d8bd30b2e08dc5df868f0d1a19f45ef8be726ce0c042b88baf0c4646c2619c2fb07961a4427c868f09de0ec42c790a50885256e17d823b07a611f45e983cb22c5113623c844c88fb11f417d823b19811b368a5809088fb0bec23e93190b621b3433e8681250d1b3617d847d263216c411b8d3c88fb0fec2cb805f05f608dc366847d1a5234e467f821104164b8c019878f0dca023c089812102362ffc8628c3288fb1b3417d823718ce256c23e8dad18be067464f8dd518e3127c68f4c5f87f6017c82586230ae2375a23ec05f05f633fc180847d18be1b8462ad0211b9911f64ad81a1033a31c462a847d18fd33fe347868d26cd319e3668d5d18ce06940d08cff1a99319e3668d5d07f6165c02f83d10ed21d1c373878f01224acc3c3802f18063554633830112b11b3617d82370d9a19f469446cd85f608dc1fd859700be1b346954d1f8d1e347a695c597234a19f43118d2a9a3f16c433744ab89561eae6878d230a771a3c38c44ab87661a4427c836109de139c0fb8d2304f2163433d8d1e85f732a4255878b1fa60f4c3d582fb254e1df45ef867b17c62f3c347853b1ffa2f1c9198bda89570f4c3d582fb254e166434884f906c213bc27381f709562f0c1d8858f1afa1df45ef856b0b7a2f8c13c9163a10e2f2a6bec6910d1a188c319860117ad12ae1e982fb254e12ac5ef867b179e1a3c5f18d7d07da2f1c38cc5af0e3135f634791671ffa2f6a255c77d0f550bee95382fb1afa0fec02e84aaa08f1d1c8b94d7d85f63f4c3c5871d20424a9c2cc87ab0d1e1a34823931f0b1e0ec434884f906c213bc27381f722c615ac6be82791ba9411e3be9241208d37362b68dcca2c7458c20692aea2c7) (ReplayFast.packedGroup 6 0x2cc63387e701aa19b40ba848698670ec428b8cff1865343605985ce986730cc282852d1a0712c44824c33876230cc3e183b5283e494267fc78318671bf43da8c3298ff40045f24c6787620edc2838c67090631d632c814720f9319e1d883b7232d31861d883b70dfa1ed4955919d028e19642444c5f81a630de8558be49867467468692aa98430ecc1d88c1988160fe47b04bfb8aea47025f3c07122ad256e08a808a8ec3016c3b0454780be00c42a3477d8ade16f23b0c031033a0242318c05d22ca1d641f145e786fe4b722d8c3770bd6140434d44ab86fe3032247c5850d3e4382226c645050a2c9a1f1c57318fd0efe1df8f0f1e020fcc77a43d99dfa123c74943bf877e3c0c1fb8ef2877f10241f88ef686c303041ce83810d7d0bee2b78c8284f31774a1586008323142483740d181a206446c483b926320bec91083611a5e0bf46cc867b04f10d8634082799b3a168c6c640d181a20bec1dc9221069a0d6c22640d183220ee498c80d10b623672068c0d103223672068c2fb0772488417e83b9263216a42d185af032203446b48d991a1636346ca856b253106461dc819104f2107c821427987724c6413c85af07b10c061bc8fdf17c909e613c8301257636ba180c1910772163c17d84e709ea0e94255427983220ee41df842112b635c498c858f07620344348868f04f234cc6894279a41234e20c8c3010772163c1d8869109f20d8427784e703ee06441f18bc683230c041dc9319032216cc2f34191824e0c0417d83b91862099c98c8191186635c468385a100ba3e046bc4191824e0c040c883b92632164c06882fb0c62358c13c8c071a0e00b46a682951b0216a46bc4279824e0ee498c82fb1862099c2c783b10d2213e41b084ef09ce07dc13c85ab0c6e348c02e89311ba118c617d83b91862099c98c8d751a2e16ac698805d12623712180c3cb0d220ee41d8868f0b1e34cc18045b58a4e1afa180c0d107724c6418085b5024e06442c982fb0ec216842d48db51ac618c484647618efa1d825f1c41d20851df61dc931901a248246dc85a31ba116d61e5877d17a50c0606883010b6a2eec9048bda8b6b16dc1e583b9263216d40c882fb01a2017c3b09135024e023c0168be31ac631d25f1d20918311d860c882fb1a2e346c6b1894917f50c061dc93190b520c0469183b9263216a40c88be300be0344093876121512f8e17d86311ac63c9a3b0c0d10ec118c60168c2086030ee498c85a917c506461dc93190b26163c06882fb09f213bc0fb85e903220c045f38bd30c6215a461b8bc7088616b49178bba986f0d7c1aa83d30b562eec3228bdb054e319a5f3c2fb077230c42f4835f069a0a1c61b8be707724c6427c84ef088a187c0368c578252434261bd1db17cf0ee44bdc41520850c061dc931906021df21ecc5a923b506460c8808307724c641ec8c330efa10b41df462780ba4892274c05d25910f661df85b70322020c1dc931907b210b2255cbe7090906460938c5f0c620ee498c859305f648841df841d186e16b406885690b7a1e3c3728c57186217a41af834d050e104447580c709560ec40fb897b012604240cb84e90322189a62fc3b9263230dc2d483bf083a36fa62bc3b9186e163c1d8868f03ee338261bc3b9077e10448ed4627998232a462b8569005e312a255c3b9098a410a1dccd7d07720bec6fc447d897a47c21dcc6271afa0c041dc8d3701a2317c318856908fa340c914805d186e1e9421f8d5888fb34dc31380d1077235f41808c5f0c6211f4810878d18c212aa62fcd511a2600cc2b981271939312e2cc81270c6e312a313cd7d05f60d7c1aa81f718be35546de85890c1a0f4c15386271a05317e1df8d7d06020ecc1dc80d10d1e07dc0198d451b6a162462f8cff26a2347c1e985930b56344c6dc82951a9935161dc8033010635f41808d37077e10bc068856d20ce40843c68d4518be370431194689a8b35146be43bf81a20bec57843b9877e07dc1dc8583060236848ed86910d1e16842b2890f0c7a36126d0c3bf07720c0469b86230c6a317c6ba43b9877e0ee465a458d89f213bc84143b99a6e0bec2c68da107722f5c5e18d6318be37045d486230b2a31ca6e0c3b31a6e0bec348868f03ee358c2c48c5f0aca188c2c985ab18e630626dec3b30d221a3c0fb8d551ab216242d58564877336f41d9868f03ee0ee46e0867b1b8e375462f8cff0b5e4d426e0c3b30d2213e41b084ef09ce07dc6d3858904f236ba6ded0fb199d36862c683b305f61a441af868f06aa07dc6da858907a6159468985ab1b720a9c313c29515b116363138dbd199207dc3478691076616ac2b2858d01a20bec27384f51b422bc26dec62707661a4434781f717a62f6c2d585650b1a36ee5ef8dad8cf62f8c29d8bce8c4f34dc313860d0bd20bec3228afc9b4310642404d8f80de363a6bec3bf196935b614a88c69a9b048402e926a9a8b14ec7934d37877e35a41808d8d18ee0efc6b483b30d2213e41b084ef09ce07dc2c6911899ff1a4434694b498ef3664636c67b1b3a14ec6c44c5f8d221a34a2d48eb89f243521dfc3bf19611e1e03291728efb16848ed475f8c7a476a1dfc0d105f61a4434781f718da31dc2c183bf15e222242b285a10b4616fc57e86271ba10efe63b858318da15cc3c3803d028e034417d8c5f11d60efc3be875f1a5e)) (q (ReplayFast.packedGroup 6 0x4ba48bc9171f4d24ae42387671255245e6108916997f309c3f3c47b272914fe07f8633197d110607d8c6e882f155c2ae86210a7e0ecc1da84411ec6148c22282a302163e1c20b84d509920ee443a891d25d2208220bc8f7121e1f8c20b801d002a34cc22987e901a21f9c6c24d339a66114c4874f878a9e155c26785cc9f0303441414f63888214fc257860d1ec53de605881309ec7242c454845e9b0b0ecc1d88f791f1e0fb47d044e1889e243a220c5571b0a14942b084410cde3cca220c55d0aae36142918f630c42110427081310d8e0fc48c58ff689c3361429f84e11ec63dec220801500463dfe07b812e9ef715742a7838d261e4e54302847b0d553d8e2ab855d0c4236142708523121613c434680270ac2008c67f8f63071a4e546bd825b1e1a1b1c1c78ff706c60be416a4d858d1a155c2ae862107660ed42228d0d0216105c7f385091ec6242a239c3b507620edc23684731b093dae35f92dc9c3f387c34688a89e970dd413a81d89deb03441af834d05051ab61d983b11de914fe306853f1e961ab43e3870b0a82242c28b83b307620edc43281e902ee13ac7b2c90517d2342440846ad8a82242c28b86ac8a7f15044858f4b0a7e3d8e67f860d1076460267fccff121d3d2e03588f69e87143c9ef4f0f86fe0e7277ac4271dd7155c2a783b30762109405a85ce9ab30ecc1d884289aaf355c1d983b11dc635647794ee590421d9c3f84e1f89fe20ec0e68fe6919b20b43b388cc9c2f43648824d3387660ec46998e1f07da0fec7064d3387660ec47b08d331f0d383e354839691af209443a8fef10b122ee97687829153140448b483b8a0620ea1cfcfe3073d204e25e84b11025099635c8c270cb24d5c2fe8511071a008c9ca85e7181e051c060831704ca11ec0358e0b115222ec46b885f06de095c16681cb2559382e6198cf1067138162a78561186a19b2701c2470ba51a961c585fd0d4937d62db868a9be705b46c44dd9864e0db46ebcfdf201537563de8dcd8ea645c26e4c6b91b8317f49c54dbf8bfa326a6dec3b1076e4a7a6d7c38d03c534960758d249b4338141fd84071e9536261d883b70cd2361628684889afb0fbc6fa4d7986ce50cca114d738d8e066a6a8c5bb1e41353619780c09a6f02c40e24d1b87620edc28684829a1b1a340e685111fcd33fe22a87e299e30ecc1d88d0c995f091c10e4417803a005420b48358a12142c47f87671069308648785eb1159206625c84bf10311e8e1be92e687e30e3c842406b8f4633c41f88caf00d63082678c3b1195e0ecc7704ccb8aea48b2610c3b3076230847b284091ec130861fb83f11edd1e8e3d183b3076233c467f8ccb048234dc7a18d1b1ed6188c665863d0c7e30848aa8f7c9a8b09c49384d3799fe0fa42ab85610ce23e6a68dcd1b1a8a3c3a68dccff07da0ec47724cff87663bd2678c3b31dea0f9c2ab854f0ba60ec4665cccb1eda0fb47ca4ccb87e60fa47bd41438aae050a610cf9907d23dfa3d1cc210f4532ce01f9078991b0ec41db8cf097733b9477a83ef1be51e8e1d983b10f46383c70b83e91c391e8e1d983b10f460fd42008f628f470ecc1d88f6d07de3e123c8c5190f211b5e1878edc8a7f153c2ab83b3076233fa1dcc7670772142c41d43b98ece14d436b83b90a7e1e8c26790648f4714d441a850b0f460ecc65a87e720c91e8e29a855d0aae0ecc1da83b70a4613f48ed84450c420a8c6468ca88a7f14d436b83b5076e334c29f84cf106a142c3d143b98a0e064c1dc87670a6a1b5c6658bb91965332e3b385350dae0ee43f383b30762109431e889099671f9c29a83b3076a0edc41a850b09fa217c289852126fe23e470187c70e163c5ca148efc97731834448c52317710ee629a83b3076a0ec427783b91962334c65a8ca51972110c01f863d0c7633046658cc48f47148c27e46d7839a20d4278860a8a6b0ecc1d887a3112214d436b8cb307d2346a448c3b3196a0fb41f4806b198114d644887a3076a0edc65785350a6e13f2657c3b31a6e01ac1df48918f460ecc77f8d4d07d6346c78c47a391220ecc1d88cb11de23b8465783f10fce3b923b3c3b10f463b8c3b387a300d635446acc3ed1e0535463d183b31de501ae1d98ef31e1a22441f783e70aae153c2e985cd239218fc7838df11e0a091c12085731d5a3b0401f806b1ae648b23d1c76707ce155c2a78d570f46174a69bc3fd07d23bd23d1c7671aae35341d983b11aa2188c31e863f0f4610041f48ef91bde3bec2b98247238a00fc1398d3724591e8e6ab83b307623b847758ee907ea166c2ec8ded04823af403582950f45355e1d983b11aae3b841f98ee69aaf0fa41ff8ef69aa335143b34d4d87660ec477883e91dfd35161f38d398aae153c2e64c2198420ecc1d88d309a6f355c89c4d33880e49ca698cd311c160fc47064d3187fa0fac70a4c21880a3082691c4af0a5931fe63f92aa9a3f07cc0fa86d49a3732dc65c87e71e193436058842699ff109c686842498c312f440e4c3387660ec49fb489187623b8a3b3c8f711221d9c48547e78a6e14d47f347678fce14143b3878318651d9e3f38505076630cc3c084c518c21efc48287672195319e1bd83a2986712bc5fe4891899e1f9e63383b1076610943f385cb186622423f3cc3307620ecc212842703a61a4c2ab854f004e00542b085cf016a) (q (ReplayFast.packedGroup 6 0x14d40a180f30046242c05b86c68287008c08983b307623b347678deb1dbe00cc02f86c70c46171476840f381e6008c195832911a103ce0118805064e200200ec023067600741f3811307720ecc1d88f2d1de23bfc0a18dfc803b415c6198023004e0074079818d09921b1a079c0f3047e3562079c3b31bc635641f3811307720ecc1d8824501e63af46f48ebf1d8e050e0198e4481e70ee41d980f3028637bc9048df682870ee41d98031238e1b7c7e99123220e3bea079c3b907663acc9048eaa804703cc0a180230a6a242c1dc83b3076a432c22184470a4a03ec61c866f10e2211c48d8c6f0a063f2c3c08e068cdf050c1d983b9088e042c07d83b50886144c43288bf0abb4784637414382861f8a220c7810a61050e0a1938908821574312c52510ca204497489048abb14d470f890a888314d4485855d0a2e18943c08fcb0882212c3fa46258a6a22444854441877203cc22090cc8abb0ee42ae85570a9e0ecc2b091b5088d050e31285351216050c3378819102612f440493b50fe919be29a93c51215138628b933e87b711548f7414387b603cc1be83b90aae050c2ab801d206d0f6e1dc80f30ff613842ab855d0ac2153c8da83b907660ed41ed866e8ff70e3c80244e1804614d448583b90aba155c2a785610ff60e3c8da84e11d923cac732829d023e45dc42a47fb804603cc1be83b9073a4014199887d057222520bccfb3052a3d22011c82d2712008c2ab855d107e15842a791b5003a40dc3fd80f30c46099c1c983b9076605e472c8e551f3a398241fc0f30772155c00e838f200a44ac079882d09f70df47fa4143871e096c7fa8d96804703cc1dc83b30046432c61c40238a6a242c28b83b3119a008c41293450f8e1c2c0f381e502ee20fc29294b8804723344c08535121620b43fd83b90a2e008c444887506f21ac43e187b511ae1a6c27d85e9015e02c40a18644919b03ec456c3b90766111a0bcc3b921fe2332011c82d00463534060817909a6382a011c82d01e60df42a78015004603041d192d9065e0d4410e8281271203c2454c0eb050122461dc83b50a5a14bc40992511f0d222629a88a9121520b629a87fb121620b445493c51c0a3612425c4bd278920b628b8ee5097a212c29687810a6a4d1c48547fba88203ca3cfc1471b111a86194868a8c4b14d441d890a8a57036472144e18a0653144168847236e2092239c6711e6509de08582a884cb0ecc1d885cb016a10a2102c4bd121505e61dc85570a9e192496c85d281e714d448580f302f2081447f83931f0e09942ab801d076a0ee46d880fb0766110c29280150046050c13b806b09ae4e8c212d38901ed09de42f88f90962370a102c4e111ed05e61028f050aba153c304860526ba14d42ae854f0c1205e407988f700d6081407f88910666135c292847282f303cc0a1855d0a9e05e447f860482f3081407983b907660ec47c48fa31ee23e7c1f688ff02f1081610280f31aae23da102c0f3040a17a41dc86470d7214d448588f700d612bc454821b8a2e32ec29542059a7203ce2ae854f076600541d8802307ce1e7c44486050ff610a413b8ead043608e405980f3084a1a843128f6f040a392a350c3b927ca393a312c625121d10961dc83b307623e247d18f711f3e486c7a342778aba153c44486050f3e245c13b93e7076215742a788890c0a1e7c7b8857b0ff63e7c1dc8fa307663e2421483e7115a3e9448b86a10ff615742a788890c0a1e7c7cf83b91f460e041d883b3084a0f9c00a802308f63eec07b928d1c9922b633e8f511e4e461c94c8f468ff722243cf85351216262c1d883b3084e3094756855d0a9e18141f383b90aae00540118eeb0b9e02cc07988ad18c21fec7df4277802a008c9ab8fa701ee09dc728498b9316108c67f4d038a2e4efa67fc015004603cca3287e2931722244c589170a223dea48bc889122e14d435f49178aba153c44486050f3e245c2ae854f0c0a3fe24c5c015004603dc4c548ad87720ec47b68f971f32081472447fb84e212f43fd488991fe172c44442058ae608123cfc86507660ee422390cb19fe1e7c07d88ad095e14d448583931a0609946e14d03895e14d44858f7b1152370a67fc3b30772111c07d88ad095e14d4485883b1b8621924c5c42302651e7e1d983b9088e03ec86588ad095e14d4485855d0aae153c2b08cff236a219400a802301e614d4485879f05fe52146e148ff877215742a786490c8a1ae430448ad91fe0ecc29a890b077215742ab854f0ac2111c4568cff05fe46d247fc3b30a6a242c1dc83b51152494422380fb10ca340c6e148ad87720ed41d9844724a20ec421383e70a6a242c013801d002a008c08580b3131633c4a3a489187720ecc8ed427784ee22b241ac0d104e63ab235bc35f1f0114d61dc8890882f06d47dd43b99eca242c1dc84170a6a20d40c944179eca478c48543b99eca242c2a084170d6e14d41dc84cf11fd0996454883b04ca23a27c7c5170c1a41627b2c60d1eca23dc432806b26fe12bc3e3845f0e16387c454883b0a4a0e344828be903be20427b2c8651f1e145c30683b3076a0ec41db937f0f8e1c2c0f580fb088a1494678845f1eca20ea678c4af19e2204a7c7c7e3082e186c45f860d0a2e1acc3e3870b212a21927c3c7e308a223da7b1d2e5284136162578f429a6709cc2f24c2181a6) (ReplayFast.packedGroup 6 0x2b2c455858b07a6093a226c637081a049c226468b8c6e18940688125089a10346dd462581a21a2c3128cee8d1709cc1388c14889b11348bc89828cdf0f2c0688ead1796302c94b86278e1e3f4c3b3805d194116e62c886910d1a161c304459181a20d7c1a68281231a1ada25ac5451982164466980d10cde3ab46a4857b0b72365425a85b91b2a189c33c86910d1a31b46cc85850c11189e31680d11d5a352401f835f069a099c140876f0e264104397878d22ce19e440384071796010403981b90c4e02e46858113052a0b122dccd490d1a18ec2dc8bcb0d16099c303468b8c760344756803f0d1a1dbc38782791fa60a3446387668b731a2c348868d0b721544300468b81a20d7c1a6868d139919be2c88cd301a20d7c1a6868d0c6e32c41ff866f0d1618ec47d89cd0b7316341af83550b721e7c47582a50b6608f4895479f802a01041ad84f50252031c8fc80b88b1b01cc2c6468b99922ef4386466f802a334c2a2859119620ffc34884f90d1e13bc337868b0f3e2f6c31d897719f22f7c1518dad08891e7e0688bb70ada12d2345c59119621a2c386c0d119491a2e0938cd30a8a19bc1ff86370d221a2c4d5870d19f20a8c098470d89f213bc22480fb13022aaa345c3ff0ada18ec66484b5896a459a337c0d1049e32a41ff856d0c6e03441af835515ea18ec1538ad7052a33cc5ed803f1895189e00a804106b613d40fc823d17ce01c4225923f028a4cf22dcc68d04f11646658854501a216e433785910d161c343cf8ead1b32189c63686788f3f0054386863301a21a4434783ff1726189c47a86450aca16a467d470d802a03441af834d05061a443478ceb1b1a09cc31a8b25165a22ac1f48645262e1592345c01501a20d7c1a682830d221a3c2c985650d1633ac13988aa8d171c3447a466f8a8a16e4068835f069a0a0c345866f0b321c34592827319f6327c66b47679b3a327c685470d87fe19e4403853b1b391a2e32c80d106be0d341418545062e33ac6c682730c6a2c9459683fd0c8a1a2c30687a70f7e4dfc540466f8ae603441af834d050618cc33783ed07fe101c7568835179600fc3b7870f0e263f4c3ca8835159644e411e8c7b1886342a337c6330ae647542de46278c6615cc01f827327d116e60688d9119de36d431b857b07fe16e42cc8f27193e345a2dcd1a5096b12d43c64545802a334c068869106be1a3c1a6854503f2169c11f85650baa276c87b8581050616e46098627198a034465282731591189e03b80d10cde337c6aa82730c4e352427c84ef1786049c9aa896a8cdf327c6ce840100ee2ecc313c4e709ea455c244462584ea2fda2dcccd30a8a08fc2ea863d12c11516669869106be0d5438685450b4a10fc31e85b88a8b169427384f50ece15143b380d10d220d7c1a683550d1a092431282a70506189c5ed8dab1b2a3714337840b0c6a229c3cf8b268c4f03443f187cd19ce343c5e786271b4d1f8e0688ead1a16364413982950c521f8a3e6c0d10c5e1f345dd8bb717ae0a5413987e3961e226c3cf47cd81a2102c09387cd1a2e33bc3eec2950b3a017493491c68f9b18bc3e68d650b8e2e4a3e6c0d1114e22e4139829519ad1e7e2e38d648ecf14ec667462784e6189a386ccd30d5a1d7c1248cb50d2213e42778443239216842c08621175e0a343758ca88d5b1d7c2ea466f81a233cc1398dc48c4b15f431f86008ac30a54587454f822e0ec22a2d12921ee120229ac04300de06a405c451386d6140c2a281d8877311742618480876f013499543b5802a0a1c14180c70e190ece1ab834906050ec61388b3a874f1a343604205802a039c8b040f381e6270c19389c081e70ca41958ae080d700541d3800880074514001908c80470cfc1cb4015840a008c079801510be131c035426586ce3972011c0f30a6a242c0118015040a217c43384b91af247c442c8df310e90816466898081e70ee41d9844701f626040798535121608140a1c4b1278903ce1dc80f3076a494400a8265111903ce0a180f2840b14d44858503002a0ec41db8d091049050e29a890b002a0ec41db8d09107503ce29a890b002a2ec4356402786d645c2011c02311d100560a18015004e03cc25e87f081e7009c2578f43004e12bc07981711b7903ce01385270a9e158433680f31a1a144c102862510020d9c1cb92f30e9918963e68027804e32ec41d8bfc804f47c4013882107720ecc1da84430a4a21d4974891c804f1894686401d866e3b4200ac503003a008c0e980150cde1e0c37e93b1004e1d9c40286a91f721e7c07947678a4e008c6a987e3114a234407c94bf0d8d009e0e98023002a1d9c77287e311e500562578015097a3b9200ac027002a346c646866902e91f3601184bd100919be28183b907660ed4337401d804600743ee87cd097a1f8e19586a98a062ff435490768cdf14b428984428b8b0d9c19283968aaf370c14b845e831b10041f48dee828714d4485401d803a23dc00e853500d6135c1dc83b3076a46f200ec535003a242c0a1818d107602cc1dc83b5115a03ec9288cf11b86213a0c6c0230d86403409488ac8287242c0a1801d07720ed49288cf10c92108c78c41438046007405983b90aae153c2e78f2d1e4618b440e88ef06563b7c19e8c3501f224aa00ec3b3076200747788eff1bfa00cc1dc8f2d07ce044c722401d803a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8608e908c838f011465741819a5a4a8204acd31080a3062034ccd3012a071c1708069030214ec1a684771b3a0ffc6b0434d830214ec64c4181869a16dc0c0847706aa0e7433b8c99203e19ca034c069038e16dc04a80d1049a025426842ab802a12aa034c3d309ce0f4c1ad8cd3012a071c17082ab0ac213bc0688cb5194a332465c8c850ade01a464344ef89de01c41ad8cd3012a071c17082ab09f2111462b80d106be0d34669869106b633e431d828307a616322b0c2ab01a21a441af84f9069a13bc2b08cf90c760a0c22285910b19158663882ab0ad215846e8862d0ae21e3438690410b224a345ff906317da48d423c8c028b23010492a45698ac2332431685710ad232d22b8c0d10efa33ea2b4c78b20e644bc61443d399a602540e383d305c10d6e6698095038e0b84155835b0e320d6c273c1c70b6e0254068825309a3334c170834d06aa0e7433b8ae909a227141958cac86b7334c04a82e1038e15c431182ab01a20d341aa835b00e20f4c1ce867709ce452418184d10d1e02fc114867122d634f2273c527051a03440898cb5194a32e41d88bd917e604a461443d3855632d41f98cb8855715a403f83551bf2409c2db85b903f20f4c2c8858701a20d7c27384f504a60aac0859149091116e60fc83d30b0a15a42c8c6450ae115a6813861b0ae115862ca8dd08a8b047c08042e1838e025417043a7a1be120a170ccbd0d0232b2117cb69162a17ac5b341c79982025466980d10d220d7c347834d0d1a0e9c2a293f5045e15c431f82830ac2071c2b482e108f216447568d2f05be36622c8c5910b72100469482df1ab916e63468af7159219741398dc68b23034466f840115e115a6068835f069a0a0c5718ac50c4e10041fa856904e6337c8948ce28ad335548948d748ac30054a3c945c838f03445df8bb70cde071c5ef422f99a6025427a868d0d1e15149fa84e720da005406886910d1e08ba2a2c01501a21a44347834d06b6528c117c22f1aca15942d38545049617522a2c5c10d5908be2ac822e874f33046698095074d12d618f8fcc874f0d541a6839d074e1a34361875f203e46ea170c0d1096a336c67b82e118b512d663e82df05c6318a221c57d088511362d3824123a5110e31f8602877f31243ac8c90842f01748e341818cf2085a04ac4b5089a011c8ca84b5089a011c2b08095047a2f9c05e81b90d1502561df8545096a1c342c8835f06aa025414682a7054a183407d843f0ad2189c1398db51aea345c2b78637030102562a284b5089a1c342b083bf0b221a4422185b912c2025430685ab0ade1884311862504e6311c9148d168c4b15bc53f937f0f8e1c2c6379229195116e662b858d8c4a2c92221c3bf0ac212d4226859109f213bc22184450c1a03ec62b86250ad346bc53f45618b1a11321dfc44d09f213bc8358cd30a8a12d4226870d008e164406884f909de158435b823d077e1fa439585690e5a36d42ba85b88e5b334c2a284b50b22113438685610d6e08f41df804701a21fa4395856909f213bc2b785b9888a044c23b81b9008e03441a6835b025218941e4854908f20c2c2dc87130e5e042c31286910c42188c1648393066d16e69298203183a0b8c5f645698d1a191436083930e5a25842dc81290ad11cb66c68db51ae236e413986351f391cae6898d0707e6342a1dfc561077d1ade02380bd03720efa345c4e709ea46fa2b0c0470b221a3c27784f50ac248fc05e81b919821adc345896123463ff425346b789de13d48c384a70f811586386859106be0d5411e86b71b1a36d468982730c6a025421f86451b720a9c2b040959b1a36d431a857504e6344c622829300c6047c162872d0e564104376809520e11ade11e86b71a1610243d546b78e1a08f42c8869106be0d5434582a512c216ac31086230d6e1d9c149879e8ecf0054348868f113615942c587670f3f30f42048c410a7631423b3d1690e3e1cbc162811f18ed1ade1398cc48d170d7c1aa843f0c8a0a9c62b85690b7318dc3198d908ad31894596444d896a16442a28cd301a211342b485b90d163ab479d8ceb19de2edc671812700be4fe401591ca8d17034434587191592093c35b878d0f164104839876f000200c48b98bc68d6f1adc6c88d690c66165c3be46b785f6327c6c0468b9b1a36d45e98d71024e15d42a3c3f50a8d16e62c886910d1a161c301863b23b515a62c880d10d221a342b48587231a180c311863b0b723ab45db8ce317ee252467945b984e230446058ba9180e049c948456981a2189c33781270ad233bc6da8d750c6e4a422b4c66f0c4a013406882730c6a33ac671805f2395113625a854519a603442dc844d0cde15a467582731b6919be0688bb704e62f5a2b4ccd30a8a12d42dc844d198a189c206863701a215a4139866f049e335c57a92290c8a10fc616466f81a2327c67d4627906a3642226c3cb01a211343378ead179600c4313876e8cdf11342dc8591176618dc2068127164e260c84c8644889b11342dc80d119d636346da8bd30c6a15d4093803120e21c4c38b872f0dca0b241628393002a01342c8834d079215443378c4500f2031c60680f68cdf03446758031024e0164149808f1a26102c3e08da5098619da226c5b90b2218942268d8d1b6a2f4c31a8127165a26148bc8644889b16e4312859101a219bc2268ba90d16) (ReplayFast.packedGroup 6 0x241c786b31136232c41682c710f520b61c788b5059a1ff40bd831b241a0e3c18d82cd06de1cd4174814702964e5441546b38d6620b4012801b0316158c2ac8671106a1ffc0bd8e92906b072c166917d1067349c3fc482d858e20b435942c7815e0b1a416c87f039620b2359c1f90a3e1f0c38381eb0d66183487f482d859a45f443b481582f63a52408c65900120d142ac855103f207dc40a81911022228442888af268a1f1443b850d0e7a1a9c49386b9073246843fc4811902a158c00485590ce219641a29359071e19640c888110d720e6428b81f710660c7469d882c906722d415988e0905b0dbc18e874904d23ce2408c8691182204446e4815801220ec1c78814904312e49e24815902a207632e88d8902b238c43988cb10230dbc0e586bd8a3e231a221c5010a2e4b7c805400988860022350c32d2871110e2b185590ce2333a1cdc5590aa2173c93b832d016651e2004c39b109e004c010801b03f607f41c0836301ee00221cdc5510ac6110c41686a1102a20cc1bd837f0736208433688110d7a211c2f4864b103a3a2c41f814b10e2211235ec8110bd220d435e85eb112a192c423c5590aa209242e991270846121a410c82d0d4220cc1bf837b073620542218333104215442b1866d0bd2156400981f7004222e407780b10ba6192c44b85eb112520ce40a844303f607f41b181f704e6328a40ac6a103f6006c01281fd102a0cbc1bd87f906c621440c588c2902b1a84416855103f2004c0fd801b0ac607f440a83630012229c3368129054a227441d8d1d0526313240ac5510ac60dfc336883b102221dc19988be9023004c01281b302e91a8645586a107391af60fb88e3119a2122350c82d088615442b181f706ca0dec1bf80c112261a84413887f0a0a19b44108fef102222e2350c5eb0ac650e49fa86a10ab2154400981f7004222542e688b9016603ba350c56328724fd42db81f9002607ec0fb80210b961af431e82a7102a20bc4208833115a12e428088b91c6e03bc3dc80af0db21a843f748158a0a205446e88d50972145c13a852d203a269a40ac01303ee008440a886701de22e444680d9108d2056009802502ea234444888150652052c74048d183ee233428b81c90ffa231e12b8748917309d41398e46905b110c45c88c701820dfc1bd882d10422342466c14b119923462a8856303ee19b443b82731e7d20b62a88013004a158c0fb82c7216e19b4416883b04e63ae2416c1f71e7e20b474548cd84e639b2463c8b9074520b6139882c9173110c0fd81fd11720d8c45c839d03ee07342a88013004a158c651827310ee3f1c16390b7107619b445fc82d1cf522e61cd9479110d204606987bb0db60762221c0ff1fe62044221482587fe4852221c37f06f615442b181f71172110c413887f112e21dc336865d118d110e1bf837b0aa2004c012856308860e6c85b88bf0cda2332221c55f03f2004c0fd856303ee0084a1c80c1104a4fd422180ef02523b5c7588ec51e4a0a9472f82df052622d245fc37f06f6004c012839b216e22fc47188a1186e07dca468818918f351475a48bf8aa2158c33681f71bcd22e61bf837b072615440fc8013004a158c0fb88870496093c163839b216e19b446688c7117e1f6445c87ca919b07dc6f3882e918f0e4c61b881f1172238a45fc0d3026522e62af855103f207dc6ef814b1cde39dc02e86030c72188c78a8e78902303fc4088ff2858f07e40fb82c6902322e440848258abe22fa408c37f06f6004c010811301de204441248bf8182110c45f48b986fe004c010811301de0deca4688b9287222fe2b181f71c7a3b5c758881927ea228416f8f2491730dfc1bd8013004a07dc19990b71c7a39dc40c882c915b197442448a78026006c01081cd01de0022452c1fb03fa0df453894af06c52256470865d1251224646e865d124522363f6865d0fb1222e1be801303f607dc0109266812b02545dc48898632219243ec60114e121d615d82c1116121c642485eb1051219e057947890cb0964949485f86e250ea42cc85906360c6440148598ffe0c7c4674855852a1ad2427c1cd0d1a0e347f948479c620b7c71a483f91c617ac470483b9142197445948358ffe197440f482d91421fe40a58828904b21fc44b85510ac619b432e8e3e904321fc32e8896822b04546fe481d903617ac40f481984ea09c47584813903e238c19288f0902321dc06c882690130b34a0648078152083412548058cd2490a400c9b113091fd600b800d01e11fc60c2831d1fb51f8e5f081e88f9b0ccc1d047c18a32357a3d5c3d709d51e9e7e58fb68f3f1174876476788020efa04fc0ab013e00a23afc0330802327200ac0c7009200523acc66925fe353a396c063220d16362c685dd0cbe1822395c05918551c9e8b490a3258916ae2ee85ab095500b602c802d12b51c667858e65023a37ea386c3f52581005600a8fd08da3005485845db802a176a35bc0151b511ab600a87268d1700546c5461d802a187233cc01525e919be00a8ce08c4f00548474625802a364a2dcc0151819164600a888a8b1b00544bb4571802a4d420adc01502b515a600a93c88acb00549e34561802a40b229dc015267913be00a8c9689cf005485c44d1802a1b42255c0150ac900a600a802887a71004907439f86f60e7a1adc6bf03350d3602384150791)) (q (ReplayFast.packedGroup 6 0x13541cd408b8f96157c2ac81f901160a3431090ff051223b442d851f0ab9022e3e5829d03f2022c42d88b71102042c154860d21b605ec5a788028117022c1a287cb053a157c2a881790a224e5498786050d564e9c363417982f222f418b808b068a1f2c14e81fd03ee1f3c538869f060a47b443388588f9f042c00980211efd05e61a287cb053a157c2a881f903f607dc3e7836b072e1d347e587bf0fde034c140860502f220643ed88508fdf004c00d802500420bb428189070a46182c42447cf83f2209c415882302160aa4306937f21b61f240bd87530fde0e5c433833106ce20ba144c2b71219022e14e87cb0f9e1ff404580f9066d022e14e8289032e15642a881f903ee3b2c75c87cf015e093c6fe85cd00ba00c404583e722be1b7c79691dd21323bfa3e7c5590aa2224c2e78f230c6e3c323e5c68d0f9e1f2c14e8399110e1ff62ac8551287251e405985cc8f9f229400447cb8f964be42af85590c423cb4307801b004a214c43d92d9031620543fe47cb80360094437889325b2206c0c58814853b060c14487cf071a2eb40ef87ca85130a7414488e684c70c64166826285130b0448682bb05120e3442781df0fb1213e2fe8a708513044c0c1829d03ee0a2416388ab0576239a163c38b1b7d0a2608993e105120a7416382b1292222da163c89b056a228a144c1fb03ee0e2c2fe8288853b044c010829d058e222c00442c78d720e042888dc11af50a7614e884f071e215c429887b058e2eb442e4857853a213c089838f286a157c2ac862103f221d415c886e853b0a74346800908e70e3c452429d88e6157c2ac85510ac60a744608869236e247a14ec4730226157c2ac8621053a215c2af85590c42044ca1a81f910eb03f4438ce55052a398242bc85310562314281845522ed21561608856908f02dc06a4473822600842848847071a11cc97d8c0e88e711cc42a82c110362eb4437485d90361ff48db87f290ab3ef44234473908e0e340ef84730d76215242bc2b9116d21564018bad10b511ce2ac856308e51ffe19583270ffd060e009802101e2060a423c113108e4d4c0c148498ab215442e685630ce224346a888f4830707ec0fb884903060e2c140484983f607dc1c082810011211e08993e0853b006c010811103f2214c43787cf10d2115472d8ec1053a3c1a422c60f21b521064068922907f233c40688dd0fa620f6013883ba68e1d32406d01f101920d60fd81fd198e33241b1483384b21c1a416c87f10ee20a61c181fd03ee0c1463a8302901b1f4c19090770e9a1efc9a689008fa7212433687ef06da0cac1cb874d1802208a33ac74d1f961efc3ed466d8cda15642b186708cdb19d43e983211092065c0fe81f71e7219b416b84c702da3d641818e830706001441486f50ef220341398c92901b1174246855100262104260850707ce0f24241467586421f4c2ac85630cea3b72336c5510ac619b441788ad1ebd1f4e424836d0fa620f4a1991708fa70c84424836d0fa605dc411880d09b21f8a406c84906da0c843e981771046203442081ab10920db48b8874f1f9e1ed481f480d8a321f8a3e9c849105a2104280880d106619640b684c70aa21f4c243834d037920ce1b68dd5158520b629085590ac619c4881480d90920db4406882e902314046ec480d864e375a3fcd0dd0a0e4b6a3fbc27119111f6e63793a926fd1f663fc8bad10a11f4e2ac85630ce212a23d4c5190a060e5c176874d01a63f2c0f580fb02591ace280852c8d430d9c1b488a08d0b20dc4068d5311b1137626c92f28737173412743438db60d0a18ac1f903f64c9217ac5032789095e2888dae8307060c43a87d3057a1faa0c1c7db11da0afc451417982f2226c45b82bd118905e60bc88a3056e22c20bcc2af056623b2004c563001215643388179071e07e400d802503060cb4197818b109a147c43d87f702f63a64149829526d1060e0fb8009068a05e40fe8303060a0e3c0c1887b10ee0acc449935d028e196444b817120fa209a0c1c1f700120d140bc81fd06060c1432c86a10b6e095c0b8816d0306172c17a88730fe6208c42e8323097e1ea217ac51f0d621f0c3e287b50db21a14191881f0ff21fbc1bb8fd8830700240bc855128f21a841c7855f0ab2006c01086210b9a02cc0c14257a8f205e43508009068a07f40fb8305071e157c2ac8551003600849ae86210b9a0e6c0c1c41b0222111a0bcc183001205e41c7887b109a21dc43f81cb0a3e0ddc463417983061a4c4088009071e15642a885630ce219b40bc88b5063a3d7c1cc8fb482f315442b181830d26095c33688110012158c2ac867103f23ed40bc83990c7a50e212bc1830d262044004838f0abe15642a885630c4219c4336855f0aa21a4c3018257113623142f58f2684af07e40bc4183902200241c7818310a221cc42b885304ae0b341b7884d058e1fcc18d82f50e660ba40a3814b272a208a17ac7bf0e721d0418984dd10a90b1e19985590aa207e40fb86b283072044004838f03060b1c44d882d11950b1e0c182c705ea0ac441988a085eb072c3ec87d305ea1f2a0c1c1cb0a3e0b1c41a839310761f643e9831d059a45f43e1873b26ca1ad418a831303063c5241dc83510760ae415888b113ae21da41dc2b1116520d6004838f11960e3c2ac855103f207dc43d83330d674d748d042c79022) (q (ReplayFast.packedGroup 6 0x1e6478b840b1e151e6608d80371dfa104c2d2803108f21e6c73e8e9317aa0664370915f20823cac8928ccb0c723c9a3adc4011e1500de01b875b1bf60fd4785475b806e1d6c3cbceef07d23c2a3adcc1f0eb500de3cb80371bf51e5e78580310ed7049c891475b9e4215bc3ad876b1bf600c43c3cc4b1e151dae3ad8037806e3c2a3adcf2107e63c2a3acc0310ade1b7c387878b011e41c415f85bc8eaf483c7774037806e2ed4790472da3be320a01bd19f1cca01b401b8e4100824774094870f137a3bbc210918d242e3c9c1248575199609cc76e803b040639f416f869788fe3cba01bd2091e5602b47778421246200dc2d08ccb25063c9c797863924ed1a1638b875d241d0c3634b830d00de02ec05c824903521a1476e430d8e5a09241868f170e8b12a41ec8af28e5b1b5c749469780e61a5a368d2091dfa19b46fd80730c5e1674089811f024a399472080410cf23bbc9098f2108361a5e90c80b904923b7434b86a1861e3a4a34bc1a90d0b48dc73e467980e607fc1108883082a3c8405d80b90ade1e9412681ad00ce3a4a336c1270fb912768518db2893318b42ca81f9024e103472284990b7a3bf402d878f1d261b9400a80931cfa065c0d1818f093a3c5a315c23904fe3b2487c872d1cc917b62ca862b07fe46943c690210ada2094907800100663adc6fd82390f4a3b2222bc67d1db90eee315859507fe15b41dd85d90eae1d6c83987950e8a0f342f684570a02050a1dfc6811db90d661df83591c82005473e4625883a108c7778dfb0ae61e5a147c3290cba4b4c147455f871a4b2a2aec1cf0a760d2a2a8c51728a512ee193801288e72fe43b543b9898e20121cdc50d0eb10e5601e83c286bf18e480443158086363a182c50707710bde1f9878685db15ec8cc417986a205e20e3c583038d0b6e292943c85b3149433c429d82d24132148c66f0da10a3e1b7886c83fb15f43cc41fb8afa2e5a0e9c0d105ed060e19890a682f30d7c31240218042374c089850309b213fc50a817928de2bc425d85310f021e247e587bf0ea61f0456c8183071a073434681eb17d203ec57c90cf086a4dfc30690cd1af5060e57585c5186a2b920bcc021276a4ba457c408b88ba13143d540219ba6140c26c9201142a2be44e3845d18ca0d0426381672712162c334825715d62b94026832706ce0f243f181770f55006e92f87808027383c2964009801207ec0fe817900260df453885e901fe006c2fe808b0049006e1be8a7103f607dc140801b01d6157c2a88601117a07e4a1a80210c760a22010cecb0526399a00dc91303f607dc1be828101a629c42f48c37106d004e0bc800903f607dc0098a71050a3f0c1b2838b0712034c41f802111e2006c4184021907e034c3e9880d00420ad40c18315062e074c44b88671025074e0e480d303f207dc4d386fb0e061ef48ce82db05be1d041478ea483071f4c3f68505064e0bb2010c7d31196006e2829413134d004e0bc800911ce006c009808b0041004e2f485fd002622f415a87e0803717a407f81fb03fa009400985e903fa07ec07f8025004222f415a81830fda0e2400d40218042074c46288550fad074e15a82b70fd500963469460804307dc0fd86a10aba1f4c1c1883f00420adc3e78928804307dc0fd86a10fa61f3c465401b8bfa1f4c1b581c90bd207e40fb8be506021ecc3dd83170db620a4955883f05b20b743a0828f05223cdc31d8f34802707dc0fd86a1101a1f4c009801b004a00844898907186e2f9464980d30f76221c18b86db1fd6219c34241838bd203fc7f981f91952334c14a863b106905e60bc800903f207ec0fb818303a61fec239837d07e21a3477a82810aba18ec1cd41d383ee07ec350883110b60a740e988f0853b07ec0fe81f70cd9074e0fc81f704b21f0c38387da8307002414e800903f2060c3fd84731dea157c2a8861b0c01060e4738179801207e40bc81830d2e0c5c1ca81d3053a1f4c1c48a710bd21f2c18287b31f961efc19587db0fe51f2e195881e83a71a5c0c1801303f607dc01081d30ffe0e0c933469783060a74430869706da2eb440f429d83ee0e2c6df829c830707ec0fe81f70d42060c3e9866d8d1a0e2c6df8a710bd203fc0458362830707e41b583210cea21820bcc00903f207dc0c1866d02f20b1c3e5831710ce225c426882d106634443ed47cb86d607dc0fd86a1072e1d3c12c8841112e21cc05787a88cdb07dc0fd86a103f2209c411886706620c5c41783670ce905e60c18321110e157c2a881fb03ee05e4069828505020e2c300417986d60e5c3a786fd05da0c5427f8178862b004c00d802500420bb42818906830707dc8188315030619b41b587cb0fa20c5c43247d18ab215440fc81f70fb20b048d087d08fb315642a881f903ee468444947cf86d622223e5c7ed058224a218ac1f703f64f84140834506291a5e0fc8674860b07f40fb86970cb20c1440e46a1871222a2004c00910ed19d633a839680131f2c3e787d90012228c19886a122e21d343df933710a11f3e2ac85630ce23b723e5c0090642228a1cdc1f91d9607dc75c811302523c346fe839b1e4618e47948575213a48e21cdc0310ade0e6c625455d8abe154443e439b881a3c3206fc03701be41c20bcc01b004a02bc9828179026606548ae81bc851343fc43841798ab215440fc81f7015e) (ReplayFast.packedGroup 6 0x37ec79081a3087e018a138cdfb00123b24790803b0c66332c820878d03461df42ca92b71e55068e2068f0a80af00247648f210ade015c38990410f2a1e340d18f270c6609cc13882a39dfa0bec78542719e4e01dc2d9843f082a0f9479585d90c8a17bc3498f33203e1afa0d1c56f0b0e3c2c641834d1df9015e94b876f24223902001c02d1e42000c75b856f00ae068c6fd84151dfa3c2c17b91091905068e02b83e700063adc0048ec9005a3c8473e803b02361cac13886e10dca3c9c820878f0b0e1dbc10382671e5e1634031cf2b0b2a18b43be405780063adc0048ec9005a3c8473e803b00ae0a3414b8f2b03463c9c3198ccb20821e340318dfb023609c2031c02d1e42428476e82a31dfa1ebc03142a38b2e1df41fb830c84e300b479080031d6e39f401d8ccb0e2e1b9431980091d921cac5ea9291081e3a4c77e89891e2d068e0018eb700123b240168f211cfa00ec02b82971e5616b414685870792003481b405780ae37ec08d81a31e4e4634720854f045b18dc78541a38c66332c1398b1280af011c0d180571c81068e2a78633232a3c9a02bc04700123b248c68f270c66332c13987130e5e0b14089913b0896162c1d84003805a3c8473e8003000200d40178e411bf6015c11c80711bf2358c8958efd1e4e16b4795861120861e841f39046800700b479080031bf6068c11c80711bf244ac77e85ad00ca3cac82183e722e647fc3b28e410f3a358c3088f268347000c6fd802d1e42015e76491690e461d1c4bd8efd05ee3c2a001c58f00a600b47908e7d0236015c0d081991dba3a4c0018ec922d21c8c37290a907ce0f22001c237251601ec116912b1dfa0a342c983fb0005015e3938ec92086015c77e8df9082208dc06ec3bf1e2d015e82183e7258a1b7c839805922e500b673e80571cca068c77e802d1d92002420d8eb6805b220c6fd811b005e0164940841b009a3adc7208271018a00b4080828d17ba08fc76e83fd189e1c44962402d818a00bc37786f10dd2410437180dd0402052c01641a39e16015c73280650b0239f408f82e10b42068c15182dd1d9200247018eb685bb160416e42a39cfa015c7328065023e068c17085a11bf604c401783f522463b241e884131dba0ff469582a312721b842a181bb208211a2209c23f24dd0f4602b81311bf639f42098f1683470f2c1f38421083a37ec78b802f2246068c764808d0dc21b7c820907307a20f3c2a183d908d301ec829848b1dba493c75b42e180ae47ca16ec24124c10a8e1fa82e080af39f4151807500da01e403b8e931bf63bf476480091d6e00bc09b819900ae003443c8f17061e3b74122926f283a168416b8f2b02a21c8488342a385463adc16e8be31e2d0b761518eb708360b7477e441b80a64a0216ec2a31d6e307c6fd848b1d9239f40d1802f00ba0fe488a42a39e1639f40048ec908360a8c78b913d1bf6049ca02823f1dba0ff423b8e7d1dba0b746fd81ff1e5e0c2464a893500be06ec87a8efc854739f40048ec908360a8c2098dfb0482011c05d4413895e020c093840b034625cc49c823f03890a8e2578e7d083600ec1f38421082637ec77e81270346017c3868e4517f61b847958f272082425c1518639047e14cc76e893312820acc627441b8b4e07e401d85810226106c78b846907ce10842098dfb1dfa068c02f8e4517f632547958f271e5e177431c84d10c0111a620d8f1708d237ec120810b182511a6089803b0106102c0d18133012646343708f272082332a20dc113083a44f46fd8133009a46349408f271dfa15d41398546881304dc38a43fd834a068478b84791cf90ec60318edc861b3c5c23b80638cfa3cba01bc4690879002601b8efd0cda37ec0048eef11063c84785863700c6399421f8f2b052a0c34089812907623902186c0091dde19b46fd80371dfa018c732843f1e563c2c4418f21008e105403981ff04421fa433c84091e2d018e3368dfb006e3bf40048eef11063c847858637082a0a4c8b4854f023e1c7c720872f231a0b141398f2680133c2c0048e65006e3bf406f80091cca19b46fd80371dfa16743178063015a3904020812924263c8420d830c80c718bc03180091cca00dc77e866d1bf60f9c1ff83fd1e423c5c2d2879b1d26019c498826704e243e47204063801239943368dfb02263c2c0928e410082018c4de43a9887e3bf2031c0091cca00dc77e870f1fa6018c06fc43f1e55018e785866d1bf600dc77e86d1220e0ff40338f1726523a4a004c009023e3c2a004c66d1bf6037c720804100c60a4c01b8efd00e63c2c6358f210b4a106c302871d07521c3c38986ed0e5e151416280c30c4618d479380090afa49dc2d5865700511c7601b8efd0cda37ec20d85a504e650247934605806e3bf43368dfb083601cc2d28f0b00c603ec7958db10c5e10cc498826704e63c9c2be86050c7e3cca06fc57b04e2045c06280de8cdb19b4777857b1e16049c3af466d80ba00dc77e866d1e42166438e910722d23cac3acc43f1cc91c76018871d1fa641043ac929719960f9c720918d1e4d19b6018805d006e3bf420987990cda3994149872b0dc21b7c8208fd3199608947938543231a494c720466d806e3bf421f8f0b0cda3caa3ccc0371dfa104c2d2805d0f32399421f8f0b1e56049c20591071e2e1c8c23c879b0dca39f45ea8e928f33)))) (q (q (ReplayFast.packedGroup 6 0x3cac21f8e65023e018c3b68458811f00b479080030bda3bba046c02d1e42000c7778041008a39043fb8eb680fb01f477e8f0b005a3c840018eef0ada1cb203ec0091d6e00b4790859900063bbc0488e65087e01f4795808f0c5a0232048c0031dde00b47908c6b1e1501f60048eb700fa3c9c0168f210b32000c777843f1e5618b48b3878b1fa618ac046ce4118e63c2a03ec0091d6e01140fb802d1e4216640018eef0ada01f42de878d0f1640847e983e31c82023477e808f04863b748b4830f1cca3a4c094801524ae39f43aa8f16811f00b479080031dde51cc0948f0b18d63992046c0031dde00b479085990ada48bc03ec02d0c663c8202bc02d1e42000c777868520c500b60168ec9040e015c046807d1bf6000c7778583008a491c77e808f1e2e108c0488e7d015a06e41d280bd0ba63cbc03685a1239a39948888f2a815b01f46fd808f1e2e4934749802d0dae3b22048c07d1bf6023c78b924d1d2600b41708ec8811f024473e927b011d024603e8dfb011a491c77e8057005a3b240018eef215a1d8c8109206811f3b74046929b01b9015e02b808d80fa37ec01682a31d91015e1f380571d6e160c04692451df90236001879680fb00b476480031dde01f476e808d07de101477e8f1700123adc2c18cfc811b01f476e80031dde00b4764808d015a39f408e8eb7048a023c02e81810ae6024208ec05d0af60602056c07d1dba00b4764927b040d02468f48f26811f3cac046807d1dba00b4764805d00ae3adc93d8e7d093a45ba046c02d1d92081c0468e9300fa3b740168ec900ba000c777803324f6091473e819901221b8436f90211fa647346d98f2f1e5644048f48e410c623c9a046c07d1dba3c5c0168ec921ea3bf404680571d6e160c1228db31e5616848f485d31e4e1894785408d9e2e43d477e802d227e3b2203ec02d1d9201740018eef0066023c03e87230dca1d1c64780911e2e067474990f50119023e001875b1ddd01f60168ec90d4200b4764805d00063bbc019811d010602b477e8719011e1b7c3768f0b1cca015c75b90f500fa3c5c09d8e7d0302150c3bd413b83ee00b4764804f027600a406182930a8904760568efd005a3b2421f8db31e5502b60168ec900ba000c7778033061e30ec749828d015a1da43738091011e065c08992d502363992056c02d0589018e8108062811b42b477e406380061d5a02bc063005b000c777802d048237ec3ad80031dde00b411d8eb700ae023473e80031dde00b41208dfb006608fc76e823b1d6e07e439587611cca3a4c00a80ad1c8102360018eef005a09046fd823f1dba08ec75b8f0b034210044d4407f80fe122a016d23d1bf6000c777802d1cfa3c2c20081a1011a3b744d48eb7023a01dc245411d9e1648f40d0808d1dba37ec0168e7d00063bbc20089a91d6e0474098892f18f206ea0d0cf0b024e37ea046d23d1bf6414c749805b00063bbc200811d005a39f401e808d0dc2408400183bd1ddd047691e8dfb005a39f40d081991dba414c749402d8b4e00b48e98dfa805b3c2c0018eef010600cc20081a51d26016c0168eb724f6122c94d8edd00ee3cbc0ce87190aee498c046402d9e160694749805b0b4e00b40018eef080200cc08e808f0dc240841e941a59e16169c0fc80031dde04ec829807b04623b74245828d1d6e0b7477e90f51e2e069417b8e65002a07b472042f780063bbc200803300b204743b380911c821b7c02486ed22a600a216ec07b09163adc8298edd00063bbc78584010066020c0fc805f06b21c640478057a46a1b82016cd7f1cc9000e02b8dfb005a3c84001913d1d91000e001802d1e42015c6fd842105ba3e4474980091d6e0b8693d86d685bb00b479080571bf60a8e123820780123ada02bc003005a3c8423c80571d6e49ec78b8edd08fe037633f8f2e80af000c028802d1e42015c9408efc80af000c23c8f1707f2017c1e5803100ae3a4c1ec819f0d99015e0048ec9000600b479084791e2e414c76e80570d2d018e0048ec880af15e40188c8b05be4a8a016c00308fe3cbc01680378cf63c5a016c4790007081c77e802d1e423c2c31b83f3005a3c8403184771e5e15ac1038efd0b2e16f402b8eb70b1e00dc031841f0006399403680531cfa1e343c586f501ba087405e80bb23060b5c0cb81291d26390409b803502a1037601b80571d6e081c1518efc80c700b479080371e2e015c75b80dd074a018a162d0ad1d91037606e8f20854708e48ee8ec8840f00dc02b897b1d6d018e33d8f2e806f000c732802d1e4239f46668ccf1bf600bc03182071dfa0a8c2078f1708e200da151cdfb1d9201747908f0b024e023c36f8fd31ada037a103cdfb00c63b240168f211cfa00bc1fd876b1e15018e0168f21040e018c7954207840e3c9c0168f2100ae3adc0018e651cfa425c11b8edd07520fec2cb897f1a55081e02b8eb7000639940168f21040e3cac84b82371dba19f4138cf330f0a3cba103c02d1e42018e73e802f00ae3adc2ca862d00c61b943c78f0b081a049c72285bd1dfa15ac6fc8f2f046e3b7434084771e2d018e0168f2100ae3adc73e8f0b005e10340938e4501263bf40d0928b1db9015e0018e65005a3c8473e803b001215bc76480571bf609c4793858700c61e3482092970ede081c72082671e5e163478581a389323caa031cf210546) (ReplayFast.packedGroup 6 0xe2409d43c1a79a437c1e04571a6560d022b5c56b095e08ec2b6d483278915ae1c4856900ea04ea2b4c45d09d515962288b708ac710f425642ad8662082c04e82ac8a77062429d455d83c603b607280ec8ab317f47f842658312129403981bc847715748188565186a0e24293856309fe140411d8fbb01ca11749da80bd07c21584257847b0ab20bec1328b688ab3156465f4565a06215745d689e28ac70e2422e850f02be05bc7dd817507c22ec42b0d3b309d515768188c35153e149c4dd832b097a0cdc1c4850f1f763b7c76986c70d8611ec2fe855e8ab7309c2acc55f0bfa1b1a2a7c37d0a9e0bf44b4454fa68a1f0c3da8543233a0cbc7e28659260d0bf65e485fd0d721a941a8828325b2030417e93ee8a8f4dbc0ad83f08a8b4ddc7fb838f0936096c0e69395201a00940ab81ab036e4ae4072802907c212a22a1c44312b914ee0c380288a3b1334014809f2731144e87481892265137e14082850afa3a5a26ad0c92689134628b93bc896f082c7f582850d3e3c7a255c5f12889122e24582a881db03b401444a18bfe17dc047449f8be2009a1d7c517075d12761b881d889370e248fe44999abe44749e0439f8a321b743e0416382c603b48fa417d84160e7a001c17d0005124e0be88fc801705f4005449182fa1b2a23fc17d0d9d11de2dd868888e310d4958446f865a3352234c501229911662898117024a263222bc0bd1f75112e32e8cb2884314446e4441b8e12417220ac32b00250ff635285fd0cce19840c081f70b7e19021e9cfcb077f1d343c087b3072e1acc33f8ac2875f0db43588fc122e10eb628286fb0f663d2c5f2412d815e04b20bec3fd0a2e05f41d783ad279e10521dac38103490d961b581850a3a1f8a0bec365076205f41df891882fb0ec41b2886b076a2494421817d07a50efe1d8836510860ed4492817111be21ac1c681df102e431c1b283b1266e21aa1dac365076221ac1d88365108630d446f83bf2642072c1d783ad07690d961b28838806f117427581890a4a128c0d4803722622eac0e88435094211ba20cc57f0afa157a207c3e109d50d961b289151f7a10621b2c40f06ca12c448143658832145c28083af075a077c1a083650cb21a643d984df0396218a155c3190555106620784bd101d10563e186b0881f0ff48f8840e8783143c22e83c0882722ec296440f881e218c5d6880e8823073486793af086a02f2207c83902ce4e5448a4409898e3aea1fec3b112110f8e24d800087b3131c78c43d39f7a205a1e8c2570a224bfc2af417182e20e6c12b43c1898a12121dfc3b10a0224221dec5bb0d050eee24f8000876f0d0463283b7273d0ec61d88540876b147c26f43b189860b721d5c74d28890b76339800082fb0eac25b82dd02f90ea61b6839682fb072c1d783ad0a3a12dc3a1877302f90e9605881bc85bb0b743ba87c5269905f61d783ab02fa124a107c20f0b8e094a13dc27b03a50d66331808e861b03544da42fba76e2e8217bc20b23850b8662c91f710110b7626d84d909210b661b3814b1fda0752162c32106460c744ec42ab86da3f7c8d342a380f21eda149c5090d550a460ab820484e3168ca1741e1a75a31ba0bac02902ea03940f0423b87124302119c455277901660948704806f016401b423180b2157200ac0590029027e02c809e845b01642d5420780b20ed2102c059040907e602c82aa83ef016414841ed80b2352a0d2c0590d59068e02c868a8343016430e419d80b20b620c0c0590cdd056e02c8626827701642dc411d80b215c208ac05902b5037e02c856881bb01642b240bd80b21582056c0590a75024602c84d0811f0164255402980b200a2046c03b081101f6134874880c711542ad40598ab2158c338800080af3fec9a6403d89aa419201cce67022a390a01bc15b206500ce1b684b4805b089c84d4009940a3404556400380c203143694001805a3c840018eef00020ffc7854001800237ec0018eef006600dc3c786e50e5639943c6902100123b2402b802d1e4215b4785842923b210fc0d18e40806f00b4790822d005a3c840018eef22ce3cac0008dfb006615b42de85971dfa3c2c093929500b21d62004c0031dde00046fd8033005a3c842b6878680033c2c0008f27006e3b240048eb7005a3c842cc80031dde18dc6398c6b1c82399413f90f8800300b479080371d9216640018eef0ada18cc2de92290f1a1e2c732902123ba3bf4785906700021e9406f403780063bbc03880370b2600e47938d331d6e08e48954039805a3c8402b80370b2e3bf420c8f170b2a3cac0168f210cf609c201bc02d1e4208b40018eef005a3c849f1802d1e42000c7778039007a00fc7208e7d1d6e08e494d8d631e5e3c9c22b83a51e5e015c0168f2123163cac0318efd083200da031cf0b005a3c8400183bb1ddd015e02b8dfb00063bbc0168f2118aa1e3437080031dde015c6fd8033005a3c842b691670e563cac732843f1dfa320c785405780063bbc0168f2100fa3b24038805700c61e348b382331e55018e0018eef00c601f4764807100ae456473e803d005a0f04790405780c601f4764802d1e4208e475b823d1dba19f4797805708f639f2031c02d1e4201f47648f1700c608f41df40639e2e02340168f2100c61d1491f83be80c701f47648df900fa3b240168f2104723adc7858637011e)) (q (ReplayFast.packedGroup 6 0x11740028333081e01d492e896c89f352949e244f5a5aa1eaa276d0130af60a0a272d2bd001e4c72245c2a1243a4af4a32448380ee01b4128424d841a093220fc25b24ea02ec02291ea879b073c80c43b9a59e0a1211ad027046a12a2176d21d28c90a864b6905f0fea394a138c50113e109962f18620842f0a1c2c482808203080c29290ed020201a41b1420389ea19541b141a189f249440344135831206a42aa41018caa128c25383e12069039622a8afc819b171ca2f4081899a1eaa032d0070d390076166814b28d5001600e8005133d00760408203003a03e4a4280050a2e32ec20f40319f96453a015c50d077100160028031003a080c09a848d0c3601941f383d71dfe192422383cd0b961d8c10b90411a8600ac0ad40658062020400e80050406186c03285fd026a329c12d8383182e0394263852508ba03340b68487090650bc27292c280cb096c1c192490506411432187f5091500c600e820301f2020400e8135000a080c2b8828d04b60f5c77f848d07ce33441e687650de20194018852508ba131486585de806312341f38cd107ae3bfc1e687690e4a096c1468383006235ac1508c3b1d9500c630f848d07ce0f5c77f83cd0ec6410433881a100621e7a015c2d704ce00ac10982011d7101961c18283050e411410980f11cce030c03281008407007429394c12415001600284c7000a131409a801d040603e407242038a4e0074a608005241613142b84005803a080c0b68005000209c422e82ed19a2020409a94c507061494132839109da0f5c28986171ffa50bc6b5848520c2463a276d46f0cd509c61058331203609c417b42ed800a13b400e40058406065c00e82d7091a482c2b883e70a4a0f5c77f816d24b64c4c73f8177079a1d8c9b186f51f6e00147e5874d004d080e09a801d05da3c64a63858707ce11741eb87ab1dfe45d476590ad0ec6080c3b44587826a0bb478c879f298d0bb600e84ed08ba04d400e848d0a4e1b1c2b883e707ae43b43d58eff079a45d43b187691d96080e82086e70406085e19d912d1dbd080e16b826704163ae41768203042e3bc42b78dfd183e3c8a2bac3831a0915762d785a3085911661eb9132835743cc0c5801f01e2417a09ac5270102007409a94bf0d8606ac30d94bf290a11647868649023e172c4c08a7488b33c34228941708b22a9a066c52508ba128c1ef80cd03ed06ae00e8135297e06ac9da82b5150d06ae29386c303563c320a9ccbb0a6104d600e8527222e020400e85270d9215c426283e7290a117416b848d07ae1eac77f83cd0ec61bd409a819702da39fc2ba8004826b1574879818b2066007c09a8e7f01e2390c01a81530aeb11642ba457985820ad456e457585822aca2a8c4b914a90f162818458842b14042818a4e805f160c2e6401d803a0f1401793b512bd00be293802f003a131404083c508ba1eac2ba86c307ae15e410a80b50b962eaa1e2c02f003a131422e87ab010215d42a883c48aeb17f4286838b0d56199432f85868aa300bc00e84c50a4e020422e87ab0a4a0f5c25183e70d863bfc2ae8551051a186c32485cb23361bac76545518a4a43a42b0860d140e2a4c2a88ab4803b02042ba801d298a257c2c685190b274154296401d810200bc2c985750aca00722c9c59d0aea117401784af25e2164c2fe850d07161aac332865f03ee0f7c2b045938aea02049788519290a15948a64575810215d42c994c50a2e14b43c48753288a009c4a54575805e16ac04085930aea00762fe838b0a1a1aac332865f030206742c38cb705b600722d5c5930b3b149c3618f19098e15e22c9c593005e17f41c5850d0d56199432f81f707be12bc29293130102161a2cbc5032955161e0fb83df030214940ce858700ea43a22c9c593133212e440889ac8b2702042c994850ad712e42b545938a4e114417d881116b9163625c899c8b0f0e2c2fe861b058e3fc4223857b809642f22bcc337058a3b7a2bac45114a22d7419386a88a271334289441f8a5e15941e2d3b5153d085610a85170d621f243a9839720ee3c420d5c2b5256900be292848d08ba482c20f84c70ae20f9c1eb90ed0f56061c6698cd11e323bfc1e6876320420f140178f31285e43842d1850d09fa10d404f853b078e10aa017c1970cfe19ec76f8f23035a06ac19a823f1bfa39fc765802f21110f161f38567078a3bc4890907f1bfa06a473f441f8a4e107a1e6c3cf215a0f340328ecb0b36399c95b8f2c8ae710dc24b45719c2e3c322b6c4510881101e2b6840707da35f2203cef7080e37ba2b6cee11dce0fec6f6456b8a2e14bc3c08c01154d15763fa807500de00e220fc337058a456a10ac31912dd082604883d080630b5c1338567042a3ae410482ed00623bc420f8dfc8ab7385c780455581da076a00ec2c50039144e1eb851287bb046c6f542d5897a24b211dc4bd12750206040845d0a221a3411d81cd0a4e156c867843301220f7c4b187e70ac1053e16a855522550206040816f029e078e2b88c64829f020411d80e5a98e15b2040c56b0712143c0b784c50ae631940b383410b16078c072853b0102437c875814f271a03b2040c16f0712143c0b381e301ca14ec1a084c51a861574331809f07ba053c3d880808ae7131429386c30476520c78c8c35097a24d449b8dd9128515761c481651a8615722b5c56b00f2) (q (ReplayFast.packedGroup 6 0x21c13c4203898a10b20e9c05f28a106c60458570829f0ccc128405f800a017c2e881d30a4e09ec087c37d1fea3fdc9bb825b071e080c292810f0c361fec6fc8d83095a06c4251410f821e0df47fa852526ee096c1c782030d7e1a34012854504021a8c27e843b0ff6360c0a781870ac509ee1be8ff5219a0fc42d691d312d9080612d837d09d9074e02f80050ba2074c0d08527000a017c2e881d307ae0e3c12d86bf004a11740a0c52504f6043c81a84ad0ca63ff40a087fa83a7017c0028ff7071e0df41c9852705da074c17f861b290a1fec27c8201083e211c19c42018c46096c1468267046e326c60b8ead05863b8a0e9c00500be0bb40348ff7071e096c1be85270d7e385c65b82a106c6080469f81d305f20bc435192ff050108061be8069071e096c1b1810f206a1494101850d087a158c9fd820085db01a429382ed0d7e186c866810f03f10bb61be838f04b607341b18ff727a21444806939505de0f3408082010ae616420d0c3d70a4a0e3c12d837d0c36432c92890cd0ff60684279810f06c640d40a086530ac50806292838f04b60df410184fd04f6043c21d815b04021fea13dc525219a0fc430f8e6b226e12b2100cdb7028340d43d884ac8203149408082030ca6050433883df094903c622e83a721d9039608a81c4810f1a34043409da5aa022a043c50d219d01be2be94108043008453a405f80de027400282ed00be021c03681a9244d021e176806f01e2519202fc09d05da01bc002852700be021c072416f8b464502043c06d07ae14941be80ab099a427c868925921d20a0498d8c3f065e3f14254834f062a021c18340e585da017c036809d244d021e34f86be80bf02741769387000a01bc1f383d728ca031c02f83d7099a003c21691310a7605ba02fc48d01ca51941338cb71de637c4760805f079e1bac3b182b92082272c19180871da20e6419c827b05ae080475642ed80de0f5c04e80050b0e417c4b681ab239e0c54045424d87ae16320d4c52506fa144c31d925882df10742c0907b08b101be00281a90d72385c04e800503521ae42ea806f244651946f88f0302de43441fd80791de506a604e946f0a4e027403792230d7e211c0d442358a9a400a039c62d1e0d01be04e800506fa25b405f905f008202ec00b806f00e6463c6cf8417286d06a628b8dd30a5e1e0c3da81a9271e2b7c1cf8a7883532b4c1cf8a6e83172b5c1cf8a7282df2b5c57a91b714e503360af80ec813b0274002837d02de0e741a8852507ae03342e5818b0032120c103863b21d1062e00283d70a4a0df482f896d0b0e11140d580a1086a115a066c09d019a03c400c946500da02d409ac18b011503c686880750115033604e80b987ae1314245409d800a0df40b78525026a027405c935d019a01b490e92590bf618fc88184c705ee175a066c16f026a027405c8623001e03c205cc00506fa0e741a8834f0a4e1afc44280b900da4964868869f0502385c0e39466817314942ec409d8172131c4b680b9013a00140b781a926ba04d42928235037e0334827811505ee10d4224863d0bad02e6002816f12da06a49ae81350a4a02e412685250b79093625785aa835300141be816f073a04d470b8ed11d1e1634a50830f1d8104d6002837d02de0e741a8824d26ba06a400c807525aa43447f59465026a0d520d4c00506fa05bc1ce834f05da25b40d49341000a05bc126837d073a0bb42c4853b06a211c49ae835586aa11445ae844317290d56a42856b27890bb668c896c849b00141be816f073a0d541a985270d7e0934007801900ea0bb401486a3019e433a126c5270d7e25b429a8d19272a02a429d81af086a156c6618e170b2e3e3a05cc0b9041a0104142863f049a470c81391128bb313d42ec91128af7118c338402f8a4a13d42bd807700ea120c0ba8bc1005d15ee27a857b21d216b40ba45d9932209442d1802e8b73117446485bd017116ae28b86b10f8e1c2c3a585ab256a14c217bd42f21c2170417b428b898a131c22e85b908660834020804700860a2c14245bd80de01cc98945b9a4ae16be05c80730b1916ae3e09407278916762f18cf889eb409c27a458d8a4a111c8c8910d095916267f08807204e24f22c3c3d7231d15ee81b802e89eb00bc2d28250891714942238445228210cc9af402f84a200bc125417584a2092c2c191c882df001424586b902de001431184c50666099c0ba800f243a03c6a3290d107c201dc06380fb00d200141c98267217603c428790cf087613d42288981154d13d67798ec11f3a3c1a0bac3330a4e417c4b6823d0486010405c8073231e0a848e7847902ea13e428082fa891705bc262845d000a0ccc29284f525aa4874a3290d100ee01e4256910d2196122c70b91cf1de63b046f88f0708f248241f78ee289eb149482f896d0082495c05c80730b1212b2145c28b09110bb62738206835714942228435286d05d672d8ec11d5a3bcc7ea8ee282df1174002816f066605d427a896d014206ac3d54175800a161c35c816f02ea0014199948509f23c042bd90bd05d915ee133820d0af50e9e1d384848b0f117400283330b0e13d41eb90ed0b134434223458782de0014199848a8af73ab42bd8249008e3c0c6448ee28af751946f8804d1dc6155620285e482eb0ccc150416f800a0df419683330a1e05bc0af8fbb02ea) (ReplayFast.packedGroup 6 0x2440d442a1a1ae472206ec0dd1bc90a5e9da9406852b0da41b68b2e819f0c9416c40bb819e044c05d406fa21601ba066c389019900761b8801c85170e0c9a4427b891a0b7213cc38b0ab1099600282dc80b301b402c425f8aee0e52126c1130ba108b620189ea843f00ec38a421d968a113c5a6421b871617f4355417d8cbe19940be4217827626da104c5030aad067628c850306d60672100c9e9089e27ba0efc60f03bd068628081a083fb0db41b58a5c83430db40cec4bd0829004e281836b002504ee1c68511039a017c0d0838d275e04ec0ce41df897a117a0e3d3470df506c69da8b708357140c51841a9817a0f420d2c0cb010d068630b81a5012218ec2af419d839a144402f868d088e10441ef820882fb06040ce414f826e000a005c6f700150506281866a824312f417a410f897a0cac3a84101815a3faa078c4bd0435033e0678b43057e2c22067c2b905622c8a05dc2c118d20aec587404f824237aa025c21f009e012c12b40b9871a14449e890c120b6021a037d0d7045900be60d842a804307343264005800a00bc98a800500de00bc01085270172186c08790cc80430084002806f0d72520c01780b90342532a037c06f005e001429386bf0a8a0df47fa80bb040252bc08740bb800a00bc1c7825b219a0fc4936861f253a1174263840e80df0014017838f04b6149c03793ed0d7e1a3484585e901fe351c17c839a80df001401785b500de02e607f8cd9069501be286868d08ba0e3c12d837d06c6021c08081410ae610e4866403781a202d42e59027175500be00280b900de3534017800506fa02e42929389098e11740a7808107ae43b42898189006e16a4a1784850b0e4184272402f88ba02e42638005005e01bc067833301a202ec0b6817c817702e4002802f004251049c494c513324f1425c8443135901be292800501724e24263802f00de03c41978d43016e16f404e80bb09ce00a41eb81a903564df2078c06f000a02e4017814f098e510422e808107ae062401b81a90b0e03c20a7c021000a02e4017851728824e24a62814f1802150c4b4414f8f0251bc297406f800a00bc05c84c708ba0ccc067806f0a7a05b431f857480df02e4263845d019e01ba068c0b50b96053a067c525204e5262037c021000a02e401793891332253c03780fb1302153a037c00501720ccc0178021100e4e24a6284c7129e40a42a7835118021bec24e8dcb01a6051c03740b9800a00bca20845d004202e428093c5095e531c16a83d70ac102e64b48bad128502760228043076635ba037c1bf26fa14ea017c02f004225d202dc60f08bd00be017800525b201bc96a808b00b501be017805b07ae14941f3845d098a022c25191751cce3bfc8cf8eca80bf1a449bc405b8ae200be002837d00b6017c017807724b20444150903700d607f40678553010e1802017c05f005e01bc05a809c80df001402f909f00da43447f5837d0542071c08880cf24b201ac292806f04f243a2037ce170222033c002837d054203ec010843f07be02e4a41898d1e063c1c3168966805f016c128802f0b8601ba05cc0d10a4a496403584a10d46193a037c05f07ae149400c800f00b6001403780170a3a027402f406f86fa496487290e8805f017c02d802e80bf017c03791b9204e111a037c0b90042385c0374175a086305c141406f9cb63204760405f800a016c1be839d00be05d41a981550b5a01ba0bac00506fa016c1ce835300be09442e1806f87ae14940aa85872322099202fc52500b600141be8e17073a32dc02f94a1231e46442ce844680bf05d410e405b800a0df402d824300be01b4150405f80b601bc002833300be0f5c2928587088a0a2c245405f9a3216ba02dc0050666017c96a808b0a4a4b54002837d091a149c70b80691be232dc747805b08ba06c48898ef3221a3c1c10b89911d8106c603c843d24b21a8c35f405f817200141998021298e156c1dd805e80df001419990f3001e0934002833321e6003c01094c70ab6017e1f1858c8043001402f9315000a017c0608021065e4b641be83a306a251440ef84e48043017c03781b11e5a42bc765829528a203ec9158dfd024e00844c68a6c8363001402f8267072603040378f2d04be399c96a81b1261a48746fe81271e19097e14b811b1bfa092411e8f231d9618b42ca871b1885087627a8446842f166c1ea910f1b65074e3248647088e15f41eb83df0ba5062e2bd84a8826b14ec040406f83a6017c002837d026a003c96c806f00da427c86882a1042e353410e406f800a017c0e9813525b210fc1be806f099a10b48f492590312022a037c00500be074c09a92d906fa062c2d091e90ba601bc2c18283257a0d44812418b800a017c0e9813525b2003c2e8843b087e149413d86170c96465408e868f08c613f427f840728de062a101c585061504d60e9809d00be0014060805f03a6174409a827b0406185c08e852508761a3c23184fd09fe13e478642038672185c21f85250c96174c87b854d00de160c9758ffd002a444a09ac1d3040601b412f801902690a8683090d10501097e0e9921d0407001402f80c103a600141be843f0542080c2d0824504be172c31042a1800a0df402f82a1048a0b0c31c8f6285870a842d090d70b990a860e9805f256e093c2b8864b04fe519213dc05f0ae1097e12f901684f3))))) (q (q (q (ReplayFast.packedGroup 6 0x4045ad89df152e0da425a41018096093c6938101154504ee1578ada820335e409d8ab680970404581810100960e9c179839b17110e9e08089f7175a2af2025c10116060bcc0808b89074e2ccc5b6836f07020ccc7fa804b16a62af469086bc874f04045b689f71a4e2af21d1c38122a20e721c6c38d16c90bc605882f087430c7459c438d95620a460e5851f0e910406595838d070a0a440cb937702010e6e19791511f8d0e361c282f3071a2a8c1c082b315163fd453b438d870a0a441c68381071e3fd49978ae685230acc5a5404b815e012c9ca900d04960a4403b8130871b065c080438595622eb412b4319896611da179c319157a0bcc18cc393175a0402180d03d067e4cb2025c38d0a224d6c0254261816241d205cc7350daa095405c410783960d9c51a82cd0a3e26e4358410184ae04b45588b7d173e2e841c2810716ca2fe41c18a59056e48045a58b9b02020982083c51f16fa0db418c839b1696041c52c90e70c520c02083c25b020e11ca1cdc2b716f90e161c28b7c825b04b45584385973e0af4595412d96fa2e7c12b851f24022e6c15e8b2b261e29641b582b716960404873860d0045040618c8b6502022bea083c389093603ac0ed812d02ae041a1b2c0eb0712076c0ab849b09de04ac1618363821200a218ac0e3015a14ec04b81c285f3042c7bc429985320c4a080cd4302010bce15e8a84855b094c156824a85e3134c0e242ef812e00a205cc38b0171040612d8100855b169c81b80910b9905a60ac816900510406156810085ab0adc56d42c384ba4cea153c3090d3e33920fac32106c907ce0f981f50e8107967e481e4852f04249d540ed9fee096c1c78025201a4f449ca813d05de151c0764295863a087416692fc84e312bc6fa42619d1a0ea2011c51f0642260435880fb0f8a1f24154873d0ea60884011831284af0ec44f6415d870a33740ae82052181093e4f284ab137d08ee1c79330843b0dc43a44217899244c2101c38b0d56353c9f742018c5e3c720efc2f327dd05c61c585ff0afe1aaa0a0c3b906ae080a092c137092504863608f28821f1ae410e40bb8176265205cc283282a1aaa00dc01b0a59026e03682dc8123042404d406d80da02444f180b9000a24ec15d89ce8173085c04880b90242140c4db817113ba01b408789e282430244092866a821f20eca2240b981220b544f8409180da04840a080050122073405c810e83530da41b38b14821f001429382950d8612f48f8810f1e3226cc26282fa828302440a0930f02422eb454081a186d2053e41d91708283048428b81a102732eb455a412180da2eb454f40f1889e2dc203fc10b0c36111c8c9807f055101b6090806d13de03c449d8455137630043c093b505e214c2078c12100da06a41c78527027203c44db4139824206a44dd81130a2e01b4405828d0a0604945e8852f131a273c3c0878306ea3f2c37e81d703b2453c01a814e824b26ec9da82008243048403681251566258c25e845502a504960368121097a0b049da8e168243149c03681a901220e3c078d02506c61afa048cbad0242281a036c06d137601b40788091127611449da89e8812306a4036838f012226dc81286b904e227c2048c1a900da044c405838f051a140c08585250c364d5418a9427205610c44f486fd139e4f3c25c8dff1b864ee406d8139000501b6092800501220dfc0d481410d72309c9ab83a10b0a17cc0364141824a03c429381df109614040a041dfa906077a0a0c29705f5049604882f903510246092823b035202440a04125847606a417f9485000a03d407881df024a390a11dc6b902835214425406d82e20ce4025806c81e308ec0d4838f204a03c40a089b681e306a411d838f204a03c42818bad140d08ee35c8517047626ec23489f08477093c00281a904ae0dfc30d823a84af1ae4a4280f0849f06a430d93af061e0b0a108c21104a5074e2e386088137026c09840918702074c1d0406d871e02441cd86190b82093c15482a700da43e413080bd04ad0e6e35c888f076a08a419c41078206041c0144395943e0af45204363871e3c3c0b8833918ba0c3a1aac6930d7d0c560858154861f0dfc8a1815f04090be61c78f0f06fe30d48a1815f0672317410242f78216186c9c141d38216186c586810b0c36074a176c60d04ed0b0e161838f0216186c9e582d9825e04c402080f685870e3c12d939c84e330d422189dc8477143c6bb8eaf1af508769ab85f90842012c61385f301220dfc060900d02be0ce410285c10456026412741a9835208744ea898f150e12f49da8c01256a110210ec1a90586140c10e8271127626dc22e89bb00be08ec2578560843b12f40d4821d047706a400282b115024ed4600856d164908765d6896283bf08ec9e241a9842e077c54393b5043a06a4160cc010881077e10b81df09fe140c1608ab3140e30e41598a808583085c5d689ef09c24ed43e389e904023a420efc21705822acc0ef89ba8583085c42589ef09c247bc3e382010e161d2c160421785b20b0c2818217175a2ad409d8a06842f085c4f842c38586212c4dd42c385da0b0a178c4b913d10bb625e909285b311f416ac9bb0a020b0e9da882113d10b0628c81eb03d214b407d8177095e4f5a0b7d0cf03020f7c0b78648835312f425c89d280bf1a3401084350a1a073402f83df07c2) (ReplayFast.packedGroup 6 0xcbc293840884230cbc535420f830a09b426d93b8840b026c7eb809b0317131c16e4179958e009c50740dd99ea298a035c25104a6089c035818b04a200a42ed86b70452446c0bc846701b9075e9fe878283570114a3b418b814a08420b2c3750a06075a05dc18b094901b667a81851f961e0497b8e0709b614a424a4063a57e049201bcb79089e2e32002c2dd017601b41978d4306f600147e2834f098e05b40318fd7037e028c0d54005806e01b40cb8053000a02ec4479389290a059493f89b30fbe09fc25c93b5134905964a7839f276a505a01bc0bb006e01b2073cd4302ca4dec07080e7040a14ec04b81ba841304940f440058176014c002806c80c7131c0b680628097028c1774005865e001401b804b280e4f1425c816d05e22a9a01bc52700563c4a00ac01503850016002820912c62a0428b9389140e4efc257888f006e2ad2104c96315660f6c9c481fd8a06281a05dc2dd0456093c28c806d0176082413581fd052a0994600816d0e9a0e5c18b82ad041615d40578cd5041e406c2fa85c106b10ab61df8afe852b07f4029851918020abc1df8b2e849f08ac0298209049d09de25c8a44849f01b401593bb098e065c5c088e5148e09dc127827f86f214646e193b90a5a407409242778a3200144cf8499163909be05b83fc8457014c54f83af04d6501c03682b512d2131c9e284b9020a2ab2104cbeb00d9080e28085031419067619880af041633540fd82ac817702ec0298c35040608ac5bd826f14c206744fa836b0a32082425784b9173205b4058832126661f8a137c05304560adc5bd422b80a6080c05d8c3504d608ac15b826f095e12e40368105172509c6057817727b509be10483af14d108ae11584af00da093e25c8b71020b117429283d70162109c1e38135086a0414222422b8a4e1b241ec806c8407014c1018ab9056e2a82101c05304d62a7c15b83af158102ee16e80050175014e0298b3683b3071c9e041ab8a760c5416140538136080c197837b03561404543851900a605b40ec8fc5069e0c0c18382dd042619646a184c7062a06fc90f81770bd21a540f441d9865e05b41bd8fc505ba0d3c2638063849e3f5a029c265013606ac101806316162a1c197837b04560764257898f006f05b41978d010cb2406c243858f00a630c401b83c883b30ddc28c81cb0a0214b43c186fd0f6a30240ec869b059609bc36a422ba71228c2031c09b0356080c54385190a02065c9c48063161e287444c897d06f2115429787810f063f2c37e8791024a07aa031cb4d00c6263a101c1ab075e2cf2092c061024a075a0d5c09b03560cbc10182dd21de05dc9024203951a00ac5449397040627fa0d5c09b035608ac13884b109722d449da8b4684e300ac13b84b1272e127c519422b951a12c40158a888357026c1158a8703562d440a184ff0a063f7451c41ab813609c49cb81aa84e32cf428c809b0a5a1e243a99397028609c2115c09b045614641358beb1472140c2c9427789622cfa138c027146509b60c2849484d700ac04d422b80562a3210eca4d05662882101c4b105e9004e25c801283ef029409940418082438a0cac2e705d207fc0a3825304e20712072c4c701c90606166917d2419041e008800d032902e678283f51df101c67828f1b07fe3ba200ec0b901f2007408380b900e206045d68a7683030cb40fb82cf030107de196888506a23f1a0c0cd4f0cd212dc62980ad05a20264250822b267104b657682d51605041e08380f90171041e36380b9297e007205cc071168201c46938ab080ff16942234071803a01c41c5825705fa007403894bf003a01c42fe80b900fe0b1a05cc0b915da01c400e85fd0172021c12a92cd261e041c1b5838c8173007403880818bfa143405c821b0cca0202083ca09020e28fa05cc50d0cbe086a040c1f703023b0a038c12d04ae01c419783a280e300741c5812d04ae020412d838f1fea042c1f8926d00e204c2040c12d04d6095c13b8081160600749878d2114ee007428f826d146a2ce410e8255010f14341014081825a095c1358277003a4c3c690808114ca2af45b683710a3e0b3418e808681030074096825704d609dc8148bef03fe0d4c19980e901c64c3c690801d010228d45458b3907420dc428f82cd010f021c35840819a4200740408a09152e4d941b882cd063a021e3e1850d017102069c087c30f8a1cd436c850d015e00741c586ab0cb209fc16e80870a7613cc0e18081095e0ef45af427f859a0c7417593610d0d09de00e930f0bfe09fc13b8b031696348453b826d8a3e4e043e2873d04d909de19980af055909b650b829515cd09ae12b93a315f5043e058813280971ae46a6401d803a043c447804a84d31134098410f821e2df2127c0af2509043e00e8385272e296424f8ab08207186c13b401d96562d9400e804b0c46040c1c986b90702030496e92d9062e3ef46908113021e2b6a111c0b101464652087c2cd22fe1f0c39d8a770626147c1118f150d69040e5be84ab1561040608193ca803b012c08083810d72043c28686a70cb22d9412b824f003a1ccc7e591b31561093e6938a08820304041278b2113a228a458b94450e9a137442f424f96ca04046d18337124204046d18337049e34841b782cd0e820eaa127c26b04da09a471a8ed712b23a9a080c101162e2c842558a848203)) (q (ReplayFast.packedGroup 6 0x12ac0048b668017002c15e84af096212e459281051651002e005850314b60af4512400b818a146429687890ea6002ca22800900722c62005c0c50a3214b43c487530f061bf49dc8dc3032e0af4a22800a818b2acc15e8a8080c3131c082400b80c200241ca889f1f7252dc01a813702a20314005412598421272080c52705f626ca06ec31d0631035e18e818080db28941578a3080d70c7416684d480730af45b3403782da0bc2018c45112c5009e35f92d880370abc54f400981362fac0048503004e281a004c2d70012001425882d70012001428a801a804f0b5c004806d00090026004809b004e2fac01881a113f900c641e80278012026c9bb8a9e804712e429640098202068404d8beb001200c40808023075e28aa011c0f91a9e18ec0114009806e035c080836b0a06002401882d701362fac0e58197007201ac01383ad042a07cc10284af04fd009e16b8027013501ae00480310202035c01b803906d6056a01cc36b0a06072c16b809b032e01ac01c83ad03e63f2c13f8fb7095e09c201cc1f5173900de06b810106d6140c16b809b17d614640cb80dd02f204940b083170072526c11484af0e9a081401b417982020dac004815b813605b43348d4f05ea12bc81c8487062e088c3d440dd81ae04041b58503001200c428c82d70136065c057806b0f52058401c80dd02b505860368b3081af04041b5800905ae026c5f58197098e00ac0bc81c102c2009e2818519032e009c3a6874f1f961bf47db81eb1f7252dc030813701b6035c0a886f3122212420e0c09b06d602bc19087a882f300c4004809b098e040428c8beb005605e47db817705ee02bc9ed417986d63f2c3a6824e8203040400482f7006103763d987bb1f961b6c06e410181362fac9bb8a4701364ddc0bc806d16f501ae05783310d1a0e1c07c8d4f180a18ec31f85f90ce60d3c080806a82f3026c0049377066202bc58e851902da131c01581c102ee2e040f48fcb075905861028214824b09b46ee851905ae026c0b68197024a14b425790390cb2058434c820504221eca0b0ce07166104961368ddd0f021e0c7e586fd1f6e09dc5684031841e049401882d701362fac0cb81791bba0584135874d0e9e3f2c37e8227057a33d45304227857a08540fa8ba482c3083c16b809b17d605e46ee812500624ddc28c819704da2b441288161044e3edc257820504ee381c51342778a3200dc1df426b857a009c50c42278a320584296850300da289a107c12501362fac9bb8295041e140c0bc82ad1c0e2dea107c06d149105e629382770135049601882d701362fac9bb8197098e00ac0928ddd02f2083c15e8205143208562808519075a084601b87a6840b026c0b686fd0e061d3c3de949b15860c5c102420f857a2c1a0bccddd0a3209b41288fb715a2058456785190a5e05dc22781790e9a1d3c37e8037042105863c4875302f1049604d8beb26ee00ac58e8b8106ee0b3c3d987bb0db60b5c04d9377042a14647e58197148e03760f480379f96072c0f581f3024900c616b809b00122fac9bb851902da149c19880af006209dc1658ddd006e058406e86b3095e07040bb83d31f6d037628c820f0e9a3f2c7db80dd02ee140c69181c0841f0af413541618f12089c3a98177057a070413584af0a02058201bc519032e09b41288fb702ee0704257852d0f121d4c01b8039041d0b2e10a8519052a0ab429684af038205dc16582cf23521eca167c5b116fd0b2e7038b86855b1e043c182271f961ed415685b119ea2e12156c185170d0a560368b1e84ef4ddc88b403181360024057833117d614640b684c7005607040bb80311bba3edc7e5874d04a20af41df826b804e29a2128cfcb0e9a3774127c3bf006f009c5154031813600249bb8beb0056089c263851902da08542978b1d006e0ddc018901b090e041482140318cb21a6401887b2806f131c0828036844f146481740098012089c115c5192735089e04d83310a3205b411581e8837707140dd84af292d083e1078a2682c30da428c852d1b9a1e220adc67f0d31018e877898100c64cda091c125229d00e628c852d0f06072c1bc8d1f04fd002604d803900120e1c0b68d4f0cd24b1c1849459061606e41a782cf090e4624023815a8007453c0018c6e801330d400482270072026c16e8d43024612e412889ac8247026c0b68123044e00244cf832f095e40e432c824f12c6531480a8e36801330d404d816d044e12bc09180390a4e093c004851904d60dec19781612072196413b82510aa20bec9de42778136140471b8d010f761d2c297845104a22942135c09b0a4e0b746a182510d8603d429582768013093c04d816d044e12bc0918039153e0dec19781612072196425c82510011093e11381230072093c135426d8a02140c515426b813612e416e8b1b1a86094604f80f519d9089e1138123049e267a113cc350246089c127d377013508ae16e81772405089e1138519163a4efc523422794fa340c5014123986a048c4ba421181162942102c6592071048e09183c50409048e1c9852701ea048c3618e42840b0aec50741239a6a2a0201cc09b05ba00ac61a8227095e026c102832f062e084428c816d037a05dc114899f042a026c0b681bd02ee149c36180f51bfa00e472180fb02465252114cddd0fc5084604d82110409089e16e809b040a) (q (ReplayFast.packedGroup 6 0x4ef49df8e1727821bec7e587c1095e03649c483810d721434353938b01ea2d1432f866501be308c25887cd02de2be202dc519135a04049de4049804600c428c850309724f0a018c0032712294401885010d2600bc011851900064e2400480490f061ed4805805e809314bc228894e8063000c9c48a51006200bc001938900b601dc4aa8551009101de4eb800280b7000c9c48a1b006200bc02d845100064e2401184b90a620bfc3c08fcb0f82284202dc0032712251a029d4a71d5900c6001802f00464e240048031020e294c4a6836f236e08ec5174031800600bc01184b9271200c44a9804988a2054a018c4b9089e0b02017c0230a32000c017850300620ccc05793a300922d3a018c023005e140c28c803100a601dc3838fef0f761b6c6ff80d3179a04ba029c05300122d72018c053004600bc1ba8003006214640e5800915c6016c04a807d1d71025635c8af680b7014c0188003001207fc02d8b9480a7014c017407786ea1bf43da8dff04ea1a6a029c0230a06146425c852d0f021e0c7e586fd03c237fa017c003005e02bc199805306de01dc32e938f0f721cdc36c80da80ef00c4001802f25b21ae49c48a5c80b70e0435c8218805f00bc001405380064e240048a3c8093034c07d8dff0df61bf47e5878303ce14b40bb90688063000c2938031004e00c405780030666008c9c480090702143485a807718360254024850306ea03840dd84af028e0372024c0491482298402d8a368093012402982b3145d0256263845d038a1f5424040538566031451940498566014a018c003005e2bc42818820805f4e2450a40238062134c04a80030012008c19985cb016a094c60d842e8047008c017811900064e24101804901a2402c3dd86db2782255a068c02f15690126017811900064e242218a0c805f00c42698095000600241c086b90a1a1a9c9c5865f01be16fc53a833301a202d42d9802f04a500c6553800900064e24011804900620534101810312d211440a4414d8006275c04a4103a016040c3dd40318046000c9c4803113f613444ab414992d21344506410380064e24101874b0a2e00c4297404994022a440a4895c8047000c0048049004602c42698f790266040c199814d14dd008e024800900462a440a8c4431559008e25c80032712012410180090a2e14b43c187b500462a4a024c003012a4e2435c92d902a212bc25c804914e505460fe93c4812b0254001938902a2282c0ec896682a302540a885170466258a0a8c0032712025415f894482931144268409580064e24004852714ea4b64199809509a614cc0b586bf06c20e04286838f029201da04aca75015e000c19993890012149c1b0838f09ea01dc60d8aa7031602520a6c44314f101de05782530496169c81b80771b3604aa0a4c7d525c21aaa08cc0091525041e51d8b61132e2a4428c823280bf290c4a58a3b1402114402f4015802a0712081c0b1002a34da024c0b11ef204cc06380f7009201340de9131020d038628185190376070c0a381771e7a059206ec51903ae14b206dc31d059a0652036d03b17e1002e9da82dc800701b4001800b097206c416e406d80162a7a001c0090016000c7de93bb153e2d645c085190825017e28c84688017002400580db00da14640058003001206a458a83270fc605dc16e84c708ba017c27540db962a2044597406d9502002e16e80030012002c036851901b60d0463290df01ba0aec408899881bb0da45b483271ce21f8a06dc2dd01b6000a036c06d01b7059c2638c6503ba013407081e30a760e92036c2bb12c5006e28a84b10975002e7de8003800603ec00d806d00162a7c28180dd01b62c7206ed41b0df5036e9d8899e8017036c03685030036146400540db80362a7a06bc4d3038501b600d8a4680b7072c0c280d6807303ec11581ea803720f400d4023a0162ad200dc00301f6002400d80230a3207ac7e5874d00722892011c0231289006e00180fb140e146400d403986d20aec1cb83271295006e0f58fcb0e9a0024085801b288a287a00dc2af288a014a001c01b163a000c00d803901ea2a7c28c899f01b24ef47158565023202d45754039948e006e00d8039078a0aec5404039800600e400484ab133100e600189628037006c15d8a2480470aec4fe401b929e000e0018517153e291c281800b82862dec263810518022dc43c080228007000c005801b09a6041403685030072155c15784b1165100e60298d791691006e269810500122a1c1578a7b1af22a0a005c003003601b4281800b0aae0abca56403589722d72005c51900a6002c5a2401b80062a1c00d8a8080270ebc52e400380063de4081861b05b2111c00b84350b6636c2005c3270025000e0058b7f006a00e4005811301ba000c2578503167a47bc078810501b5000e281805b00062c2206ec21d1459000e28c85030a5a016c001406fa3f601bc8c8403580162dfc01a80dd0072002c58e8503051a146408980030a5e03c49da80db89622dea001c7811f96453c3c186fd0a060dd40b28dff01b6000a01ac00b0072037428185190a5a1e0c37e8781051a044c004803502922c4201ac7830dfa1e047e58503051a044c1ba81651bfe00d48a78003826e000a0a4c371093a372c0a6814900073f2c0e581f3000503760058a46818b1fc439f80dc80732a7c005c0c50016) (ReplayFast.packedGroup 6 0x19ec75a405b8b160d349898eab0a420fdc02d81848077100c0334019826e00ec10f801880cf1d5480881c28033019c1168019025a3bb200cc59900ce07c400c870f1fa6124411280c3051a044486982888033019c116856f0b3207c48388ccb252e099c10487790eee11fc7e980c3044a45a401480ef051a0064715420983860fdc1048ee9091e3bc2104d0df0b160d3477c869f1dfd04b6096870f19964a5c792918d1c7d04b62cc806703e23f4c248822522d2030c14681111cc5031e0638a988007000c096413b800604ea00ec0030039081600182568407000c1ad41fd80060c320f9c00313e5066e001819a83df000c69041eb8006373a0f4c00328c5079e001945683c7000c6d141e1800627420efc0030fc9076e001899283b3000c54541d780062d520e9c0031741072e0018a66838f000c4d041c5800626ba0e1c00309810706001845a837f000c5cd41bb800628220d8c003156106a60018a968343000c551419d800625920cac003171506160018b748307000c58b418180062d920bec003133505e600189de82df000c5b5416d80062d6a0b5c00316dd059e00189f882cb000c4c3416380062cd20b0c0031509056e0018b2a82af000c5904153800627220a8c0031601053e0018ae6829b000c56d414980062b320a1c00314ed04d60018b04824b000c514411d8006292a08cc00314b1043e0018a3e820f000c4a841058006285a081c00315f504060018b0281e3000c4bc40e3800624fa070c0031369037e0018b4a81bb000c51a40db80062e7a06ac003157d03460018b90818f031c5d689e0818f000c9818b6c818b02ec30b9132816f147c18f817b096a417419f83108137031c0949436812b000c5c5809b012a130c5c340ad8c92191c21981d2812b2a9404a92e913cd026e00185411715025600193031715023e3478691011d02462c181ee809f013c71a408787060cc47f0829d03061704168811c810310e424b407d800601ac5258b5b003a2e0c0019265171501de051806c80d701ac9818077000635e452f9425174501de001819716d6236c5b78a3f0a364d343e187c70dfa1c2c54b83790a0a08244c0406d815a04ca035c003264e0072031c2490669002e00583b705b9002e7de82dd099a059c22e800b21d9016e0018b5f09562aa2024c0031b0d00e60018aec803f007c04a403580062df2018c00301a9009618e87288043000c6b940058536000e04d8003000a099200dc02105b900460df81c3012e0452002c00505f20042009c01f00690046002801125123de2008c00300360044549819d14e9004600280110a32004c2818f79021e03ec06981eb223a1272008c27b00060014011803100220254557401b800a02c400d8519007204c200dc005000602c4009801b0266034c07480e3004a01dc018809504f62a52012c503038e127200dc0250026140c00d806300b60ebc54d401b804a001400980610a0601241b88503284a006c55d40258006510400180050162004c281802504de050c0308a9480c7016c5474025800a004c281802500c201260a18aa0804b004c1b8814e800b004c00185270092021c002806b06fa4ddc27d8f6b0baa0e3c12d8503028601b429f8025053e2a9c03191e7095e37e42b08b8e80db2aac8408b6080d70124043801300d60244281849f01e245da002c0870026140c0a18005154e140c5ae93450f86260437e80fb024901ae009883d16ed018e28b850300d901260248087000601aca2080130a06065c0a1800500fa2a445b188d306f2018a03ec1510886260457b80fb169d01ae043806b0026140c0a1800500fa02045ab83af16c5020624f93ff16f101f654e83af155901ae04380130006140c0a1800500d60204571406b80060244281814306e201f4257814f00d22dcc286808108ba086c035856102fa0d7421e4091907a2a72043c4b905ea004a03ec5030a2e14b43c087890f7e1d4ca229337153d004e0018365002501de05b8d4c806b0cc40b4828a8027000c01a8a15015e004c523833325b24d7405b8a5d088628f2009c081002501ae2fe80868093186c0858b4f270500d601a800306fa012427780eb03b6058c095815700bf008c1b1404980be110c02480350a4e1afc96c8a1a80bf012401a85270d7e4b64060832f142501260018035261e017c9a280010f8a1f1c39e870b141631bc02480fb059a0c74189822107e228dc886828880bf017c03e806b00ed01f6001809100bf000c01a8ff7071e017c03e831723ce08849a282cd262101ae0018035261e0df45189381059a0c7403587c5265a05dc50a86d914ae0ccc057902904c20d440ba8a51295613d46d0868881234c3c048409588ca04d2048ca3d033a285203ec00326ee4c3c51e40778006017e9878a06806b000c8188a47006a12ac50340498092290202dc14300090126900802b14c100d60098a07147a48040158a568063043c04880ac805f0d5c0ef400585ae0012011c0e30585002e28783c0801314942894003801200bc5408003001626142288b2480070024001938915021464011914c805f000c0049389004600bc269810502862ca2017c009164a002400193891042008e2818a248013002400580228013008c28c8009005e00c402489a527824efc38187bd00be016c7f7803480bf01a401780490062008c28c8003134a)))) (q (q (ReplayFast.packedGroup 6 0x407c09641179e0618d406d4107803a0e2c07f86690525040600e817f071603fc9d3829281ff007499185e90bfe03fc0808117020e046c04d801d25f6478c03f868d003a148c0bf906523c611b405480fd029e10dc2dd8ee71dee0fa4781414f815216ec08ec2011e05046e00e811704fa4db41c5868d0262042c02f8391079903e60c680f8822f00740bf81930d1a05fc00e92fb0a4603f42ff869f00dd01fe8e4807f0b9901be2f480ff0912045c279805f00dd025e04b90b2822f11842444107a70a0072037c1a300dd040600e92fb01b503f61c5801d23c646540a883c881df05fc28480e0817302e407740f99bda0fd477040f1864651c2031c06302a5038e21484070151038601881c481bb188c00040d98226004a068c6930001033e3198f2281530ec4068407d89ae1dfc769406380720c940a740498cee350201bc18327e60782016d3890022004e0098031005a06ec08784ab059a0c7499b8981023a1f1407e873d01ba0c4c1c7933104420dbc8f38100805b00b40d84025863a0b343df8739004a1d04357831303b209549c9402d9302004c07e80df002600b400080310302004c3118021071e4202016c031005740547f781808027077c083819d00560b5c009850506f24cdc5d680368027004c016802b8056004c0ce810702fa349c071817d033a065c02493ff01c1012606c8004805b03e40704013802600ae0ce81c7093e041a009c19d020e00b4009804901c22eb428f933f1302038c16e87c50e7a00ac1b882cd063a0a641484049820e0674009862306a9004e0ef80010a0a0de45d692ef002500b60ce810703be076c1c7802d000214141bc8bad2662004e600933713021bec00987c6805b188c083819d0d7e076c1c78bad2102038c16e802b805605f200cc36d06ee055a000c07d040a040c07880cf00fa036c08b81131f7a0b7400080190fea510c01685fd0716186c163825b046e081c154402d866605ba00cc5fd07160934143828504ba0834121853b05b6376a000c2dd091a0ccc08983311f7a03d4024811b0c3600b4a3281b9035a06cc05480b500c6090c11e8e391c5e38b471d8e330032000208bc0f1019e036c9ae81168237044c0ba4117822601dc7de816d071617f408d8e35009e0a1c08b909f1cad046e08982dd00ee3ef40b681a119561fd48688e57023637ac0d294368343044c30d82c704f2083485e82a91cae08e41ee416d822603d40ba8e3481e3033c08980f102da07f40b5416d832a12ac06a40f181aa04d403e81670666033c28f86b10f8e1c2c078909503ad03c61c793ed1e1e05ac84081ca819f074c03e80db019e036600e80e3003a275c07840cf803a01f4071801d038e3ef4083849f033901f65d681f1003a06740f881e5175a036c0d080d902da0ad403e8031035101f62fe838b019e07fc03e81ba819f17f4163828501ba034c067416d8bfa0e2c018811d02da07241b8814b059a01f40ff8283050a0954069870080fb0b3418d837105ca500c03e40d98062082416681f502ae04741b781c901b2052c0e741f5857605820d0c1f502c20aec0d0420982da0aec0c141f58a22086c32c81a1272a00c40a381a904c63fa42e2417582ea056a0f8cbad01a907965d680d501b651045d680db03ce0bfc0f241e7803a07120f2c161056207620eac65d1da611ec76d41d1870245b20e7c07d068607520e1c2490ba906f67838efb07ea37da088c6290221062631e86be830f053c1948152830b042c097417f8a120072061c1e901850116022813282eb071406c811882df00d415a80de82830e0c1428141050105a607c833b054d0596284817082b305fc0bd8aae82a3162c149412d949a04b453040db9566036c09bcbad040904b6096820501b74c0c06d412d832e12341c9818f02fe0c7c0968a0b186a0cdc3398e9a825b0c7c1804125832a0adc0eb41238d7e319a08ac2b30291044631a8faa820b058c00e81648203040413d8a268203407c09240e582520052061c14718fd030680a8fe480fb052c37f807c8147200461781c4810f073c27884f703a200a429d8079094901f6166814b288d01de19081e70062071a033c01d0d91016e01c8149057a040202bc6730d863a8a01bc7c30f8e260437e80138e16048a008c05700220d9403e806700b600dc03b8cd5144607ec2d385cd010e04c414b801300bd01de1b2801100ae030a01bc05b006d01b68c891a323f5019e057805709de030c008c05b0046004402d8023031214ec05180e480af008c02b8067031214ec0c3807680cf008c02b805b0021015e089805b07260df41ce83510ce6007406086bf0c46019c1a7836500460c74088813101f6042403680570286004c0d44057863a147c02b816f03ca1ac202bc01302d2054409a80570209044600e80af0096054409a8105029e056402bcd6706f24c2c02b406784ce3d5416487310ee207041f381751e9a10041ff83e91c123d6c8dd8f4e80b700741b28067065e0ccc02d40ef9c2238841f48e1880cf0d94033807d0662030e0a88105028607d401c40b18d86192a033c067031206b40c3806c80cf019c01184c7037a02c41f081148163131c2b440678a4a008c0588097015e012c8ab81b908ca4e3427584a705a60f7c338405b820a050c09a93ff029d0046263801080770d1c8bd401985ba006401d8ea900b6) (q (ReplayFast.packedGroup 6 0x1a60348f6d1c1a029c7b0406980d202a404c8f8480d338540478e1c802b160c00382490b0200fc756823f0afa17242b381b7002a081401d8ccb0e2e1d7404b84d7091a0f0c01d8ccb0e1e41cc7068f61010a02aa01dc0891ee1005623a85c900d200540038cb6802b172400a8249026225b401d408d8332023204bc5810afe0c1416e40899f12026471040078b8e036c04b8007006a0af40074007812e029400385c90b0215f431a80b30212027c10280af0262022421f82a3099602743178e26813f16dc077828f057a2d6414b809f0566291c59e8c5f030902ce31a80070b0616042be857f04ce3ac4792844b1dd1025e05280070b0616042be857f0b8e025c18281b10166046405c81eb06fa00b4141820527e606041968f1e817340545f240b3852e0c3a04bc0a5000e1a4c2e485830b0215f42e380b9076204640df809706fe0134059820509ae05640c781e91d4102e600380a50d2617242c0857d0afe171c1d88097040a135c9f98181090e0cb40fd80c2812f00b4057809703d21edc04440a58b9203b401dc5810afe0b7418281c4800f1724076857f000e00ec0e28191136500ee05d80070b9201a42c0857d052e029410292d9015e0ccc09981311346039429b803b01710296003857f032204e2020c5230b8e152c2a480a50482010407b80c90196112431090bf0549001e2e480ed000e071405dc01d03a5001e2e480ed000e267c4d9850902e20af44c240078afa15fc2e38635017602540038293163a0d141a482b3167a042c13482a481770af40848007024102e631a8089817202240518e1081733d9c0748e1881570f542cf8e0101323d0204fc50b02b9026e04d8f8b1c4602647ba409d81d202e47be403f9d5a2e9c01f8e0c8137026c7b480a31c25026e074811a81233e5c7c4879b1d3d007e00f80911dce022477b409181c60274770405580aa00e2043c0df055e003a03ccbad03c101b60d48bad02f1008631181c5040600840cb82b900da076202fc17b03610166069814704160502027c17b01a9013607584de803f3bcc77180911e05005603c803a801f043c01a4009801203c419d80151da1002605f81130316002c0278059003e03e400785230ce608d40438009087616a4309850700bd007e02c804f0016062c05f8673021a007c0269464803f02ac00f809e809b19cc1eb85210aba085c05d804d0a75016600580bf009e062c07e8672809f002c0c580bf09c643b416e401580b20814070801500164c0408f8e570136515200ac18b12da005402740e1823e26047ff4059832e03c4093819728aa047c02c8e56817f038419d80e1040a00f409480bf1bd504b67688127824e37aa094c0e101e102fe08980bf01c30ec4005c11301c2002c009411d9eee3e3404c8e248237386c0448e22822f424478440f9822615e407c410f8212043c08b832106da0e4c1cb80e10e9e349408c865b04b2082c008833a822f0c841b681810cba0e5ca1282ab0e9e046427f873507124c24131410f82120e4c0e98007038a03740104109821e0424102410fa606056a084cbad1501041e9c482048203078c76f40ff83d24faa035c205099601aa07ec58720c903e6577897105722b52079c3e70381024e1f380928153101405440ef897e02a2076c453015103a620080a881c70ffc0544085810a02a205cc40b015102ce25980a8814f0fe405440a387ea02a204ec3f3015102661f780a881230fb4054408f87d602a2044c3e90151020620680a880ff17a405140738c7a0a82020c129008101c62d3809080df03bc5e2406d839a03b2032c37300c9017e04781ec80ab04ec0a4405182f60b8426c841a808f066c0e240458d8e1b0c021c62301a100960f7804306f214145d681a9201600943d940438376349c087403d811202a201dc5a501020f92014c0a5013200a2017c19f0aaa3a72003c00701d207dc00380e9007600bc00e934f26da03cc109803c807700bc18b8007003a03a49a7936d013a03ca017c00701d200bc0218132805f001c074802f008e04ca017c01d0716001c07492fb26da4d3c0228285007605fc02a80a7005e0cf40d5869f032501160748044805f02a42ea802e807b00f40288168807b05cc02a402f9d9a3b441ff8ed4800f00bc097805f003a00bc1a580fd0a464db497d817f0d1a41949c28133007a1a7c036813f027a13f421e843b000e01c406d806f023901c621181c2800f04cc089826700e238d47668ed11d9e3b64317800680e341940da81090a4601c4305915880e3314c162406f8c6e01ca036c01d270a00f434f85ff02fe03f429192fb0d1a01ba01ec01d005e04cc0bf906525f60a14036803d048e1752036c133084600f606d803d00973c1431b8f1a807b18cc08b402f803a148c305801d02fe00bc8328109046204a41c580ff052603f4346803d08d610f201ec0a9003a05fc1c5902305264bec089826701c602e40b891c924ee169c07c81bd1be213a4760402f820200741c580ff0526008c0bf9065026201c401e9305012e012c05781af005e01b40a24071803a040407f80fd0a464db499192fb020e01fc305820501521754038407f820e08140988101003a05fc1c580ff204603f49b6932325f602cc054807f00e3046c08b807080ff007497d817f02e201fa08dc5b700e218cc08d8e7507fe39ca08dc0c70296) (ReplayFast.packedGroup 6 0x19c76f4017801a004c2d380010b9e07ec02d400d802e003400080130b4e01c48f28ce900b5005e0008002801b0cf4003c013089a00042d3800d000e173400481c5047e005c88f9036802f01ec017400d801600240e28013005a11342d3940b225604ac00b800d0849001600f80048027000400481c503ce004c00c801b01be00741bf8103048a013400080db0566056a00ec1030036004c00c8021065a04640158025003900ae00481e70055008608c802101bd00ae09a800903ce0354196833302d601440b340218002036c010811505660cb419980368043000406d800903ce041415981d6803700c400cc0130012071400d8103048a00645f7934a8033000406d800903ce00640828021057a0252010c00903ce006406a8103002648ec199816b02ce014408c801f0bcd006608180130042007c18b801903c24b64005401982c200642f3936b023201440c1401982c2006433a81568043006c00080db0bd63ca400fc0010012079c35f401b8afa000400481e700360d7c30185e12722002a00dc0010012079ca24800a802b000400481c500ce0402009c00b0023000400481e7254900060058623000200240e28011005a0b740d8801306f63f14197834f01ce046460487c30e0e4dfc637860d01f63abc16c4013836200443118001002600ac08c4013a712002a008c1370361002e005801102a6004c0a180330071002e022800a801f00240f3860703d23d72005c0110016149400a80db001e006a00ac015001f099c0074015806a0af401d4011801207140088015003e036c01a82bd00c2008200fc009038a004400f80150a4a00240f386c3038a004400dc01b0063021c01a402182c2127c1db8118803700240e281e70c3602b49aa40158012079c36181c5002219cc00a86231f5e006c00fc009038a0bdc02a401b832e00240e280af1c52006c074808101463e0c7d88f930f6e00348d5401b81e649f40494015801207140f386730022181c0f48f26802700240e281e7012a0354009816b002a000425a816700220af408240138012079c04a80d50026127c08c40138012079c00086230d8a0004311800903ce0714009816717f203fa009c0010012079c06a81c5012a013c05b90db024a0884176400b8012079c0f9818f00ad002606c80092712002c004811305ba450c9b8850f239e450c08981f9206625b404586148017081461a832300da004c00482dd0a4a450c06683e1001603142de807512d9002e004850f239e051c00982dd07c2188c000803f095e11e426281a7003e1be42db87ad0cba1a0a004c009001600c419b40098012008406c811300ee012401e80a1003610d49f880bd272900f6089800b040a01dc03e802102260364287800b007a14942dc403d822601dc01080d9001600c400984af006a06040878267008618540e981d503b90086089800b006201dc010833d02590086089800b0062081403b8041007a0082020c00b0062004c31185cb28ca01044ac80d10162004a020c33704a5008619b8dea8027044c02386c70d7e0084009403f85ba00fc9c484c5010900fe9c481130082014c0238083007e081401e943f07ae14941bf815f26262fd40c4815480a701040419389040a00f4a1f85cb175a050a020c107007a133c9b9403fa72a14441bf80210d4e1a4c089853901ba011a010d389007e081435d86b901b62eb40898020807f1aec35c80db057e00ee03c8160805f02d406b401d805a081200ac36706e60652003c00700764142003c583000e3ab401d80150afa15fc2e380471f4e3eb47ab801d04e600fc0f18011005e058a01fd0f1000900ee2be80071e0a005400385830afa15fc2e3805d1d5a022401d86c108320594020806f01ea014c01f8ed080a72d64768832b00d5010602981088077023c2be85c70afe001c0448583002a06441be837b00d20104029803b00fe2cbc32e8116807701042e3857d0b0600542e48007011215fc0c8808f06f601a4756803b030a01ca020c5c70afa160c00a85c9000e02242bf8191011e0dec034837d06fe3ab401d80f50082447c039c0730c520232047c57d002a171c044857f05261b0401d854b0a920e7485f8235022102367d482df1ea502262bf857d0111017602e857d0afe171c044c6bf03a21b1a034c6c10f4608ba01dc03b002a001c768405d8b0215fc3fc403b8b8e15fc2be8583000e0054756803b018e00fe16f8f08807701bc3288fc70d8100be2e380db002a160c2bf85eb0cba060c80d81e30d7e43c200ac23f0492001c2c185810afa1724756803f011200ec665870f20e6017403485c90b02001c124823f0b063ab40178015011215fc04d803f0afa00ec665870f20e6017438b875d0132097c743405d9c1a3d047b0805d015612346ad811c811300bc00a8583000e3ab412485810afe43d40448e0d1eea3a140468e9c811300bc1e58015095e160c0038ead0afa15fc2e4854900d202247d28091011a3a22044c0070b0609242c0803f1d5a159c68a4085807a0812034c02f002a160c00382491d5a15f42bf8e211c46378413982e3196500be2c180070492160401f8ead047e15f42e4854d0ace00bc0348d151c4101a601780a91e8a3e5c665870f1fa636cc7cc8ffd1f3500be0348f6d1ee238347a08ccb04e61c3c38b8fd30dca36cc7b9843f1cd24b147bb8793005d))) (q (ReplayFast.packedGroup 3 0x406d800903ce07a4303804a801b002c0838205000200240f3800b1e2604640058009005a079c006816302c24ffc0c1400d801a00240d481e702d6046400080c101b5003608c800b000e000406d8009038a0b3418e800d0a0a17ac32e806503fe004c057833304a5004e08c93ff0285003600481e7026a002c006838f00020ccc1b0400d8016002400081e7004e037c0168001022a036a003c0070026003411f8010800f004c006823f000e0052007c05f1d290036000800903ce1afc00985a7000e0034000807120924794007833906f64b7496b400f800243c48618187001d0036003800100120714006801700c6) (q (ReplayFast.packedGroup 2 0x400481c500ce003400080db0232005400980070012079c0678125000630dc02c8c7e801b000400481e7002e048c0088399001e003200bc01702ee005400080db029a21140a14017802e004c1c1800700120714105846f065a46b401440178026002401181c4802b002c004838f03ce00040914013800e) (ReplayFast.packedGroup 0 0x1d8800b000600040024003802600240e28d25001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35443 : (runProg 6 (evenMask 217) (s35443,get4 s35443 0) p35443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h27 h38 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),(R Z5060 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨(R Z2781 u102 102),(R Z6810 u104 104),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z139,(R Z4270 u20 20),Z139,Z139⟩,⟨(R Z1142 u88 88),(R (R (R Z5213 u38 38) u79 79) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2183 106),(R Z6230 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3072 60),Z7245,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4598 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1353,(R Z5403 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2332 45),Z6410,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u27 Z524 27),Z4802,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u93 Z1530 93),(R (R Z5723 u38 38) u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),(R Z6596 u59 59),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,(R Z7753 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z5091,Z936,Z936⟩,⟨Z1860,(R Z6096 u59 59),Z1860,Z1860⟩,⟨(R Z2835 u127 127),(R Z6858 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z177,Z4318,Z177,Z177⟩,⟨Z1192,(R Z5262 u79 79),Z1192,Z1192⟩,⟨Z2235,(R Z6288 u59 59),Z2235,Z2235⟩,⟨Z3196,Z7378,Z3196,Z3196⟩⟩,⟨⟨(R u24 Z365 24),Z4696,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5459,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2409 109),(R Z6442 u59 59),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R (R (R Z7477 u16 16) u59 59) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z579,Z4854,Z579,Z579⟩,⟨(R Z1655 u80 80),(R (R Z5809 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3824,(R (R Z7807 u64 64) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4170,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5123,Z1025,Z1025⟩,⟨(R u103 Z2023 103),Z6144,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2887 u104 104),(R (R (R Z6944 u16 16) u59 59) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z193,Z4402,Z193,Z193⟩,⟨(R u24 Z1221 24),(R Z5308 u79 79),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2264 u42 42),(R (R Z6328 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4747,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5537,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6532 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3589,(R Z7589 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z615,(R Z4939 u20 20),Z615,Z615⟩,⟨(R Z1736 u42 42),Z5990,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R Z6672 u64 64),Z2661,Z2661⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4218 u38 38) u79 79) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5179,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6190,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2979,(R (R Z7078 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z275,Z4454,Z275,Z275⟩,⟨Z1323,(R Z5341 u20 20),Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7444 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z495 106),(R Z4774 u79 79),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1498 93),Z5613,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),(R Z6564 u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R Z7733 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z721 u80 80),Z4987,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6022 u59 59),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2714 113),(R Z6756 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4084,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5068 u79 79),Z908,Z908⟩,⟨Z1835,(R Z6070 u104 104),Z1835,Z1835⟩,⟨(R Z2785 u102 102),(R Z6837 u59 59),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z159,(R (R (R Z4280 u20 20) u38 38) u102 102),Z159,Z159⟩,⟨Z1146,(R Z5229 u79 79),Z1146,Z1146⟩,⟨(R u106 Z2187 106),Z6242,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7267 u104 104),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4603 u38 38) u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R u109 Z2358 109),(R Z6418 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z547,Z4809,Z547,Z547⟩,⟨(R u93 Z1534 93),Z5743,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z6604 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3764,(R Z7771 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4130,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5097,Z969,Z969⟩,⟨(R Z1867 u104 104),(R (R Z6112 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u24 Z2844 24),(R (R Z6883 u59 59) u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z181,Z4332,Z181,Z181⟩,⟨(R Z1197 u88 88),(R Z5272 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2239,(R (R Z6300 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3208,(R (R Z7401 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z380,Z4714,Z380,Z380⟩,⟨(R u60 Z1429 60),(R (R Z5475 u38 38) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2446,Z6496,Z2446,Z2446⟩,⟨Z3528,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z593,Z4863,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3860,(R Z7812 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4182,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z5142,Z1035,Z1035⟩,⟨(R (R u103 Z2027 103) u104 104),Z6154,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7009 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4408,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5317 u20 20),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2273,(R (R Z6336 u16 16) u80 80),Z2273,Z2273⟩,⟨(R Z3316 u124 124),(R (R (R Z7421 u16 16) u59 59) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z465,Z4753,Z465,Z465⟩,⟨(R u93 Z1486 93),(R (R Z5553 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z6540 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,(R Z7630 u59 59),Z3596,Z3596⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4947 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1761 u102 102),(R Z5998 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4234 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),Z5188,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u106 Z2164 106),Z6198,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2991 106),(R Z7129 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z285,(R (R Z4520 u38 38) u102 102),Z285,Z285⟩,⟨Z1330,(R Z5363 u20 20),Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R Z7448 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z499,(R Z4782 u79 79),Z499,Z499⟩,⟨(R u29 Z1502 29),(R (R Z5623 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),(R Z6572 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3651,Z7738,Z3651,Z3651⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5012 u38 38) u102 102),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨Z2734,(R (R Z6780 u16 16) u80 80),Z2734,Z2734⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4088 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z5074 u20 20),Z923,Z923⟩,⟨Z1846,Z6080,Z1846,Z1846⟩,⟨(R Z2810 u39 39),Z6843,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4296 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u24 Z1152 24),(R Z5237 u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2210 u59 59),Z6260,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7303 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4613 u38 38) u102 102),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R (R u27 Z1381 27) u31 31),Z5432,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 Z2365 109),Z6426,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,(R (R Z7469 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z562 u91 91),Z4820,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5756 u38 38) u102 102),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2574,(R Z6612 u104 104),Z2574,Z2574⟩,⟨Z3800,(R Z7781 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R (R Z5106 u38 38) u102 102),Z985,Z985⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨Z2852,(R (R Z6932 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z185,Z4354,Z185,Z185⟩,⟨(R u24 Z1204 24),(R (R (R Z5280 u38 38) u79 79) u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u60 Z2248 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4736,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1453,Z5497,Z1453,Z1453⟩,⟨(R (R Z2460 u16 16) u64 64),Z6508,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3550,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z601,(R (R Z4872 u38 38) u102 102),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6650 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3868,(R (R Z7842 u59 59) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4194 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R (R Z5148 u38 38) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2048,(R Z6164 u59 59),Z2048,Z2048⟩,⟨(R u113 Z2933 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z244,Z4428,Z244,Z244⟩,⟨(R u93 Z1287 93),(R Z5325 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2281 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3320,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z483 u42 42),Z4763,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1490 93),Z5575,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6548,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R Z7707 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4961,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1788 u39 39),Z6006,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,(R Z6696 u59 59),Z2677,Z2677⟩,(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z5197 u20 20) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2173 106),Z6208,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4546,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1337,(R (R (R Z5373 u20 20) u38 38) u102 102),Z1337,Z1337⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z504 106),(R Z4788 u20 20),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1506 29),(R (R Z5708 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3694,(R Z7743 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5027 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R (R Z6042 u16 16) u80 80),Z1823,Z1823⟩,⟨(R Z2757 u38 38),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z5084 u20 20),Z931,Z931⟩,⟨Z1853,Z6088,Z1853,Z1853⟩,⟨Z2820,Z6851,Z2820,Z2820⟩⟩,⟨⟨Z173,Z4313,Z173,Z173⟩,⟨Z1160,(R Z5243 u79 79),Z1160,Z1160⟩,⟨Z2220,Z6276,Z2220,Z2220⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7330 u59 59),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z357,Z4675,Z357,Z357⟩,⟨(R u27 Z1414 27),Z5439,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z567,(R (R Z4829 u38 38) u102 102),Z567,Z567⟩,⟨Z1639,Z5775,Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R Z6620 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3817,(R Z7799 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4155 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z5113,Z1018,Z1018⟩,⟨(R u103 Z2016 103),Z6134,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2867,(R (R Z6939 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z189,Z4382,Z189,Z189⟩,⟨(R u24 Z1211 24),(R Z5299 u79 79),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u60 Z2259 60),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3305,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u1 Z421 1),Z4741,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5516,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2482 u104 104),Z6524,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3572,(R Z7520 u59 59),Z3572,Z3572⟩⟩,⟨⟨Z611,Z4916,Z611,Z611⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u60 Z2633 60),Z6660,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4204 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R (R Z5160 u38 38) u102 102),Z1065,Z1065⟩,⟨(R (R Z2053 u38 38) u39 39),Z6178,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2946,(R (R Z7073 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z261,(R (R Z4434 u38 38) u102 102),Z261,Z261⟩,⟨Z1310,(R (R (R Z5331 u20 20) u38 38) u102 102),Z1310,Z1310⟩,⟨(R u45 Z2297 45),Z6358,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,(R (R Z7440 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z488,(R Z4769 u79 79),Z488,Z488⟩,⟨(R u93 Z1494 93),(R (R Z5599 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R Z7716 u59 59),Z3633,Z3633⟩⟩,⟨⟨(R Z695 u16 16),Z4980,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z1797 103),Z6014,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2682 49),(R (R Z6712 u59 59) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4256 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,(R (R Z5206 u20 20) u79 79),Z1120,Z1120⟩,⟨(R u106 Z2177 106),Z6218,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7198 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4568,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1345,(R (R (R Z5384 u20 20) u38 38) u102 102),Z1345,Z1345⟩,⟨(R u109 Z2325 109),(R Z6394 u59 59),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R (R Z7456 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z513,(R Z4794 u20 20),Z513,Z513⟩,⟨(R u29 Z1510 29),Z5715,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3726,(R (R Z7747 u64 64) u104 104),Z3726,Z3726⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5049,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨Z2771,(R (R Z6790 u16 16) u80 80),Z2771,Z2771⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4078,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z905 u20 20),(R Z5062 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1832,Z6064,Z1832,Z1832⟩,⟨Z2782,(R Z6817 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z141,(R Z4274 u20 20),Z141,Z141⟩,⟨(R Z1143 u88 88),(R Z5216 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2184 106),(R (R Z6234 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7246 u59 59),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z329,(R (R Z4599 u38 38) u102 102),Z329,Z329⟩,⟨Z1354,(R Z5408 u20 20),Z1354,Z1354⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u27 Z529 27),Z4803,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u93 Z1531 93),Z5738,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z6598 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,(R (R Z7768 u59 59) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4122 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z953 27),Z5092,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1864,(R Z6098 u64 64),Z1864,Z1864⟩,⟨Z2840,(R Z6860 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z178,Z4326,Z178,Z178⟩,⟨Z1193,(R Z5263 u79 79),Z1193,Z1193⟩,⟨Z2236,(R (R Z6294 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3198,(R (R Z7397 u59 59) u64 64),Z3198,Z3198⟩⟩,⟨⟨Z366,Z4702,Z366,Z366⟩,⟨(R u60 (R u27 Z1423 27) 60),Z5460,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6444 u59 59),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3505,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z580,Z4855,Z580,Z580⟩,⟨(R (R Z1656 u80 80) u88 88),Z5855,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3825,(R Z7808 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4171,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z5125,Z1029,Z1029⟩,⟨(R (R u103 Z2024 103) u104 104),Z6146,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2888 u88 88),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z194,Z4405,Z194,Z194⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z5313 u20 20),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u106 Z2269 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7416 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4749,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5538,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,Z7590,Z3591,Z3591⟩⟩,⟨⟨(R Z616 u80 80),(R Z4941 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5992,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2664,Z6674,Z2664,Z2664⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4219 u38 38) u79 79) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5181,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2982 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z276,Z4462,Z276,Z276⟩,⟨Z1327,(R Z5342 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z496,(R (R (R Z4775 u38 38) u79 79) u102 102),Z496,Z496⟩,⟨(R u93 Z1499 93),Z5615,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),(R Z6566 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,Z7734,Z3644,Z3644⟩⟩,⟨⟨Z722,(R (R Z5003 u38 38) u102 102),Z722,Z722⟩,⟨(R u103 Z1810 103),(R Z6024 u59 59),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2719 113),Z6766,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4085 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R Z5069 u79 79),Z920,Z920⟩,⟨Z1836,(R Z6072 u104 104),Z1836,Z1836⟩,⟨(R Z2786 u102 102),Z6839,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4290 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1147 u88 88),(R Z5230 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2188 106),Z6254,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4604 u38 38) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,(R (R Z5422 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u109 Z2359 109),(R Z6420 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4815,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u93 Z1535 93),Z5745,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z6606 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3793,(R Z7773 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,Z4134,Z35,Z35⟩,⟨Z972,Z5100,Z972,Z972⟩,⟨Z1868,Z6114,Z1868,Z1868⟩,⟨Z2846,(R (R Z6886 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z182,(R (R Z4334 u38 38) u102 102),Z182,Z182⟩,⟨(R Z1198 u88 88),(R Z5273 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2240,(R (R Z6306 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3209,(R (R Z7402 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4716,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1432 60),(R (R Z5476 u38 38) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2456 u64 64),Z6500,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3545,(R (R (R Z7484 u16 16) u59 59) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z594,Z4864,Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3861,(R (R Z7813 u59 59) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4184,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5143,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6156,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7010 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4414,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R (R Z5318 u20 20) u38 38) u102 102),Z1254,Z1254⟩,⟨Z2275,(R (R Z6340 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3317,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z471,Z4755,Z471,Z471⟩,⟨(R u93 Z1487 93),(R (R Z5554 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6542,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4948 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,(R Z6000 u104 104),Z1765,Z1765⟩,⟨Z2673,Z6690,Z2673,Z2673⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4235 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),(R (R Z5193 u20 20) u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u106 Z2165 106),(R Z6202 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2992 106),(R (R Z7172 u59 59) u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z287,Z4536,Z287,Z287⟩,⟨Z1331,(R (R (R Z5364 u20 20) u38 38) u102 102),Z1331,Z1331⟩,⟨(R u109 Z2318 109),Z6380,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R Z7449 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z500 106),(R Z4784 u20 20),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1503 29),Z5638,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6574,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3689,(R Z7740 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5015,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨Z2749,(R (R Z6782 u16 16) u80 80),Z2749,Z2749⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5075 u20 20),Z926,Z926⟩,⟨Z1847,Z6082,Z1847,Z1847⟩,⟨(R u103 Z2816 103),Z6845,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4298 u20 20),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u24 Z1154 24),(R (R (R Z5238 u38 38) u79 79) u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2211,(R Z6262 u104 104),Z2211,Z2211⟩,⟨Z3158,(R (R (R Z7305 u16 16) u59 59) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z353,(R (R Z4614 u38 38) u102 102),Z353,Z353⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z5433,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨Z3491,(R (R Z7470 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4821,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨Z1606,(R (R Z5757 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2575,(R Z6614 u104 104),Z2575,Z2575⟩,⟨Z3811,(R (R Z7796 u59 59) u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u91 91),Z5109,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6128,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u24 Z2853 24),(R (R Z6933 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z186,Z4362,Z186,Z186⟩,⟨(R u24 Z1205 24),(R (R (R Z5281 u38 38) u79 79) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u60 Z2250 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4737,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1456,Z5499,Z1456,Z1456⟩,⟨(R (R Z2461 u16 16) u64 64),Z6516,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3563,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z605,(R (R Z4874 u38 38) u102 102),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3873,(R Z7849 u59 59),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4198 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),Z5153,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2049,Z6170,Z2049,Z2049⟩,⟨(R u113 Z2934 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,Z4429,Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z5327 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2283 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3321,(R (R Z7437 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z484 u42 42),Z4764,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1491 93),Z5577,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R Z7708 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z671,Z4969,Z671,Z671⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨(R Z2678 u124 124),(R Z6698 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),(R (R Z5198 u20 20) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2174 106),Z6210,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7192 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4548,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1342,(R Z5376 u20 20),Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z505 106),(R Z4789 u20 20),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1507 29),Z5711,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,(R Z7744 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R (R Z6044 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2762,(R (R Z6786 u16 16) u80 80),Z2762,Z2762⟩,(R Z4054 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R Z5086 u20 20),Z932,Z932⟩,⟨Z1854,Z6090,Z1854,Z1854⟩,⟨(R u103 Z2823 103),Z6853,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z174,Z4314,Z174,Z174⟩,⟨Z1161,(R Z5245 u79 79),Z1161,Z1161⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7351 u59 59),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u24 Z359 24),Z4680,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u27 Z1416 27),Z5454,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3498,(R (R Z7474 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z569,Z4833,Z569,Z569⟩,⟨Z1645,(R (R Z5802 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2587 49),(R (R Z6622 u59 59) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3818,(R (R Z7801 u59 59) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4156 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z5117,Z1019,Z1019⟩,⟨(R u103 Z2019 103),(R Z6138 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,(R (R Z6940 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z190,Z4384,Z190,Z190⟩,⟨(R u24 Z1215 24),(R Z5301 u79 79),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2260,(R (R Z6322 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3306,(R (R Z7412 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4742 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5517,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6525 u59 59),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3574,Z7552,Z3574,Z3574⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4928 u38 38) u79 79) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5980,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u60 Z2645 60),Z6662,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4210 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R Z5161 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2055 u39 39),Z6180,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u60 Z2957 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z264,Z4449,Z264,Z264⟩,⟨Z1311,(R Z5335 u20 20),Z1311,Z1311⟩,⟨(R u45 Z2298 45),Z6360,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R (R Z7441 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u106 Z489 106),(R Z4770 u79 79),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1495 93),Z5603,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6558,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,(R Z7721 u59 59),Z3635,Z3635⟩⟩,⟨⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z1798 103),Z6016,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2688 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4258 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R Z5209 u79 79),Z1127,Z1127⟩,⟨(R u106 Z2178 106),Z6220,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3066 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z300,Z4574,Z300,Z300⟩,⟨Z1347,(R (R (R Z5385 u20 20) u38 38) u102 102),Z1347,Z1347⟩,⟨(R u109 Z2326 109),(R Z6396 u59 59),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R (R Z7457 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u27 Z518 27),(R Z4795 u20 20),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u93 Z1527 93),(R (R Z5719 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6590,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,Z7748,Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5057 u20 20) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,Z6052,Z1828,Z1828⟩,⟨Z2773,(R (R (R Z6791 u16 16) u59 59) u80 80),Z2773,Z2773⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u20 20),(R Z5063 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨(R Z2783 u102 102),Z6829,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z150,(R Z4276 u20 20),Z150,Z150⟩,⟨(R Z1144 u88 88),(R Z5217 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2185 106),(R (R Z6236 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7249 u104 104),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4600 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1355,(R Z5410 u20 20),Z1355,Z1355⟩,⟨(R u45 Z2339 45),Z6414,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4804 u38 38) u102 102),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u93 Z1532 93),Z5739,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),(R Z6600 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3762,(R Z7769 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z959 u20 20),(R (R Z5093 u38 38) u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1865 u104 104),Z6106,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2841,(R (R Z6861 u59 59) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z179,Z4328,Z179,Z179⟩,⟨(R Z1195 u88 88),(R Z5266 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2237,(R (R Z6296 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3206,(R (R Z7398 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u24 Z369 24),Z4703,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1425,(R (R Z5464 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6446 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3506,(R (R Z7480 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z585,(R (R Z4859 u38 38) u102 102),Z585,Z585⟩,⟨(R (R Z1657 u80 80) u88 88),Z5858,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3854,(R Z7809 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4174,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5138,Z1030,Z1030⟩,⟨(R (R u103 Z2025 103) u104 104),Z6148,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6951 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z4406,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z5314 u20 20),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u106 Z2270 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3314 u127 127),(R (R Z7418 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z455,(R Z4751 u79 79),Z455,Z455⟩,⟨(R u93 Z1484 93),(R (R Z5542 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z6536,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3593,(R Z7605 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z617 u80 80),(R Z4942 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u106 Z1752 106),Z5994,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2666,Z6676,Z2666,Z2666⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4220 u38 38) u79 79) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5183,Z1091,Z1091⟩,⟨(R u109 Z2122 109),Z6194,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2989 106),(R (R (R Z7080 u16 16) u59 59) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z281,(R (R Z4517 u38 38) u102 102),Z281,Z281⟩,⟨Z1328,(R (R (R Z5343 u20 20) u38 38) u102 102),Z1328,Z1328⟩,⟨(R u109 Z2315 109),Z6374,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R (R Z7446 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z497,(R Z4779 u79 79),Z497,Z497⟩,⟨Z1500,(R (R Z5620 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,Z7735,Z3645,Z3645⟩⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z5007,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2720 113),Z6770,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4086 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R Z5071 u79 79),Z921,Z921⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨Z2787,(R Z6840 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z163,(R Z4292 u20 20),Z163,Z163⟩,⟨Z1148,(R Z5233 u79 79),Z1148,Z1148⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4606 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6422,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3467,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z560 u79 79),Z4816,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1536 93),Z5748,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R Z6608 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3794,(R (R Z7774 u59 59) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u91 91),Z5104,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1869 u104 104),Z6116,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u24 Z2847 24),(R (R Z6902 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z183,(R (R Z4336 u38 38) u102 102),Z183,Z183⟩,⟨(R Z1199 u88 88),(R Z5275 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,(R (R Z6308 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4734 u79 79),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1450,(R (R Z5477 u38 38) u102 102),Z1450,Z1450⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6502 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5962,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3864,(R (R Z7816 u64 64) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4190 u20 20) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5144,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2029 103),Z6158,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),(R Z7011 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5322 u20 20),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2277,(R (R (R Z6342 u16 16) u59 59) u80 80),Z2277,Z2277⟩,⟨Z3318,(R (R Z7434 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z476,Z4758,Z476,Z476⟩,⟨(R u93 Z1488 93),(R (R Z5555 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6544,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R Z7695 u59 59),Z3614,Z3614⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4956,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1786 u39 39),Z6002,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2675 u124 124),Z6692,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4236 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R (R Z5194 u20 20) u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u106 Z2166 106),(R Z6204 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2994 u124 124),(R (R Z7188 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z290,Z4538,Z290,Z290⟩,⟨Z1335,(R Z5368 u20 20),Z1335,Z1335⟩,⟨(R u109 Z2319 109),Z6382,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z7450 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z501 106),(R Z4785 u20 20),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1504 29),Z5643,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z6576,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3690,(R Z7741 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z5024 u38 38) u102 102),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R Z2755 u38 38),(R (R Z6783 u16 16) u80 80),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R (R (R Z5079 u20 20) u38 38) u102 102),Z927,Z927⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨Z2817,(R Z6848 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z167 u20 20),(R Z4300 u20 20),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u24 Z1155 24),(R Z5241 u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2212 u59 59),Z6266,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z354,(R (R Z4615 u38 38) u102 102),Z354,Z354⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R Z5434 u38 38) u102 102),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,(R (R Z7471 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4822,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u24 Z1617 24),(R (R Z5759 u38 38) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2576 49),(R Z6616 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3813,(R Z7797 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z988 u91 91),Z5110,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6130,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u24 Z2856 24),(R (R Z6935 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z187,Z4370,Z187,Z187⟩,⟨(R u24 Z1209 24),(R (R (R Z5283 u38 38) u79 79) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2251,(R (R Z6316 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z406,Z4738,Z406,Z406⟩,⟨(R (R Z1461 u91 91) u124 124),Z5501,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2467,Z6518,Z2467,Z2467⟩,⟨Z3564,Z7497,Z3564,Z3564⟩⟩,⟨⟨Z606,Z4896,Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,Z6656,Z2626,Z2626⟩,⟨Z3874,(R (R Z7852 u59 59) u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z87,(R Z4200 u79 79),Z87,Z87⟩,⟨Z1042,Z5155,Z1042,Z1042⟩,⟨Z2050,Z6172,Z2050,Z2050⟩,⟨(R u113 Z2939 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z249,Z4430,Z249,Z249⟩,⟨(R Z1304 u91 91),(R Z5329 u20 20),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2286,Z6350,Z2286,Z2286⟩,⟨Z3323,(R (R Z7438 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z485 u42 42),Z4766,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u93 Z1492 93),Z5579,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R Z7710 u59 59) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4970 u38 38) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1791 u39 39),Z6010,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2679 u124 124),(R Z6704 u59 59),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4248 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R (R (R Z5199 u20 20) u38 38) u79 79) u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2175 106),Z6212,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4554 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1343,(R Z5378 u20 20),Z1343,Z1343⟩,⟨(R u109 Z2323 109),Z6390,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R (R Z7454 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z506,(R (R (R Z4790 u20 20) u38 38) u102 102),Z506,Z506⟩,⟨(R u29 Z1508 29),Z5712,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3719,(R Z7745 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5043,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨Z2764,(R (R Z6787 u16 16) u80 80),Z2764,Z2764⟩,(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z5088,Z933,Z933⟩,⟨Z1858,Z6092,Z1858,Z1858⟩,⟨(R u103 Z2829 103),(R Z6856 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z175,Z4316,Z175,Z175⟩,⟨Z1167,(R Z5258 u79 79),Z1167,Z1167⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨(R Z3183 u61 61),(R Z7354 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z360,Z4688,Z360,Z360⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z5455 u38 38) u102 102),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2395 45),Z6438,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R (R Z7475 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z573,Z4849,Z573,Z573⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5805 u38 38) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z6624 u59 59) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3821,(R (R Z7802 u64 64) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5118 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R Z6140 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,(R (R Z6941 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z191,(R (R Z4386 u38 38) u102 102),Z191,Z191⟩,⟨(R u24 Z1216 24),(R Z5303 u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u60 Z2261 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3310,(R (R Z7413 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u65 Z440 65),Z4745,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1465 u124 124),(R (R Z5533 u38 38) u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6528 u59 59),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3575,Z7553,Z3575,Z3575⟩⟩,⟨⟨(R Z613 u80 80),(R Z4931 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5986,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2651 u20 20),Z6664,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4214 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R Z5163 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6182,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2959 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z268,Z4450,Z268,Z268⟩,⟨Z1321,(R Z5336 u20 20),Z1321,Z1321⟩,⟨(R u45 Z2305 45),Z6362,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R (R Z7442 u16 16) u59 59) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z491,(R Z4771 u79 79),Z491,Z491⟩,⟨(R u93 Z1496 93),(R (R Z5608 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,(R Z7726 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4982 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1800,Z6018,Z1800,Z1800⟩,⟨(R u113 Z2708 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4260 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,(R Z5211 u79 79),Z1131,Z1131⟩,⟨(R u106 Z2180 106),Z6224,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3067 60),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z308,Z4576,Z308,Z308⟩,⟨Z1348,(R (R (R Z5386 u20 20) u38 38) u102 102),Z1348,Z1348⟩,⟨(R u109 Z2328 109),(R Z6398 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (R (R Z7459 u16 16) u59 59) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨(R u93 Z1528 93),(R (R Z5720 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3735,Z7749,Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5058 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,Z6058,Z1829,Z1829⟩,⟨Z2775,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2775,Z2775⟩,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4082,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5064 u38 38) u79 79) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1834,Z6068,Z1834,Z1834⟩,⟨(R Z2784 u102 102),Z6830,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z152,(R (R (R Z4278 u20 20) u38 38) u102 102),Z152,Z152⟩,⟨(R Z1145 u88 88),(R (R (R Z5226 u38 38) u79 79) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2186 106),Z6238,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7257 u104 104),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z332,(R (R Z4602 u38 38) u102 102),Z332,Z332⟩,⟨Z1356,(R Z5413 u20 20),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6416,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3462,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z542,Z4808,Z542,Z542⟩,⟨(R u93 Z1533 93),Z5741,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R Z6602 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3763,(R Z7770 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4126 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,Z5096,Z968,Z968⟩,⟨(R Z1866 u104 104),(R (R Z6110 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2843,Z6874,Z2843,Z2843⟩⟩,⟨⟨Z180,Z4330,Z180,Z180⟩,⟨(R Z1196 u88 88),(R (R (R Z5268 u38 38) u79 79) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,(R (R Z6298 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3207,(R (R Z7400 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u24 Z372 24),Z4704,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 Z1426 60),Z5469,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨Z3525,(R (R (R Z7481 u16 16) u59 59) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R Z591 u16 16),Z4862,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5954,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3858,(R (R Z7811 u64 64) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R (R Z5139 u38 38) u102 102),Z1031,Z1031⟩,⟨(R (R u103 Z2026 103) u104 104),Z6152,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6956,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4407,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5316 u20 20),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u106 Z2272 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7419 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z459,(R Z4752 u20 20),Z459,Z459⟩,⟨(R u93 Z1485 93),Z5549,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z6538 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3595,(R Z7607 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z618,(R (R (R Z4943 u20 20) u38 38) u102 102),Z618,Z618⟩,⟨(R u106 Z1753 106),Z5996,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2667,Z6680,Z2667,Z2667⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4232 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5185,Z1095,Z1095⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2990,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z284,(R (R Z4518 u38 38) u102 102),Z284,Z284⟩,⟨Z1329,(R Z5347 u20 20),Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z6376,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R Z7447 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u106 Z498 106),(R Z4780 u79 79),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1501 29),(R (R Z5621 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,(R Z6570 u104 104),Z2522,Z2522⟩,⟨Z3649,Z7736,Z3649,Z3649⟩⟩,⟨⟨(R Z746 u16 16),Z5010,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1818,(R Z6028 u64 64),Z1818,Z1818⟩,⟨Z2731,(R (R Z6779 u16 16) u80 80),Z2731,Z2731⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4087 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5073 u20 20),Z922,Z922⟩,⟨Z1838,Z6078,Z1838,Z1838⟩,⟨(R u63 Z2796 63),Z6841,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4294 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1149 24),(R Z5236 u79 79),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2198,Z6258,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4608 u38 38) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u27 Z1368 27),Z5427,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6424,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3488,(R (R Z7468 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R (R Z4817 u38 38) u102 102),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨(R u93 Z1581 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),(R Z6610 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3799,(R (R Z7775 u64 64) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u91 91),Z5105,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1870 u104 104),Z6118,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2850 24),(R (R Z6917 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z184,Z4350,Z184,Z184⟩,⟨(R u24 Z1203 24),(R (R (R Z5279 u38 38) u79 79) u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2242,(R (R Z6310 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7404 u16 16) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4735 u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1451,(R (R Z5479 u38 38) u102 102),Z1451,Z1451⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6504 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,(R (R (R Z7486 u16 16) u59 59) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z600,(R (R Z4871 u38 38) u102 102),Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5964,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6648 u59 59),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3866,(R (R (R Z7817 u59 59) u64 64) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4192 u20 20) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z5146,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2047,(R Z6162 u59 59),Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z7012 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4426,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z5323 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2279 106),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3319,(R (R Z7435 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4759 u38 38) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u93 Z1489 93),Z5572,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6546,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R Z7703 u59 59),Z3615,Z3615⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4957 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1787 u39 39),Z6004,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2676 u124 124),(R Z6694 u59 59),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R Z3982 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4238 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z5195 u20 20) u79 79),Z1105,Z1105⟩,⟨(R u106 Z2171 106),Z6206,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7189 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z294,Z4540,Z294,Z294⟩,⟨Z1336,(R Z5369 u20 20),Z1336,Z1336⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R (R (R Z7451 u16 16) u59 59) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u106 Z503 106),(R Z4786 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1505 29),Z5645,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6578,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3691,(R Z7742 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5025 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6038,Z1822,Z1822⟩,⟨Z2756,(R (R Z6784 u16 16) u80 80),Z2756,Z2756⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R Z5083 u20 20),Z930,Z930⟩,⟨Z1852,Z6086,Z1852,Z1852⟩,⟨(R u103 Z2819 103),Z6849,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z172,(R Z4306 u20 20),Z172,Z172⟩,⟨(R u24 Z1158 24),(R Z5242 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,⟨(R (R Z3180 u61 61) u64 64),Z7323,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4616 u38 38) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6432,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3495,(R (R (R Z7472 u16 16) u59 59) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z565,Z4828,Z565,Z565⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5774,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6618 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3816,(R Z7798 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,Z5111,Z1017,Z1017⟩,⟨(R u103 Z2015 103),Z6132,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u24 Z2859 24),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z188,Z4378,Z188,Z188⟩,⟨(R u24 Z1210 24),(R Z5298 u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u60 Z2252 60),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3304,(R (R (R Z7409 u16 16) u59 59) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u1 Z408 1),Z4740,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5512 u38 38) u102 102),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2473,Z6520,Z2473,Z2473⟩,⟨Z3566,(R Z7500 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z607,(R (R Z4912 u38 38) u102 102),Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5976,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z6658,Z2628,Z2628⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R Z4202 u79 79),Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z5159 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z6176 u16 16) u80 80),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2942,(R (R Z7071 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z255,Z4432,Z255,Z255⟩,⟨Z1307,(R Z5330 u20 20),Z1307,Z1307⟩,⟨(R Z2293 u124 124),Z6352,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R (R Z7439 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z486,(R (R Z4768 u20 20) u79 79),Z486,Z486⟩,⟨(R u93 Z1493 93),Z5598,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6554,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7711 u64 64) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z694 u16 16),Z4974,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1796 103),Z6012,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2680 u124 124),(R Z6708 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z5203 u20 20) u79 79),Z1114,Z1114⟩,⟨(R u106 Z2176 106),Z6216,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4556 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1344,(R Z5380 u20 20),Z1344,Z1344⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R Z7455 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z512,(R Z4793 u20 20),Z512,Z512⟩,⟨(R u29 Z1509 29),Z5713,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3725,(R (R Z7746 u59 59) u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5047,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,⟨Z2769,(R (R Z6789 u16 16) u80 80),Z2769,Z2769⟩,(R Z4058 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5089,Z934,Z934⟩,⟨Z1859,(R Z6094 u59 59),Z1859,Z1859⟩,⟨(R u103 Z2832 103),(R Z6857 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z176,Z4317,Z176,Z176⟩,⟨Z1190,(R (R (R Z5259 u38 38) u79 79) u102 102),Z1190,Z1190⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨Z3195,(R Z7372 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z363 24),Z4694,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u27 Z1419 27),Z5458,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6440,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3501,(R (R Z7476 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z574,(R (R Z4850 u38 38) u102 102),Z574,Z574⟩,⟨(R Z1654 u88 88),(R (R Z5807 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3823,(R Z7803 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4168,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5122,Z1024,Z1024⟩,⟨(R u103 Z2022 103),Z6142,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2877,(R (R Z6943 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z192,(R (R Z4388 u38 38) u102 102),Z192,Z192⟩,⟨(R u24 Z1217 24),(R Z5305 u79 79),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u60 Z2262 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4746,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),Z5536,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6530 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3579,(R Z7565 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R Z614 u80 80),(R Z4932 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1735 u38 38),Z5988,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2660,(R Z6668 u59 59),Z2660,Z2660⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4216 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5178,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6184,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2978 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z270 u38 38),Z4451,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1322,(R Z5338 u20 20),Z1322,Z1322⟩,⟨(R (R u45 Z2312 45) u61 61),Z6364,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z492 106),(R Z4773 u79 79),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1497 93),Z5612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R Z6562 u59 59),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,(R Z7730 u59 59),Z3641,Z3641⟩⟩,⟨⟨(R Z720 u80 80),Z4986,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1808 103),Z6020,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2713 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4013 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4262 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5212 u79 79),Z1140,Z1140⟩,⟨(R u106 Z2182 106),(R Z6228 u59 59),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3068 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z321,Z4584,Z321,Z321⟩,⟨Z1349,(R (R (R Z5388 u20 20) u38 38) u102 102),Z1349,Z1349⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3454,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u27 Z522 27),Z4800,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u93 Z1529 93),(R (R Z5721 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R Z6594 u59 59),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,Z7750,Z3756,Z3756⟩⟩,⟨⟨Z883,(R Z5059 u79 79),Z883,Z883⟩,⟨Z1830,Z6060,Z1830,Z1830⟩,⟨Z2778,Z6809,Z2778,Z2778⟩,Z4070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35443 ok35443)
