import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s37447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 828744798566744086) (lf 57349)) (node (lf 10847144907794593103878) (lf 1135019264605519939) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1107975678689460260) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3195245) (lf 7305793459875714990136) (lf 1006739467)) (node (lf 34637770711055) (lf 8264925050528321617936) (lf 34637770711055) (lf 34637770711055)) (node (lf 1053954476615417994) (lf 8265042165009354391606) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613))) (node (node (lf 9731948684) (lf 954846689523949592) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 7379481339386699038744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 16844718088) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 140754334679156) (lf 1990771) (lf 1990771))) (node (node (lf 5972893717) (lf 918841538044854318) (lf 5972893717) (lf 5972893717)) (node (lf 1548443) (lf 1080959575597105182) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1107970730014720014) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 1062968266563715080) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204363) (lf 3473723) (lf 7305793448880598712356) (lf 1204363)) (node (lf 127555698213028) (lf 1135023667417153620) (lf 127555698213028) (lf 127555698213028)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1062940781927301158) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3187075) (lf 9002902928456405270596) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 7379562399781945344016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 1130522267014070342) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3556974613) (lf 98960543219742) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855654) (lf 819738700300075032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 138005084798984) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1062930883167813640) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 1080963973643681822) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 1062934734143586324) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 972854491231944716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 9076861025044543668262) (lf 10000375941)) (node (lf 1417261) (lf 684626313432203280) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 8855355985369596788782) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 118757658394672) (lf 7449927751) (lf 7449927751))) (node (node (lf 81604190059559036492267526) (lf 89619861585936) (lf 1153049061244076102) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 9298077826646756917264) (lf 3557187603) (lf 3557187603)) (node (lf 5302198289) (lf 8265096218100487585864) (lf 5302198289) (lf 5302198289)) (node (lf 7449960495) (lf 1130533263338471512) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230218758660702340) (lf 116561319460894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 918817892102406168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 1130511268005314572) (lf 14966907031) (lf 14966907031)) (node (lf 16577880247) (lf 1071946878649925640) (lf 16577880247) (lf 16577880247))) (node (node (lf 532505) (lf 918839882200670272) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 954875276826345502) (lf 4362592303) (lf 4362592303)) (node (lf 1135030266232471756) (lf 891797948437413910) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293449) (lf 8707745986390446866446) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 1062958370958917680) (lf 4764917767)) (node (lf 130303739125901) (lf 1134986279256309776) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 7527172400960118521908) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161893) (lf 891813891691561016) (lf 7584161893) (lf 7584161893))) (node (node (lf 26939175854089) (lf 1080943082922598416) (lf 9076870068527682142312) (lf 26939175854089)) (node (lf 64325255864357) (lf 918817891967811608) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473472877395984) (lf 9298167936022699835476) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 62129856913457) (lf 140754334580840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282175639) (lf 918841537910636588) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 819749693805658142) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 698140415144149006) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1693417238545760312) (lf 891820483057057800) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10773348927599370608674) (lf 109956397858883) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744825) (lf 7527055302971760164908) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589652184) (lf 137999715532836) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359007) (lf 8781478922788425629716) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 7305793441184017317910) (lf 548871)) (node (lf 15503581351) (lf 123151745400899) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 91269867372582) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3244399) (lf 9002983986652628320312) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 7527082309176361648144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7315496973) (lf 1008906378532208694) (lf 7315496973) (lf 7315496973)) (node (lf 59930162339885) (lf 1130531062973005892) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1204243) (lf 1008889885857701912) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9297942723055982067736) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 138001863180296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 1062926485121237000) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893705) (lf 1008901980485607470) (lf 5972893705) (lf 5972893705)) (node (lf 1564827) (lf 900818886352863262) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 210014640521278) (lf 1071986461069115400) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597587) (lf 3375425) (lf 8560262117887677497380) (lf 1597587)) (node (lf 15570763940) (lf 1135030262339436640) (lf 15570763940) (lf 15570763940)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1098969578946330662) (lf 15638241445) (lf 15638241445))) (node (node (lf 774698310208405636) (lf 3416479) (lf 8707836088069808390212) (lf 774698310208405636)) (node (lf 62125695688749) (lf 8265006115321614434320) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 1008911876090347584) (lf 7449731143) (lf 7449731143)) (node (lf 139104127393965) (lf 1130533262130511942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687637) (lf 105557613084702) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 7527136356769936703512) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 17181925384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 82466593488904) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080563215) (lf 1135006073083625524) (lf 2080563215) (lf 2080563215)) (node (lf 8389107765) (lf 105558351282206) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1130537656821645332) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 8707836057283482812428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 882806686598234160) (lf 13221666949)) (node (lf 26941055082509) (lf 9297843639466133225488) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 8265096203806836424750) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 129752774836272) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387271) (lf 878296495001272336) (lf 1153056757825585222) (lf 96216999387271)) (node (lf 12148170899) (lf 8265096187314162008080) (lf 12148170899) (lf 12148170899)) (node (lf 6510190665) (lf 9298167929425630068808) (lf 6510190665) (lf 6510190665)) (node (lf 132507192090799) (lf 1130538760896692312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 131952334995486) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 9298077831044803428376) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917878626533526) (lf 1044920335097200652) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7986913369) (lf 101158828245000) (lf 7986913369) (lf 7986913369))) (node (node (lf 794689) (lf 954868679756505152) (lf 794689) (lf 794689)) (node (lf 4228309023) (lf 116553870327838) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1062934734277804054) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 9076861011850404134926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1062977062656868400) (lf 13355835527)) (node (lf 846771849111306380) (lf 7084324422609508073488) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 8265060178308352278580) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1044936279022436408) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473615) (lf 107212584501272) (lf 1153056760107286632) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1080947480969068568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745107) (lf 137998104625160) (lf 1745107) (lf 1745107)) (node (lf 7584194609) (lf 1130537662727225452) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253401) (lf 1008900885470511148) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 94563234840606) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 85221681004558) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 1071964470836232200) (lf 2072701) (lf 2072701))) (node (node (lf 11611185285) (lf 1080973874818842696) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 7527082324569524437036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 891802896575283236) (lf 827427) (lf 827427)) (node (lf 3227941) (lf 9002893894868871446548) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 8781623039076013375510) (lf 1138821)) (node (lf 100617059360903) (lf 138546787237955) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 8265060173910305767468) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437))) (node (node (lf 3020005387) (lf 3457393) (lf 9076861034940148318264) (lf 3020005387)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 7527172407557188288576) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 1130534361507938372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 1134996726496591896) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7527082313574408159256) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 138003205521416) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1098956382188716040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507029) (lf 1135002774548742190) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056371) (lf 1080962874132037662) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 882790749048438804) (lf 1826971) (lf 1826971)) (node (lf 141304224686273) (lf 1099009158747635720) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1153049058962374692) (lf 1409359877)) (node (lf 7181017131) (lf 1135039055815114819) (lf 7181017131) (lf 7181017131)) (node (lf 12027736546106338197510) (lf 8265006131814288850990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 140748629696550) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3539325) (lf 9076861041537218084932) (lf 918828891447050372)) (node (lf 62125695672337) (lf 900799095546380304) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028197523471) (lf 9298113881832055013440) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 1130537660177088582) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136283283) (lf 109955995164702) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 8855301930079440338968) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577667283) (lf 738675560435449868) (lf 16577667283) (lf 16577667283)) (node (lf 1135041812513980596) (lf 972859988789870600) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 532511) (lf 900827140072210486) (lf 532511) (lf 532511)) (node (lf 12953559221) (lf 1135012667535654942) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 738675561106538518) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 9076861010750892507148) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1107986671322202160) (lf 1006706695)) (node (lf 59926403915789) (lf 819734300642754576) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 7379517383576880857140) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 134150821412912) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667176464522) (lf 878301992559493136) (lf 1153049062452035672) (lf 95667176464522)) (node (lf 8929043885775664726162) (lf 9298167898639304491024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510190609) (lf 8855392030659290234956) (lf 6510190609) (lf 6510190609)) (node (lf 1080995317913796782) (lf 1130533264412213352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256524826167014998022) (lf 783720904101576748) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825655833) (lf 1134990677303214104) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568218308758) (lf 1071941932861472780) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 7986683961) (lf 127550328537096) (lf 7986683961) (lf 7986683961))) (node (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 516127) (lf 1008922871206674462) (lf 516127) (lf 516127)) (node (lf 794713) (lf 1098963531296833558) (lf 794713) (lf 794713)) (node (lf 3211543) (lf 9002686729286012026900) (lf 3211543) (lf 3211543)))) (node (node (node (lf 891803995751956615) (lf 3309923) (lf 1099008059235991600) (lf 891803995751956615)) (node (lf 1062952877763625100) (lf 7822194185559232315408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258756) (lf 8855446060660679245876) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110461640) (lf 1071957876786708536) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 819744752580083736) (lf 1153055660864077932) (lf 3288473613)) (node (lf 134702322573477) (lf 7379472332187444281368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 137998641561608) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 1099009161364930670) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 1135001672419213342) (lf 499755) (lf 499755)) (node (lf 123709622493337) (lf 891797947900542990) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436585126035516) (lf 972886377069330440) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 15369281669) (lf 954875276826345539) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 7379517379178834346028) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 8560262109091584475156) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 891802890870849572) (lf 1138823)) (node (lf 15637733541) (lf 1008922877850550356) (lf 15637733541) (lf 15637733541)) (node (lf 125908377247941) (lf 1080958476085739564) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 972868789379727398) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 819734302253563920) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 8855337980866691924032) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 1130538759554515012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 107213926793246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 9297969744653746339864) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 138004547862536) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679221) (lf 882786895388639240) (lf 7852679221) (lf 7852679221))) (node (node (lf 118757524684948) (lf 918841538447507508) (lf 118757524684948) (lf 118757524684948)) (node (lf 9224227824150015983770) (lf 918834384642424862) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 972862741596012564) (lf 2056395) (lf 2056395)) (node (lf 141304157569216) (lf 639588116121894924) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1107976775717486630) (lf 4630618117)) (node (lf 11611234443) (lf 6641512492847125954576) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 107762541953072) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 3441023) (lf 8560262136579375169606) (lf 43433863553039)) (node (lf 11216124835161333678096) (lf 918813494055895056) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583948877) (lf 8855355999663247949896) (lf 7583948877) (lf 7583948877)) (node (lf 7584211051) (lf 140754334302278) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283269) (lf 5235040286) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 7822320290746845429784) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564253847) (lf 137998104920076) (lf 14564253847) (lf 14564253847)) (node (lf 2023543) (lf 882795691481792520) (lf 2023543) (lf 2023543))) (node (node (lf 4362330129) (lf 1008913531129298998) (lf 4362330129) (lf 4362330129)) (node (lf 16980091061) (lf 1008916274136809502) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 85222217875478) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 972855590743572494) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1071964470836232240) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 79170071937040) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 17181138992) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 107212048023568) (lf 1153056759033544792) (lf 9346855575561)) (node (lf 64325255864371) (lf 810731499300306968) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583899665) (lf 1008922871206674510) (lf 7583899665) (lf 7583899665)) (node (lf 1974385) (lf 1130537662458789992) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 8855446045267516456984) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 1107970729880502284) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 17180262408) (lf 7047159865) (lf 7047159865))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 105565935550638) (lf 1135030259721961502) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095064) (lf 140754333909014) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 1071938082557001748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143286557491204) (lf 3228009) (lf 140753461166128) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 6715398548333900709904) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 864791189248278582) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1130538758749208632) (lf 15906726091) (lf 15906726091))) (node (node (lf 139273) (lf 918817891968114712) (lf 1153056760509939822) (lf 139273)) (node (lf 134702591025301) (lf 8264916047727113371672) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 137999715434504) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 140753461534830) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 31337759301641) (lf 819750794189783086) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371881738282) (lf 900815587817930782) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778333) (lf 1062934733740933134) (lf 778333) (lf 778333)) (node (lf 141304224719037) (lf 1098987168514752520) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 9003074038853966594068) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1107967979624464406) (lf 90117)) (node (lf 10847144912192639614982) (lf 1135019269370642508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 900814488709169196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1130538757407031332) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3244397) (lf 9076680890955053170744) (lf 9597722763)) (node (lf 61026049777679) (lf 8855220860888101011472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855337975369133785142) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 972885282054144068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731948684) (lf 954870333587488792) (lf 9731948684) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 783709903281045528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 101165472088072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 140753998405750) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 107214061289518) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1135002771930857502) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 1098997064119549960) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3506491) (lf 7969885242734605287460) (lf 1335435)) (node (lf 15570616484) (lf 1080987066810892384) (lf 15570616484) (lf 15570616484)) (node (lf 8412634141899923931268) (lf 7084369475098456277038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3219847) (lf 9076689904751377694788) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 7527136352371890192400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 8855355995265201438784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1044943975603830854) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704458261) (lf 100066497314846) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 135250333057032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1071938082556772360) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1135007169977434142) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130533258775068692) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 1062926485121531916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 9076870032243798425638) (lf 11074117765)) (node (lf 26941055131685) (lf 7822104113566684741648) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286983) (lf 954858784151945262) (lf 5973286983) (lf 5973286983)) (node (lf 7449927719) (lf 138003205521456) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370651179753903570950) (lf 107212047630352) (lf 9076861042636729712710) (lf 81605370651179753903570950)) (node (lf 7717953587) (lf 954842291477528592) (lf 7717953587) (lf 7717953587)) (node (lf 7584096335) (lf 8855392028460266979400) (lf 7584096335) (lf 7584096335)) (node (lf 7449927727) (lf 1071975468972752984) (lf 7449927727) (lf 7449927727))) (node (node (lf 954862087049461892) (lf 123156241842206) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 7822338305145354944536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 891797947766325260) (lf 16577716375) (lf 16577716375)) (node (lf 16577781943) (lf 140748494503944) (lf 16577781943) (lf 16577781943))) (node (node (lf 794649) (lf 105564055650368) (lf 794649) (lf 794649)) (node (lf 4362592287) (lf 1008918473160097822) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7969885230639977381902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 1044953867785797680) (lf 4765048839)) (node (lf 103915460010125) (lf 6420241635954756255760) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 8265042163909842763828) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 1130512370469748792) (lf 7584161865) (lf 7584161865))) (node (node (lf 1140973577) (lf 1135014318145765392) (lf 1153052362060709992) (lf 1140973577)) (node (lf 64324987297813) (lf 83568118448152) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473472743178256) (lf 9298239993616737894484) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7584210993) (lf 1071986464089030764) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159251) (lf 94568939372588) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 864785690750451742) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 738675560569667598) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 972885277557686280) (lf 2072827) (lf 2072827))) (node (node (lf 10773348923200854310916) (lf 954873077803057219) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728441) (lf 8264925065921484406828) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 828752501791981604) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 9076626827968315326484) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8707745990788493377558) (lf 155659)) (node (lf 12282290311) (lf 123158389325902) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 9298059827641410191404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 137999849750566) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3285391) (lf 9076770962947600744504) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 810727102998806544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 8265096208204882935862) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1062957274601717828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 6715425574329711493144) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 108862053597192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 78068546912264) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155865) (lf 1008913530592428078) (lf 5973155865) (lf 5973155865)) (node (lf 2056383) (lf 98961281417246) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 210014103650366) (lf 1099008059235991560) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 8707836070477622345764) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 12027628456416746422278) (lf 8855256906177794457646) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413))) (node (node (lf 918813498284261508) (lf 3441021) (lf 9002983993249698086980) (lf 918813498284261508)) (node (lf 62126769446959) (lf 8855301925681393827856) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 1080969471202017344) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167116) (lf 1071965573368102982) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840614172431630340) (lf 107215269134366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 864774696573861912) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 698136016963354636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 828744798566531080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777367054) (lf 864791194952532022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 499757) (lf 954868679756480542) (lf 499757) (lf 499757)) (node (lf 8389369941) (lf 1130538756333289492) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 1153040261258608652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 1062950674377408560) (lf 13221798021)) (node (lf 59926672416805) (lf 774698303697960976) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 8855446057362144362542) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 138004547862576) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 783705503086960656) (lf 8707908156658962727000) (lf 783705509597364358)) (node (lf 16308936883) (lf 8855391997673941401616) (lf 16308936883) (lf 16308936883)) (node (lf 7583932489) (lf 9298239987019668127816) (lf 7583932489) (lf 7583932489)) (node (lf 132507192058031) (lf 140751985139800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650327059) (lf 131948912074782) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 954846689524039704) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568621060246) (lf 1130531059214909452) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7986913337) (lf 107756703318024) (lf 7986913337) (lf 7986913337))) (node (node (lf 6510092305) (lf 954870336271843392) (lf 6510092305) (lf 6510092305)) (node (lf 516151) (lf 123151745400862) (lf 516151) (lf 516151)) (node (lf 778271) (lf 1130533258909286422) (lf 778271) (lf 778271)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 1071984262045827120) (lf 11208417415)) (node (lf 1062952877763674276) (lf 7379472327789397770256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 1008905279020580916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145189) (lf 1130531062167699512) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140957193) (lf 774708756306296856) (lf 9076870070726705397868) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 1134990677302820888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 85221680726024) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 1108015261108060268) (lf 7584161841) (lf 7584161841))) (node (node (lf 1677910037) (lf 1008913530458210348) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 954857684640038942) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 828747553117241358) (lf 15101272217) (lf 15101272217)) (node (lf 1711436585663037532) (lf 1098986069003108360) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15369347237) (lf 1135017065582231619) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922748) (lf 8264952087519248678956) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 1130512369127571492) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 1153029266679037972) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 8707908120375079010326) (lf 1204357)) (node (lf 127005875364007) (lf 138551552344142) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 8855355984270085161004) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020038157) (lf 3482023) (lf 9076870042139403075640) (lf 3020038157)) (node (lf 105015105872015) (lf 7084369458605781860368) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 900825483825446976) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 1098986071620747332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161191059) (lf 1134990677303123992) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 810731501045317656) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 127553751547912) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 140747017928712) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 819754099167117364) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 1135006070465789982) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130511268542185492) (lf 1728715) (lf 1728715)) (node (lf 141304224555201) (lf 1108016358136594440) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 9076861023945032040484) (lf 2483101701)) (node (lf 3154468875) (lf 1135039060579942512) (lf 3154468875) (lf 3154468875)) (node (lf 15503794375) (lf 8855301942174068244526) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 140754334040102) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401540) (lf 3359103) (lf 1153051260133146692) (lf 918828891648401540)) (node (lf 11215908654132681342992) (lf 8265042144118633463824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100949364644899552838074382) (lf 8855446067257749012544) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 1107994370387132486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190661) (lf 109964249595934) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 9298023787849274884120) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352151) (lf 1130493675819008012) (lf 14564352151) (lf 14564352151)) (node (lf 1135041812513849524) (lf 1044917583901540360) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 794655) (lf 954863187500105782) (lf 794655) (lf 794655)) (node (lf 12953559213) (lf 918844280247222302) (lf 12953559213) (lf 12953559213)) (node (lf 1024093) (lf 1130493676490096662) (lf 1024093) (lf 1024093)) (node (lf 3482023) (lf 1153051256375050252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 891820483057057840) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 864770297587548176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899512329) (lf 8264961099116549947444) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 138005084799024) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667176464518) (lf 864780748316999696) (lf 9076861052532334362712) (lf 95667176464518)) (node (lf 1482805) (lf 9298239956233342550032) (lf 1482805) (lf 1482805)) (node (lf 7583932433) (lf 8855446073854818779212) (lf 7583932433) (lf 7583932433)) (node (lf 131957436268718) (lf 1071984265065775208) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10256632915856673923090) (lf 878297596391964716) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4362543157) (lf 8265096191712208519192) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 1130534357749841932) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 130849266073608) (lf 7852597337) (lf 7852597337))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1080980466318344222) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 1130537656955863062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 7969732111551181389844) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9739988966106397196292) (lf 3342691) (lf 1108015258624950320) (lf 9739988966106397196292)) (node (lf 1433647) (lf 8264916043329066860560) (lf 1433647) (lf 1433647)) (node (lf 127557845983430) (lf 9298167918430513791028) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449976939) (lf 1130534360702631992) (lf 7449976939) (lf 7449976939))) (node (node (lf 139277) (lf 864780748853870616) (lf 1153056760375722092) (lf 139277)) (node (lf 134702322573461) (lf 7527046284777389129752) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369429) (lf 85222217662472) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419363561) (lf 1130537662861443182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677910025) (lf 1135014320024813612) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 810743593928343582) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 972862741193359374) (lf 119311307448473) (lf 119311307448473)) (node (lf 14020088509751603462204) (lf 1044943972181000200) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99517413499013) (lf 954875284275494988) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7527091331768779194412) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1153040261795479572) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 972867685371478052) (lf 1204359)) (node (lf 15637880999) (lf 1080980466318344259) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1130522264866586662) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3424633) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8264961079325340647440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 9298059838636526469184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 140750642962500) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 95668450738206) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7084369463003828371480) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 130852286480392) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 891794094777597960) (lf 8389566549) (lf 8389566549))) (node (node (lf 972878684850667668) (lf 98966985883700) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 100060793061406) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130522263658627092) (lf 1663131) (lf 1663131)) (node (lf 141304157438144) (lf 7305649320498383061004) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7305793449980110340134) (lf 2483200005)) (node (lf 15772000427) (lf 6715299469142098378768) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 8855337970971087274030) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 138001863180336) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750411) (lf 3473791) (lf 8707836089169320017990) (lf 25840603750411)) (node (lf 11216124835161333661712) (lf 7822338300747308433424) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302231057) (lf 1008916274136858696) (lf 5302231057) (lf 5302231057)) (node (lf 7584211047) (lf 1044953871208480856) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 13086867486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 8265042148516679974936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667223) (lf 828747552983023628) (lf 16577667223) (lf 16577667223)) (node (lf 974963) (lf 891802890870751240) (lf 974963) (lf 974963))) (node (node (lf 6509813777) (lf 1080963977066709046) (lf 6509813777) (lf 6509813777)) (node (lf 16980091053) (lf 1080973869248479262) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 137998776008726) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 1098956382188994574) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 140750642249776) (lf 2617368583)) (node (lf 90673421238057828838834188) (lf 954842291477135376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 8265006135112823734324) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 17181925424) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 954870333050617872) (lf 8781713156148537688168) (lf 26939175854093)) (node (lf 29140480991253) (lf 819738698689265688) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584096273) (lf 1080987063388209230) (lf 7584096273) (lf 7584096273)) (node (lf 7584211053) (lf 1108013062084804712) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893331) (lf 878307491996762156) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 9298167903037351002136) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 1130538755796418572) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825528) (lf 882806686598234120) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1351717) (lf 918844280247222307) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 6641611587432091074604) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 747687708499165220) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 1107966880112836628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143287027277830) (lf 3309929) (lf 1108019656671526960) (lf 9740205143287027277830)) (node (lf 61026184060943) (lf 7379481334988652527632) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 8265006136212335362102) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 140749837656120) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473609) (lf 89620398850072) (lf 1153056760912593012) (lf 3288473609)) (node (lf 134702322458773) (lf 8855211858086892765208) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 91269867290632) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541484) (lf 140754334629998) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48929945346057) (lf 878301994572759086) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 95662746484766) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 141304224653533) (lf 1107994367903711240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30239724199943) (lf 1080976068271767619) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1130534359360454692) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 9076861015148939018260) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 7231952421693516349462) (lf 90119)) (node (lf 12282355879) (lf 116553870327875) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 140748495478820) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3309933) (lf 8560262128882793775160) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 7084360451406527102992) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315497029) (lf 8265060179407863906358) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930605) (lf 1130522266879852612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187982) (lf 1008889885857439768) (lf 1187982) (lf 1187982)) (node (lf 9002857884217955877012) (lf 8264925054926368129048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 138001057775624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 140754334695542) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945329673) (lf 954858789453594670) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 819754091852234782) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 210014640652382) (lf 1108004263508508680) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597579) (lf 3522875) (lf 8560181053094384680996) (lf 1597579)) (node (lf 127555698213028) (lf 1080987063388209219) (lf 127555698213028) (lf 127555698213028)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3375485) (lf 1153030369411907652) (lf 112711552868493)) (node (lf 35737416622125) (lf 864770298527350800) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097415308) (lf 9298077853035035983936) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 100060054863902) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 8855256894083166552088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 138005219033096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 1098959680723648520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 172045) (lf 1008913530995081268) (lf 172045) (lf 172045)) (node (lf 4094074925) (lf 900825483422728222) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 140746883989516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 9076897053841562697766) (lf 13221601413)) (node (lf 26941055131661) (lf 8264825971336519286800) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 1008901980485697582) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 127553751547952) (lf 7986798663) (lf 7986798663))) (node (node (lf 81605370723237347941498886) (lf 774708755769425936) (lf 1153051260267364422) (lf 81605370723237347941498886)) (node (lf 7717969971) (lf 1080943082922950672) (lf 7717969971) (lf 7717969971)) (node (lf 6510206993) (lf 9298113886230101524552) (lf 6510206993) (lf 6510206993)) (node (lf 7449731119) (lf 1130534362850115672) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813060) (lf 123151745310750) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 8265060162915189489688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 1130512367516958732) (lf 16577519767) (lf 16577519767)) (node (lf 135805928259766) (lf 882796790993436680) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 532497) (lf 105558351306816) (lf 532497) (lf 532497)) (node (lf 532543) (lf 1080976068271767582) (lf 532543) (lf 532543)) (node (lf 794719) (lf 1044920335768289302) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 8560262105793049591822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 1062968266563715120) (lf 10134610055)) (node (lf 130303739076749) (lf 6641602564839673528336) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 8855337974269622157364) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 972878684984377400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288473615) (lf 89620398456856) (lf 9076897090125446414440) (lf 3288473615)) (node (lf 93089501971846011145191444) (lf 954846689523646488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 9298240000213807661152) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1130534364192292972) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159239) (lf 107213927071788) (lf 12282159239) (lf 12282159239)) (node (lf 12953526453) (lf 900814488306286622) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 1130493675953225742) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 1044942872669356040) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927598900822020) (lf 1008916280780783688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 8855220876281263800364) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 882795697320525860) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 9002893895968383074326) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 131954482479182) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 918828887218683948) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 828753601303609382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 9003056044246666379320) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 7822230214356251344912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 8855446061760190873654) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630988) (lf 1130533261996294212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570207763) (lf 1080953530968047640) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 7084360455804573614104) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307530437) (lf 138001997414408) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 972855590743293960) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846089) (lf 1080959579020197934) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 954862082686615582) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 85222083657748) (lf 1827019) (lf 1827019)) (node (lf 1720439936224313406) (lf 1108015258624950280) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1089541) (lf 3440961) (lf 9076770951952484466724) (lf 1089541)) (node (lf 3154485291) (lf 1135030264486920288) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 1107976778201088038) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 8707908145663846449220) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 9298023783451228373008) (lf 62125695688721) (lf 62125695688721)) (node (lf 7449862223) (lf 1135012667535769664) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167084) (lf 1130534361642156102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190675) (lf 109955994902558) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 7822284261949826400280) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 698139315498287116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664330421) (lf 882787994900283400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253977) (lf 900819991971561526) (lf 253977) (lf 253977)) (node (lf 8389107757) (lf 1008911876090232862) (lf 8389107757) (lf 8389107757)) (node (lf 761941) (lf 140747891441684) (lf 761941) (lf 761941)) (node (lf 3326211) (lf 8707908114877520871436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882795696851353733) (lf 3178833) (lf 1071957873766367280) (lf 882795696851353733)) (node (lf 33538393350157) (lf 783705503086919696) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259986953) (lf 9298167915131978907694) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 130852286480432) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174434898054) (lf 783715955024183312) (lf 9003056061838852423768) (lf 79174434898054)) (node (lf 12282388627) (lf 9298113855443775946768) (lf 12282388627) (lf 12282388627)) (node (lf 5167980561) (lf 1080976068271784012) (lf 5167980561) (lf 5167980561)) (node (lf 131957436268774) (lf 140754334449752) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 30238650327047) (lf 138549404860446) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 1008889885857792024) (lf 3825655861) (lf 3825655861)) (node (lf 1108004269683425430) (lf 1062934733606715404) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7986815065) (lf 108856349163528) (lf 7986815065) (lf 7986815065))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 131948912164894) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 1071941933532561430) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 140753058463792) (lf 13355901063)) (node (lf 1062944631225090188) (lf 7527046280379342618640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118760746303684) (lf 8265096207105371308084) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638241481) (lf 1062950677531951160) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 783715955561054232) (lf 1153052362329145452) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 6715389545532692463640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990867) (lf 137998238859272) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992432) (lf 1130538762238869612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13745439023113) (lf 1080958479508570156) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 1008900880973791262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564270233) (lf 1130504671069667342) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585663037500) (lf 1107993268392067080) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12148056197) (lf 112155421147203) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922744) (lf 8855247897879028072492) (lf 140750441922744) (lf 140750441922744)) (node (lf 843843) (lf 972867689868099620) (lf 843843) (lf 843843)) (node (lf 3326245) (lf 8560181044298291658772) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 9003056025554968707094) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1008922875703066708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 9298077842039919706156) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020005381) (lf 3252619) (lf 1153052358839484472) (lf 3020005381)) (node (lf 131404458746023) (lf 7379517363785671557136) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7822320312737077985344) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 1130537660042870852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 1135014318682636312) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 8264952076524132401176) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 138004279394312) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566579) (lf 675621309442588680) (lf 8389566579) (lf 8389566579))) (node (node (lf 119309428007061) (lf 864790095440904244) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056363) (lf 864791188308672542) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 891797948303196180) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 140753461166088) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 1153055656032239652) (lf 4630585349)) (node (lf 7181033515) (lf 684626310210977808) (lf 7181033515) (lf 7181033515)) (node (lf 13490512007) (lf 7527172397661583638574) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 101165472088112) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3383707) (lf 1153052359644790852) (lf 1171471)) (node (lf 11216124826914795126800) (lf 8855337954478412857360) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302231113) (lf 9298167925027583557696) (lf 5302231113) (lf 5302231113)) (node (lf 9298240007367613317292) (lf 1130538759688732742) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235077) (lf 112161125400606) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669463) (lf 7527172385566955733016) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054535) (lf 747682759690207244) (lf 14967054535) (lf 14967054535)) (node (lf 1103514964915290292) (lf 1062931982679457800) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4362330137) (lf 1008906383028650038) (lf 4362330137) (lf 4362330137)) (node (lf 16980123837) (lf 109956397858846) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 747682760361295894) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 7969732108252646506510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 972885277557686320) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 900799095143383056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745221) (lf 8855256909476329340980) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 135250333057072) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 918813493921341456) (lf 9076897081329353392216) (lf 95667109314694)) (node (lf 31339638579237) (lf 774702701744472088) (lf 31339638579237) (lf 31339638579237)) (node (lf 7584096329) (lf 9298167931624653324364) (lf 7584096329) (lf 7584096329)) (node (lf 131957436235950) (lf 1130534363923857512) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10256632912558071889926) (lf 810742501865848876) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825639449) (lf 8855392002071987912728) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 1098963530625744908) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 134148203610120) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1135023662652096542) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 1107970730551590934) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 9002749779680795328532) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 1099009158747635760) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 8855211853688846254096) (lf 26941189349415) (lf 26941189349415)) (node (lf 127557845983428) (lf 9298239976024551850036) (lf 127557845983428) (lf 127557845983428)) (node (lf 13355938164705535279146) (lf 1098979474550980664) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473613) (lf 878307490654584856) (lf 9076897093423981297774) (lf 3288473613)) (node (lf 101716973625493) (lf 774702704026288152) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 137998775795720) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1108016360619688046) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 810743601377476654) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 819750793317302302) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 1044920335231418382) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224719085) (lf 1062958370958917640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692565637) (lf 1008918473160097859) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 8264961094718503436332) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 8707908119275567382548) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1071946878650023972) (lf 1335431)) (node (lf 15637880997) (lf 1135023665269669972) (lf 15637880997) (lf 15637880997)) (node (lf 125907840311429) (lf 8855446056262632734764) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3449251) (lf 8707755023276515573828) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 8855256889685120040976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 918839882334961728) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 140754334285892) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3556941843) (lf 95662008287262) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 7379517368183718068248) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 138004682096648) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566517) (lf 972858889278226440) (lf 8389566517) (lf 8389566517))) (node (node (lf 118759605084310) (lf 954862087988478004) (lf 118759605084310) (lf 118759605084310)) (node (lf 4362575925) (lf 954863182198259742) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1044920335634071572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157563658807279808) (lf 7969732107153134878732) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 8707745999584586399782) (lf 4630683653)) (node (lf 11745452171) (lf 7084234350616960499728) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 9298059828740921819182) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 108862053597232) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863536651) (lf 3506559) (lf 9002983994349209714758) (lf 43433863536651)) (node (lf 1466419) (lf 8265060158517142978576) (lf 1466419) (lf 1466419)) (node (lf 6510207049) (lf 1080973869248528456) (lf 6510207049) (lf 6510207049)) (node (lf 7584211023) (lf 1130531064315183192) (lf 7584211023) (lf 7584211023))) (node (node (lf 954846693886673028) (lf 116559171977246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 8855337958876459368472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 1130504670935449612) (lf 14161600663) (lf 14161600663)) (node (lf 974951) (lf 972867685371379720) (lf 974951) (lf 974951))) (node (node (lf 6510092319) (lf 1135007172595253302) (lf 6510092319) (lf 6510092319)) (node (lf 1564735) (lf 1135017065582231582) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 882790749182656534) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 1107963581577953294) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 972886377069330480) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 1008885487810887696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286921) (lf 8855301945472603127860) (lf 5973286921) (lf 5973286921)) (node (lf 15503777959) (lf 882806692436803640) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973581) (lf 1008895936393117712) (lf 9076861061328427384936) (lf 1140973581)) (node (lf 64324987412517) (lf 864774695634059288) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644405983100600336) (lf 1135030259721961550) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 62129856946225) (lf 1130538761970434152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834823) (lf 900814494413422636) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 9298239960631389061144) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 140747891376140) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862694456) (lf 891813885987192840) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 29140078338053) (lf 918844288233209928) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543153) (lf 6715398563727063498796) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 140747420860436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205143287027277828) (lf 3342697) (lf 140753863868464) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 7527055287578597376016) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 9298023804341949300790) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 140754334187576) (lf 16040943819) (lf 16040943819))) (node (node (lf 401425) (lf 83568118751256) (lf 401425) (lf 401425)) (node (lf 6936804533563976614036) (lf 9297933715856727310360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 137999849668616) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 1130538762775740532) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677893641) (lf 900815593925050414) (lf 1677893641) (lf 1677893641)) (node (lf 1548467) (lf 954858784151683102) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1130534357884059662) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 140750776483848) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540203047) (lf 1080976073842098252) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1098968479434702884) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1153055654958497812) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 8781478923887937257494) (lf 155655)) (node (lf 11745419399) (lf 123156241842254) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3162479) (lf 8781623057767711047736) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 7379508356586416799760) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5167947789) (lf 8855355989767643299894) (lf 5167947789) (lf 5167947789)) (node (lf 62129722466349) (lf 1044942876092203076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187980) (lf 1008895936929988632) (lf 1187980) (lf 1187980)) (node (lf 9002857885867424645268) (lf 8855220865286147522584) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 107762541953032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 76969035268104) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410057) (lf 1008901984982138926) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 864790088797028382) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 738675560972320788) (lf 2056413) (lf 2056413)) (node (lf 210014640652350) (lf 1062977062656868360) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1335443) (lf 3350935) (lf 8707755005684329529380) (lf 1335443)) (node (lf 15570763942) (lf 1080987068958376032) (lf 15570763942) (lf 15570763942)) (node (lf 8412670172895966150788) (lf 819750794927980590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3391869) (lf 8560262135479863541828) (lf 112711552835717)) (node (lf 26941189365777) (lf 7822284257551779889168) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449731147) (lf 954868679756595264) (lf 7449731147) (lf 7449731147)) (node (lf 139104127590573) (lf 1062958374113345606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556941829) (lf 105564055535646) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407757334) (lf 7379562404179991855128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 17181138952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 738672804676943880) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072875734794252) (lf 1080962877555081268) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499765) (lf 918839882200645662) (lf 499765) (lf 499765)) (node (lf 794717) (lf 1130534358286712852) (lf 794717) (lf 794717)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 1153055656166457382) (lf 11074183301)) (node (lf 59926672416811) (lf 8855121781696298680336) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528713) (lf 1080959575597367342) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 138004279394352) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 774698305241579536) (lf 1153052359779008582) (lf 96216999387275)) (node (lf 12282405043) (lf 1134986279256702992) (lf 12282405043) (lf 12282405043)) (node (lf 7583948817) (lf 8855446071655795523656) (lf 7583948817) (lf 7583948817)) (node (lf 110620845065368920025317422) (lf 1130537661385048152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 123158389325854) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855355973274968883224) (lf 1515577) (lf 1515577)) (node (lf 1108007568621060294) (lf 972862741059141644) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7986913385) (lf 1062940778772611080) (lf 7986913385) (lf 7986913385))) (node (node (lf 794641) (lf 954868685058244672) (lf 794641) (lf 794641)) (node (lf 4228309039) (lf 1135019264605519902) (lf 4228309039) (lf 4228309039)) (node (lf 778319) (lf 1130531059885998102) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 9076770939857856561166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 140751984590896) (lf 11208351879)) (node (lf 130304812884109) (lf 6715389541134645952528) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906183) (lf 7822338320538517733428) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145191) (lf 1130522266074546232) (lf 16175145191) (lf 16175145191))) (node (node (lf 139279) (lf 83567380250648) (lf 1153055660595642472) (lf 139279)) (node (lf 93091568025198314593337380) (lf 1008889885857398808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12470512450370236071954) (lf 85221546491912) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 62129722695729) (lf 1099008061853302892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 819738705199775878) (lf 954857689941966892) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288703129) (lf 918828887084204062) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 747682759824424974) (lf 14564368537) (lf 14564368537)) (node (lf 2056427) (lf 1062957271447273480) (lf 2056427) (lf 2056427))) (node (node (lf 12148121765) (lf 1080973869248479299) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 7379508371979579588652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827459) (lf 1130511269615927332) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 8707745989688981749780) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 8560181045397803286550) (lf 1106053)) (node (lf 15503515783) (lf 138549404860494) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 7822338316140471222316) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3375473) (lf 9076843020541638803512) (lf 1155085)) (node (lf 96218744414351) (lf 8264952072126085890064) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 9298167919530025418806) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630956) (lf 1071964473856475204) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 1080947480969371672) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 7379508360984463310872) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530389) (lf 118757658394632) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1062927584632881160) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 1080971124630487086) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 1008905279020367902) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 828747553519894548) (lf 2056415) (lf 2056415)) (node (lf 141304224686305) (lf 140753326931976) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 872488965) (lf 3506497) (lf 8707908128071660404772) (lf 872488965)) (node (lf 3020251147) (lf 1135039058432458864) (lf 3020251147) (lf 3020251147)) (node (lf 12027736542807803314182) (lf 864786791201767470) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 1130538757541249062) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401546) (lf 3506557) (lf 8781695121958818873412) (lf 918828891648401546)) (node (lf 62126769446957) (lf 7527172381168909221904) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 8265096213702441074752) (lf 7449731087) (lf 7449731087)) (node (lf 8855504637150434525356) (lf 1098987171132375110) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235091) (lf 109962102112286) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 8265006119719660945432) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 698140415009931276) (lf 14564352199) (lf 14564352199)) (node (lf 1135041812513980628) (lf 891795194289242120) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 253969) (lf 900819985864613942) (lf 253969) (lf 253969)) (node (lf 1024061) (lf 1080969471201902622) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 140754333892628) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 9003074034455920082956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1098979471933243440) (lf 1105927)) (node (lf 59926672416781) (lf 810727101253795856) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286981) (lf 7084369478396991160372) (lf 5973286981) (lf 5973286981)) (node (lf 15638257863) (lf 138004682096688) (lf 15638257863) (lf 15638257863))) (node (node (lf 783705509597364358) (lf 783705504496336912) (lf 9076843038133824847960) (lf 783705509597364358)) (node (lf 16308953267) (lf 8855446040869469945872) (lf 16308953267) (lf 16308953267)) (node (lf 7584096333) (lf 8265096220299510841420) (lf 7584096333) (lf 7584096333)) (node (lf 1080995317913796782) (lf 1062977065811017832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84022336846697872777953286) (lf 138546787147806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 1080947480969461784) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568620961942) (lf 1130533258238197772) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 7986815033) (lf 118753161773064) (lf 7986815033) (lf 7986815033))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 516143) (lf 138546787237918) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8707538824106122330132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 1071986461069115440) (lf 13356032135)) (node (lf 1062952877763674252) (lf 774698305979777040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 127556839325892) (lf 8855392017465150701620) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175145161) (lf 1130533261190987832) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140957193) (lf 810737553325326360) (lf 9076897092324469669996) (lf 1140957193)) (node (lf 101716973740197) (lf 7084324427007554584600) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 85222083428360) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 140754334613612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301653) (lf 1080971124496269356) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 1080958476085461022) (lf 499763) (lf 499763)) (node (lf 123709622493385) (lf 882790748645785614) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436585662906428) (lf 140750642249736) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 15369412773) (lf 112163272900684) (lf 15369412773) (lf 15369412773)) (node (lf 140750441906360) (lf 7084369473998944649260) (lf 140750441906360) (lf 140750441906360)) (node (lf 106994141370981130044981282) (lf 1130522264732368932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1153030366190682132) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 9076861016248450646038) (lf 1597573)) (node (lf 12416508069) (lf 1008922871206674499) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 1008900880974069804) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167751181) (lf 3375481) (lf 9076897063737167347768) (lf 5167751181)) (node (lf 131403384938639) (lf 7527091316375616405520) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8265042170506912530496) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 1107993270875504708) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 94568939094046) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 8855247886883911794712) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 129752774836232) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679253) (lf 828743699054886920) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338640532) (lf 918833290969448500) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056347) (lf 900819985864507422) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130512368053829652) (lf 1728667) (lf 1728667)) (node (lf 141304157569248) (lf 140753863868424) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 828753594659766310) (lf 2483134469)) (node (lf 11745468587) (lf 6346364587667236257808) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 900815588220796974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 138001057775664) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3408255) (lf 1153055658179723332) (lf 25840603766799)) (node (lf 91882494649641645491191824) (lf 9298059812248247402512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510207053) (lf 7822338331533634011208) (lf 6510207053) (lf 6510207053)) (node (lf 1957999) (lf 140750777180230) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 10939383838) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 900803493592891416) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577667271) (lf 85221546786828) (lf 16577667271) (lf 16577667271)) (node (lf 1135041811574325428) (lf 1098960780235292680) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6509813785) (lf 1008906378532118582) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 954873077803057182) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 828740400520232974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 1044942872669356080) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 918813493921300496) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166948361) (lf 7379562419573154644020) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 138005219033136) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1153055659521900632) (lf 1187857)) (node (lf 31339638579221) (lf 783709901133430808) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510157841) (lf 9298239989218691383372) (lf 6510157841) (lf 6510157841)) (node (lf 131407344877742) (lf 1099005862830047336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256632915856673923078) (lf 810742495423397932) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362543129) (lf 9298113859841822457880) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 1130537656284774412) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 135247849455624) (lf 7852466233) (lf 7852466233))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1080987063388209182) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 140747891458070) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 1153011674492731412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 1108016358136594480) (lf 9740205138888510980100)) (node (lf 26941189316623) (lf 9297933711458680799248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1130537659237564472) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473609) (lf 900827138058944536) (lf 1153055660998295662) (lf 3288473609)) (node (lf 134702591025317) (lf 7822194189957278826520) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 90170355646472) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 1130538762373087342) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972893719) (lf 819750800632234030) (lf 5972893719) (lf 5972893719)) (node (lf 417835) (lf 864786790262095902) (lf 417835) (lf 417835)) (node (lf 1008925627771322520) (lf 1130531059349127182) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304224719069) (lf 1071965570347876360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 1008918479804039244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 8855256905078282829868) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 9076626836764408348708) (lf 1597575)) (node (lf 12349391012) (lf 1135023662652096579) (lf 12349391012) (lf 12349391012)) (node (lf 8412670172896167502018) (lf 9298167914032467279916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1130531060959739942) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3539321) (lf 8781541999571487998020) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 9297978747454954586128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 7822338327135587500096) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 972886381565771846) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704425491) (lf 98966985670686) (lf 5704425491) (lf 5704425491)) (node (lf 93694038668630720082395158) (lf 7527091320773662916632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 134150821412872) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 1044916484389896200) (lf 7852564533) (lf 7852564533))) (node (node (lf 118759605084308) (lf 954870335466537012) (lf 118759605084308) (lf 118759605084308)) (node (lf 4362575917) (lf 1008906378532012062) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130531059751780372) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 891789696731316236) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 8707908129171172032550) (lf 4630814725)) (node (lf 15772016811) (lf 7379382255796850196496) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 8265060175009817395246) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 138001997414448) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3539327) (lf 8707908146763358076998) (lf 43433863667727)) (node (lf 3691421747) (lf 8855355968876922372112) (lf 3691421747) (lf 3691421747)) (node (lf 7583948873) (lf 1135017065582280776) (lf 7583948873) (lf 7583948873)) (node (lf 7584210991) (lf 1062968269717995608) (lf 7584210991) (lf 7584210991))) (node (node (lf 954862087250813074) (lf 116553870237726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 9298059816646293913624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577618071) (lf 882790748511567884) (lf 16577618071) (lf 16577618071)) (node (lf 974903) (lf 1062939679260966920) (lf 974903) (lf 974903))) (node (node (lf 204817) (lf 900825483422752832) (lf 204817) (lf 204817)) (node (lf 4362592311) (lf 112155421147166) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 1130511268676403222) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 140747018207246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 1044943972181000240) (lf 2617434119)) (node (lf 95119232770189) (lf 1080943082922557456) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047028745) (lf 9298023803242437673012) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1130511270958104632) (lf 1908841) (lf 1908841))) (node (node (lf 1140973577) (lf 1008913528579162128) (lf 1153051262549065832) (lf 1140973577)) (node (lf 31339638464533) (lf 900803493189894168) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716463577138528272) (lf 8855446078252865290324) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584211049) (lf 140753058881640) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268893319) (lf 918828892922937388) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 810742494416699422) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 698139315632504846) (lf 5973286937) (lf 5973286937)) (node (lf 1693418338057388088) (lf 972878680487821320) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773132750418740527108) (lf 109962102161480) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568176) (lf 7379481350381815316524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668568) (lf 90170355744804) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 7969822183543728963604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3391851) (lf 140753998102576) (lf 1138699)) (node (lf 61026049810471) (lf 783705505234534416) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 900819986267308086) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 891820488761327684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948684) (lf 954852741401444376) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 7084333434206809341976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 10402267144) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753663525096) (lf 140753864188020) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3825410069) (lf 900827139535339566) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 1008901980485435422) (lf 1548459) (lf 1548459)) (node (lf 1558297154291384394) (lf 1098963530759962638) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9445872513900345000124) (lf 1044953867785797640) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10846928735012479320070) (lf 1135019267223158860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130537657895387172) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 747680004737122326) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p37447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e1f98649085d4a4613980d4a3ab0fcc8ea528f908a4a1c10040b3808202ca946c3f324d94a2e007801f0c62145c212483f907e05e445087b900f14a2628c813c9083212c420528790ce1fda942c58d09354a0e329914f0c061b3a940c6030dad49fe8e488748a9f153c3fc527d84f2080293dc6ad24f3180c39744f987e2187427c84088a9f209c423842e8a9b15342c5854ea4ef01bc8c3527589d2152a939c7050c621832938c4fb08111b561fc86d4a4df0c74931526d8c8a10ba935c87b068701e41a0c8670f8105461a083850685016602c81a902a146de0e691b6a4c7073c93152698fe61f2e44a87caa4cf004c0078166a4cb073c10091fb00f1498e31f805f040549860aa87f524bf222c3e9430780d210da181c30706fa0c0a39bc5b523c91cce2b785d88d6b1cdc2fa87328d631ad42f986b0a4bb16e43c785dca4b722b43ffc8930ffd496638e87211961495e3cc85dea4ab18d40fb52538a261672928c6770d9d493e3828730a49b1c143188730a49716e43cc524987ae0cea923c5f10be61b3a43ec82710f9078e0e6803704a2078a922c10f0281490e04180caa483020c056523f821e48f6041802aa4771d8c3cd5239a2ae1cd291bc7050e6948d60ea82158cb60852919c1bf035e2ba2918c3d522f548a61fc85b50b6e109a2f0c1c72451177e2f085810bbd48be45f882586f220cc412522d864648ae45c8819913a2062914c1bf035e2b9a913c5f10d9d48963a283390a91488e1ea86ce8f03071c3c05221838a06fc0d78adca43f020c055521d834602aa90dc08301993e6607380f301fa3e6290cc1d7047200aa90bca350366291290ac42d23ce01ea8f5c05723d5484e881836b0275484632586cca41f0c4c101520d87aa0f92905c2730da1482600e860ca1ab1924216c3f30859422e86a87550ea6422a86ad0970eb24352903c2c7073142163a58749210948161c0839304d1480e024813ca403075432b860ca3ff073c0b9831d00e647f610191fb8da61ee28eac7b90f471e8c8ea51f980c62b3622391d695232b34548871b15192b3638e8721159947de03b87e78fce47d645187ba9013225440451f38cca08048f8c6d310e947be4508804a3cb17342ec51d7a3ae479403b51eda39221328f5c3f3085a47a603b91e7907e479645087b8a3c7006c01080cca3c3117c2228d0ca3bf140c8eec8ab10b3227442c51db955647660d88a5e8e1718343b2870b0b39475e1f991d5907e10ba8e9c4690ce1474656781af17ad473e1a8835718ed47361e083de913722ac3ae87b18f62226a203c3f1080d472e3f291c9914220fa8e3c5890b3612728e2c1cd03c53f2e0be8173030e3f2a8e1ca35036228f28e0c29b0da146fe10386d0a37b46f4679816b19dd46f60be81731b0546ee3258670a3730fc430a8451080d46de16f8617007607928dac72d0efd02ce087813c815f02bc00880b2a36716ec206849ca3631ca4392860ca35f0eb434587708f0306fc0e28b2e87df16fc3c041458ec61dfc3c087050c56183209fc13f002605121f6c3ef06f60fb23d3c04908411e9600687a70f4946b633e8480a357189c20f51a98c2e078a8d3c5110a3a16728d2c2cf0731468e163833ca3430fe40e9804b0055467e274859ca33b11948c944938c5a124c213519b846e09a23e6c8a30f99221e45088869afb35f46bd859ca33318d402584229077219c41d519791461f9a8cac2d306d9464e327918ea323043c3f6c04705f605023d7c7af0fd902360d1808c90bb222c42e518f87f610da8c3c3fb230d46368b38d68a31707a401551898cee1b328c3c65d086d46160ea8214a30704540b35181821e059a8bfc12f026a00aa8bec6030e6145ee11b82a0a2f316ec292517783aa197410a47c7912a1f1a8bac3b507d5220e44a888290271c1439747b78f6e204a8b9c7630f01212e45188368013002400086190d22101c441889510711ece3d9884a8ffb22a43fe51718cde11d28b7c83b10ce1faa8b6c5bf094545ae408889d0fb145a641b88a310ed459e0d180cca2cb1c741d4876ea2c719dc356516190222274455515f8ca6455c3a248b3916622d4406515d846e0a728adc64d0ce145662f88744a2af17f430186cca2ab17c42f986cca2a7171c88651518f6a22ba8a7c6530e8922463d98890a2530eac8944ab1956206bc5da5125869a44928a6c789229744144525149916e229c89b51478b8e1af43c2514587660f9289bc3a7226d450e1d9836b07c944061b39100a2830d4c1ef513f83ae07641cc513d846e09ba89dc47f0b3944e63b183bb0d521e0a89bc5b30e3a1dba89ac3bf22491f5e45487d6a267079c1db8268901f22a4407513187fa0ffc2ce512f857e0ba2896c41b005544ae3428258a25316cc3428770a24f07140d88a54a24b0afc191512386c60672890c5b30edd447e09b819ea23b189433846d58c621092369c8a10fdd034e36985fb0da90346068801901a5446e45f83df10631edc41851198d7e1cfc3c351178d7a171c39f878490d71e8c43585eea22b1e2c889c2891176200e4498802a2231afc887c5cb0f15443635e878a900322d4400510b821e00aa884c4e90a4d229e45488a68fc322d43f05107917a1f8e43487e2a20b22d4459510386ca44061d883e48fbb0edc13547b58f6a1f7287fc47d093543f633f83930b39) (ReplayFast.packedGroup 6 0x1454287414f821605bc0a7536b80c210ba9b4c36107c94d9e1e983e6a6cb1ffc40e52d780ba4b6c13d92d6a6c70b1c17e53619096101a148c29107314d369a6842ca6a747249a9535f84f61b1a9aec521084d4d6e13d8a7ea6b317ec35551ed8ba2138286ac4852371137686a91ed09b94d5e27d8404a6ab0be4291526d80b649b29a9c87525dd47c698286eb23e14d462db849aa69f19dc438534da3da137a098c13102314a3e01c928ea697187420453498a32109299fc4df0cca120c99f53478c4e108a9a2c58d0bb94d0e13b91f8a68306cc631533f8c1e108a99ec6f30ce14cee545835315494ce61668118a66f178c2034841908210ba99ac58d0bb14cce4288838a663148436a532f9bd237ac2ce47ab8f561fda996c487080d4cae8b492eea3e347c49775329a5de185401e887710961022993c1b123dd4c5e31e842ca60b016c98252fb8c7e0802977c6150cc94b4e31e86eb085a47b42705287a50e4a62968c6230ce14a3e24391b8a3e747cc86a52738dd61ba4817526da64a192413b91f2a4d345548dd52658f2a0fb2912c8b7114e44a28ffc64b231147e60629269040147ce42387f90401474e59781b115cd02ee05d87a4a36b018c94951a982e24b4a566c647159944d632d9224a257014c8ff50fd8c8a47e2842c05524c922d631f91f29153184497d48a38c824a3a2a7c0630a9d22863b390fc913b0eb4895489580a24c12449c6dd25dd21fe02a929490e7017c968487187f249ca437c06324d921a63a3908490cf07348d448658ec646d2431c62723a507860e681e083bf07340ef41e5839a0792202c3f10809102e1f8840a90670d2489a41ff839e07fa100c1cf040110ae1f9842a88630fcc218482788aa4c5a3efc8330fbd208643488208f5b209c3d647c3904e1f0a3d5c8670f55211643388449093224c4244811913a204233ac8a90ce9207e454881e8f5322a43d44853916a214a40ac8b51029214644a88508f8b228c3e244e79142139a3d0c8a10f4119d643f86748bdf21cc2f7486190e217ba42fc86f0bdd15fe431857e90a7217c2bf482190ca15fa40fc8610afd139e42984e686f3207c1bc481d90420de23d4c81d06f100363d4800c8f431e8400647ab8f5600323d6c7ad001949ee3ba862b24f54c963248063264712ac21652db80ba4b6a39bc5630e6d4a660319298a573112c95c430787f60c1a92ac1d324a9078e30d81e2a1ab018c86a51ad87fa46b21f7c76307dd1e9e1fc87a6a6430f548a2449387f2124a8d5c3f9235504660d081188e231d94388448187fa12020fbc1d303ed10861fc8420884f0fe4213467f8ece19fa3bfc7630efd1df63b1877c85a3076416847838ec61e0a890c3af2241108e1fc8422883f0fe420f517780de45da8ccc3f9233144e62df9138a63f0e341c3833ca63b0a5c069531b8db21b32138c5e50d8d09b6136837f04e1208e2bf837910462192938c45524e14c6632c918ea62f00f493853158caa463a95fc62d257d208e4348822a6270b4c0a047f9904e1fe2988c32907314a8e3299281229d47ce0e782790dc247ca3d1c3f30f4549fe93f86648f471e8c43a48579152215a095c63125461dd4278924d05a604aa938c3f10c2a49c2929c51f24a510261f884088407073c101528f839e4b6c141928ea61f036403b421580d6075419c8214a61b18ac951530b809200aa984c031030a01e293ec1cf24f94c1e93b8150a60b18fc94a53038c2a18e43708664a56718c4959530181ee01da97fc6770eea1aaa43ec7c310fa199297ec87d0f854bee3738664a5f347ec03947c18f820ad4433880aa5ef193c97ac439231d4bce0b980728a1f143c2ce52f18b76149a440c8a311011f2645087c89113225444452ef849e186424592caa5db05f4039526180ae05b40859260a5d71fbc15a52e981aa09cc15a5261863a498494c51ef839e47ba446c6c70ff2209c446488b8c4e222a973c24f0916026294bc3dd0571222e28c9296903722d440d83788fa71f4c44587bea55f193c95752e5839e038413b807b23f607fa971c3b706094a560e79294a5c303dc03d52df8c464b7633b86ef0d5d4b6e32084b10859153e1f9854e8aef1c143a2452d8a3615da294c5290b0614b2966c06325994b661d98268884b0fe421252d7818a1f2c421454f839e1924188854f040547be10082b90fdf47bc3f752d587a60cec1be83e4a5a700f427d810b0812055441a87cf91421f3a968c5e90bc60c4410152bf87f2011495f52cf85f2146c39a52cda51a4a1c03ec1cf00f94b2e3398690a5930be409f52c782160552962c04122154b0e2ff8601005549b61f9831d24da4a64943d28710894b061fd8623008a119495fc4970845125624a848f0b394abe31392aea57b0fcc184854f25314aee0b0819ca573015c94652b78dde494295ac18900f521b6451886d0bdd4ace29082f90e694ac601080b0a41f073c02a807d8c8e483a03dc07b000201f2957c4650ce14ab61f8803508114aae3779188a553023c083529787f24a5a953c6ef0da14a9602b83f30a9d49e693c86aaa5471c143ba872ea54315042ce51f5847e0e6241bd1f5106d4a7e01a84f8a53b073c323831d04054a6e327843787f6119c21b529780924a5a94cc1cf0c92080a217c3f3085d4a5e2348424a3fb073c0bc831123fa01ea94ac2770401)) (q (ReplayFast.packedGroup 6 0x3e343d18fb101d619fc86e86171f1a014c9af87a31f6200bc03b87bb232e4ea4839535f9f1a19fc22f90dc8a6b14d4297859c8f4719fc86e8f8d08be43ac33f90dd0c723e349af90330c2e1e8c83986e10cca21ec1a092e0958b120c20347a38cfe43749af90330c2e43ac31c87a3158a0d0443d93ee8f471e8c8618f8d00a6405c9dfc189277d2b1656293b7a7d23e329afcac51f1a4edc7e4805126be037c03b535fa76e3f24875867f21ba18e43dc8341110e21ec83986e10cca1794257935ea76f1e8c861806924361e8c8618069276e3fec875867f21ba18e47c680d720e61b7c0be807b068221ec97790b127fe01549fe53ffa1d619fc86e86df0c723e347fd817d00f60d0443d92ef21621ee4369927d27fb410432e93fba31e118c86993e78eb24fda9dbc04303a62b143d190c307f643ac33f90dd0c723e349f38fc9010601a4015810f202e014c9fc8077068221ec9fd86df25de19948588613276e43ba9fdc7a321864f9c7e4806924354fde10b9090a7cf010c56290731f1a0144875867f21ba18e4370827b01c201dc3de8341101221ec15a92ef0cca0904858861324aa0bec8774ac58cfe437487586df27ce4fdc56293f981f23e329fbc7a3218643ac2578fc900d24f9c90d53f5a1a6118c8c753e7a1d619fc86e87a321863e3401a90b1006640cc36f80311ff600b431c80d7276e43bc30993f50cca12bc43d8fc90682020c034807b234205cc9f353f58cfe43740168f8d006640cc01a90b100623fec9db90ef0c26035c3d190c321d618e436f866510f2214426f84e10906466423185d121a54ede31a852105f6109c05281f68f473e3402b90eb0cfe437431c93b7008a42c430a87a30cfe43749f690ea958b1be456253f38ea6434a9f8c5190f4d4fbe33293ed8dc241ca9f4c07701ee41ca9bac52126e94ede7c6805721d619fc86e86390dbe12a493f93b701f210b430786150c2600c442190b121de3fec428852109be120c21353b79f1a43ac33f90dd0c7212a407c91eaa4ff18e436f84a924fd19fe7c6907301ee19fa35dc621271519fe35d90c3276643ac35d90c320e619fc9b690408cff43ac35d90c30c823e3410c9033006619fa962c04926611aee35d8f8d276e00040298055202e410429c93bb21a6117403d87bb27d2212c8cb90b127723e3429c90d308ba075403483fb265a4fb47d88ffb01064b129dbd0eb20e63e349db8ffb00624f0c03987b90da649f482087bb232e1aec9f490b127724fb631093a527d7086c84853e980d246729dbc6bb00d23e349bc93b7006a4f968ce90b0a6f33e3422e845326f2434a9dbd07321d61aec0348f8d00ee1eec3dc87bd10961b4c404885124fa41049f293b71f614f9e0879016a7cb464c23290b1265a4ee610c9032a76f1aec0348083276e035293ec64324f94ede020907321d61aec3718273056a090404180690162120c27191930ba2119c86946bba0e643ac7c68fc90d7642449db86d32772086c82053b78d7642449ed8f8d20e6038402887b900ee01cc7c693b321864f0c7fd93b72162222c22e90d2a76f4ecc8618f8d08ae434c29c93b6a7b73e34019821d20651aee7c6907301c243ac35d8035006242c47fd888b21a606349ed87b908ba01ea9edcf8d0da647249dc93db2082430c037919c8d773e3483980e121d601449f187b923924f6c35d90c2a7b74ecc96d53b98c8621fa8f6c2e127b51aee83990eb04f63e34070805127c61ee43de8809252e47b436986bb252a4ee482051ed9f1a014483980e127c643ac9f287bd10a210e423390d30dc647b29f2c4af21d54f8e7c6807700e606340bc818321a6405c7fd85391116430c22090b0a7c301b48c953df89064f763108406a797190c01780d927954f6e30f81e4a7b3062403c532d8c424cb29ebc64127ab00bc077867f895247aa23ec47d0cfd4f4e163833ea7a314e40cf53cf8c9e0c1a9e6c64300aa038c9e5c283279301dc9e3d1fb04014f1622b90d2a7873e340b681852783405c9dfc53921a54ef68c98467090e4d5c86953bb9f1a086c29c9091031a434a9dcc06f23254ede0b99016a76b119421151e78c82015c01784a901de479c21653b3888e3e329d8c05125b6479e8f38074a75f1bac2228664a75b0f4c881527fa4fe10b28b4c40722d219929d5c3dd05754ea601b824923894e9e99e90f2a74b00f416f81e4a747017c1888202a7430b1c1eb833ea73f16042a5539d814a127a9cdc13722114e660ad8118a72f0f548815375a6ea434a9cad19710ee1992969c4ab25a5162e2c585d8a72742c40ed90731f6209b424f8249090e2bca9c8c03f0c424e2c16f938f907a1ebc0f2538d80c6192493e538b89f610229b7d36f0fc94e2637587a38f4619929c3c1a902ad4e16221842ea67b192c99e53838dd619929c0c3b307ca4dfe1c3826ea6fb48bc3c3400d8f8e00328f6c0e723d94dee0f29032a6f3222c85853778eb2434a989c03f081207942789312a3e318fc8f853758ea643ba9b9c43908c642c436f92ee894b1eec3dc91970da607948e2820104060e9416d822d078e1ea440b8322893f127c2c284a4a6e31924031936fa39210ba9b6c64900c609e425491f2a6af00f49ab533f8c7a111421688432392214443a933ea6570a5c32b91848a2b4cac947450f8c7a21dc43a884b239246e425d842c82df) (q (ReplayFast.packedGroup 6 0x405c3dd884b0bc61924861853921a6117454a829481771ee43e786d30f76073c9d18311021617b40ff80bb029d2a569fd90dd1f1a3fec018829120824ee48488fc900a2060c07180730f72472499290c308ca28fc9e890912082405c0a8831115294fee7c68ffb00620a4482093b921223f24028818301c601cc3dc91c90f76465c22f91b7264a40cc861863500961d543ac90ef21a6145c2318424a7ef038c03987b90da64fd694a9072a78b0b7c0ef53b99ff64ee486e93c520e54fae9918fc8a7c718d4a0053c5852241047c680311f92014407093050fee0d049e1c45f00ed4ee67c68031052241047e4805127724f0c861864920e6038494a87f70682111c03b53b99f1a00c47e480512772037c03953b9852241047c6821d206600c47e480510f761ee442586d320e6038494a92b30bc6192487790c30c4a4f14869845d27714f1633f8467274d4ee67c680310cfe4e2c858937b88ca4e9a991c0df1f190a569c590b085230a5486e829127d54ace30f82e300e643ce3f381e4852343cc14a90dd05223e347e4907301c219fc32b8051277240cc01993e30f76212c8cb91ed21de4c8c80b817926f64acc85882d305be18847fd934d027d4c8e7c68187052a43747c69073277240cc0198fc900a203849f187bb232e47b48778625109643cc148867f0cae4acc16982df1ff6043c338843926463ec41368249020628da991d323008242c4989c62126254ee614a821921b943ce14a90dd05223f24839867f0cae05a487990b1043642449dc937b9f1a189c070805100664acc16f93e305c23fec3dc90ef0a4201248e48425087211948619377895610aa879c29521ba3e347e4907301c2014487990ef27d63e3401a93e30f76465c8f693b8a1e73e3401a8fc900a241cc07081690cfe195c148829521ba4ddc03a87bb232e0864819862127523ec414a90dd21e63e3401a8fc900a241cc07081690cfe195c148829521ba4ddc03a87bb232e212c2038483052a437410c9033238a090408280aea6ef189421c8670a69b3e3401a84f10a364f1420453498e120b42991c0410a42050a959cf8d0066038402880730f76465c8f690ef0c4a1ee48e481e50bc6188485886711f1a014421c84652646430a879c62127711de60208142852b3e3414a90b1006a19fc32b90f3218601bc97a86151f92014483980e100ee1eec4258407081213c48cb865f05221bac8c784750ada15a429c90170ef22d3c25b8b588ef33e340b681791ff6424409f821705a64dea14ac67f0cae43cc861806f05223e347e4907301c2014414a93f48a3b011421042958cfe195c03792f51f1a4d2403b834110f61bac3dd91970eb21d4c84890ef042e40cc0e6861710ce0794a04866504820b4c7d885ed008a4acc7fd934d0a3a14443bc8295081a463a3bcc06f07f607547768eeb0ef14d363189238a567455c95953499f1a00b4019803120663fec10b863521224ddc950c463269143ce7c690731f92038487990d3269a42c437592a0a69b18f47c6844d20e63f24070803526e543ce7c6844d0c7a3f24028907301c24fb49fb42919f1a3f2483980e100a21b64a0290f30522430c9ea9033042e42449bb92a19f1a01449ea90330c7a1134950848309564d32950cf8d235a14647fd84ab006247aa148d0f30cfe195c03793f5052243cc9fd8fb1008a19fc32b806f25ea0fe436c81d51f1a3bb477593f70f760d048cb887b0eb21d4c84890ef042e18c48198427039a00cc30b88670a3a1444290866504823fec2f682950ef30424085802b202e021c95042958f4a01fc05842918cfe195c03792f521e6197c7c68eed1dd61bfca03840d081e118c86993f70f76465c3ac8753212243bc10b90330066185c0f282d30d6a1cd43bc86030e121b5c14a8290a7ef3e3403b807b006606349fb9032a7f719fc32b806f25ea43cc8398f8d005e01dc3dd919728124fec81954098c2e4ea28d6c6350096109a879c6d91f1a42c422c80350c2a01dc3dd83411096465c43d8409080e4bbc241863d218614d49478fb08a6b19fc32b806f21e613c485886150cbe5024819821721221d643aa90d321de14d48c7477787a6440229ac67f1dda3bac2b491ad0a6a1ddc2e054098cfe13c47c690b1006a3bb477581e505a61c8487786b50eee501c23a8535235b021c8d6540780de19fc32b918ea80b19fc86e94038de643ca9f7c53926ed4fb63dc91c926454f9e40482b4a7ab18f42268033277f185c43e5373895647aa9afc03500f143ae069867e8f47180c2f987348cff43ac33f90dd0f463ec49af9373206641cc9cac6170c721b849ca93a8a61f00bc028930ea6e743ac33f90dd27da4f9c86993bf068221ec9af87a31f6243ac33f90dd0c723e3497786652162183c309804b21de4f5428b90c326e610929f3d3bf0f721b4c8758f8d27ce410402a927d20e54f9e33f93e721b94efe9f7901726be1e8c7d88f8d280603ac02b807b277e430aa01d35f1f1a1e8c7d8802f27ff03ac03b53efa6be3e343d18fb1005e014c9ff93ef20663e34029935f0f463ec4875867f21ba18e43dd8341109621ec9ea93fd251e430c3078613216243bc025940321221d6486993730a2e1092a01d3ef20663e3487580530f721b4c10b907324fa4102a00c04b08494ffe0b98078a7fb00bc31c80ef0dbe21f643e8076a7df) (ReplayFast.packedGroup 6 0x42c3d2807f01a91fb60ad934d2341098e989907280b3098c979903300160a44861867f0636437402c90910eb21d5486990ef0aca0bec09f405984c64bcc819804721ba0a44861867f0caa002c03492f51f1a085c17a904120e618fc3f6887510f221ec369880906824bec101827306120db41ed8059262600d47765313a6263e323f6d0dd25e640cc10b90410c7e41cc131829121864dd41a086eb0fd94c4e03b931301da3ec23f6d0dd0cfe1954005806925ea0c6c97990331f1a4bbc33290b10c26118c87790d30a421fb49fc810f00f605ec80b5375a1ba4bcc8198217208218fc83982f504c6011c14890c30cfe1954005806925ea1fdc40592fb040609cc184836d07b601649778eeda162495412093f90575016602c867e85330e6408882d084c70a44861867f00160c6c2b6847525e640cc86e8299235a120c13142998cfe002c18d856d26e9098e7c68eeb1dda19fc00592f32066011c03482631f62437432a92f502d249c43de8851063603bc2b690d320e61bac2e884e285234bcc81990dd1f1a10a49bd802d006a00c401790b11ff63ec431a829927060a44212819508e50a46979903321ba0a6414893838a324dd214cd2f320664374005867f1dda3bac848875521de0bec290813f044e019c131c0830c6a0fe40e9802b022204b409781f7235a098c12f80a507320a64067537b9f1a4374226863d26f347549db536180ce4caa9a6c0d10106041a979c00b03b64bcc0338222a663185c01987bb0f72465c369886703ca4bec1d2822d10394bce86e92f321864cc47d88f8d00ae1134839934b806603b48fb9408a6633e3497990c300ae076c86e800b0cfe020c8398223052e033c06b86eb27a94bce0ed800b0cfe01a49798fb101064c8c11153138016020c034867f1f1a4c4c80b853921a64c5402a904126470a5c06a5315a7b23e32989cf8d00a64fa2979d0dd0cfe1954005806925ea3e3401981db20e603b4a04822904461fac9958341066201dc0299016a56b3e340c68179278149c6075807a903b18fc02a92fb04060afc1e38289100620727e4c63f0c2e4e0a421d3610f75144e005867f08720c6c9d990c2863701a498a429185ea04fa0a7c031261220dc93840d98086041a061c5012695016636c80d2801701640058f8d1f92014406190b1006a4fac03b87b90da60a4482080d92066087428940d99f1a030c858803500163f2402893eb00ee1eec4258059029e210c0ca90d309f203640c7901702d20d1c8cb811b052241048e281e5074a41cc12192e5062e0c6c40d880d05d1210e0058f8d1f92014406190b1006a4fac03b87b90da60a4482093f500b2002c7c68fc900a2030c858803527d601dc3dd91971096053c14890410bc618fc20390dd0906087481991c5048241cc9d48fb100824c4c010810501590166848800b1f1a3f2402882912082061c02c90170622210a02cc059256a3e34848818700163f24028829120820c24421d2e520e50166848800b1f1a3f2402880c3216200d49f580770f721f3c148904100b2405c1888169270d01660058f8d1f92014406190b1006a4fac03b87bb1096053c087819121a613e487780d900b24d340a7884302854ad60a7810f00163e347e48051018642c401a93eb00ee1ee48e482912082059c03692932185016606c800b1f1a3f2402880c3216200d49f580770f76465c0a782d300b1210e7c680c3216200d40058fc900a24fac03b87bb1096101c8cb814f008e01048198fb1012e471206cc00b1f1a3f2402880c3216200d49f580770f721b4c14890410bc64fd202cc1e505f640ca005cfc91f1a037c7c680c321621104861845721a614e480b829120823f2402880d90f721f243e781730352016400580c104ee41ca26ec0c1052b052c3d240d9818642c47c684412186115c8698539202e00d47e4805125e5030e0a7829120823e347e4805101b20a54869888b21ba030c819803305024c8c9e142818c2e00cc31f80510f761ee48cb86d310ce079444a92fb04060afc1d2827d0502206c3fd825881870a44820814f00920a54869888b21ba18fc28c8f8d1f92014431a91ad2542109424190c308724c9425580e31086211c8f584dd0f961f0c00180c3036e01ea14ac14f1f923e3495a90dd01c64de414a52b59f1a3f2423080df052b0a5495a8f8c852b0a448208f8d1f921ee436982950a27437444a9072852b1ee48e4814f052241047e4867f0c4e4de4992937b218503660a7804901b24374289933121de4fcc06c90dd029e0124289933121de184c14890410c7e3e347e48519084a18d481993b90fe20a529dccf8d005e465c8f681e521224e8e1699373832a04fa289c29120823e3406c90dd0c7e3f2421c930f0f721b4c14ac87f20e503667e48f8d01b200bc0a782912082222c8698295218619242259372852b189c0a7888b009211942128513052a163428fd19300da152a14ac14f0c4e012423284250a3e4ed404784a0829f0a448208f8d1f9201447fd8031277242440c1814f01ae01cc3dd80bb1096405c14a85e30c9218fc86190dd00da14e486993e5152b00c422b938a852b3f247c68051052241047fd8031277242440c193f6829f3fec7c693b92122060c148904100623f2402880e300e61ee436993f51f923e34028829120823fec01893b92122060c07180730176)))) (q (q (ReplayFast.packedGroup 6 0x87c113829d03d646eaa23c7e10355511639c942ca6f308ac9bc54438e46505aa20c8a5220a50fe2e590c29ff716ac3ae8ffb0edd50f6a1c87130e3650ee64a81370b16149aa1cc5b50b72325438d8c9aa86f1ed4a17543583f20c82a0bc3a9282d50ce2b585dea7d316e49f454318e7e1e2491e875aa85f4aa40d3542d82c2152aa15c4eb023150a6064829aa84f15ac8f253e98f1e4fa2a12c78f0bbd508e4529164a843506c0f38229043e194488e541f8b9202fc0d5541785d22044455876ea81b0dac0ce4ab3836606bc5594a87842a089a51fc3b3282e2a1ca0683e507a60e1c1c286d907da1e5c2e583d1281e1cfc3c488b9103250749a0834d057e28fc190865f03f2089aa0ec1e7283650663ba826a947f0ecc543941707ca0f4ca0785cb07a21cfc3c488b90f6220641c28a3f0ebe1d6c2a98713283650649a0541b83ce0bfaa0cc2bf0646051c0ce541786d628faa0ac3b321d550462748548a81b28fc8198a87282a2a1c51f940d06c20d9ca078c63282150563c894138366331aa06d411281a0ecc1f283d3281e318e2e590c3116e229c0d9913718c550361d983e507a6503ca06941183663322a07c1b3190150361d983e5070a172c86188b7114e4bcc0d98cc19982448409b871306012a1e51f8a872065502e2e6856b0bb5501e2a985de950f28fc1b58a86a293332c6418c652292430a543c7950f26172c1d98a8719960f941c283d31906430c45b88a7224244dc389871b18ca0c0409b8cc2950f4c842e583d1150e2cd43c55405a202500609b838506012a1e45e87e30f26172c1e88a87035e2adca0081ab280702d40825401828e4fd62b5819c950f22dc4538a87075e16cc3b8868127014fae99a84a0950f023c45b88a70fae0ecc1f2838527f64fd405283af035e448489b85b3034e1c4c9f58a86a7f716bc34193f9875e1dc29fbc13706014fd645387d7224244dc1d785b3034e1c4c63093eb82360c029f2c06700552cd635f86bd186d28fe0d68b3b035a4f9459e83b307a2172c0d78a3f27d62cd41f583ed21d60f4c5808b1d01a61e2c83c88b9103222dc1a383650e7e2c3c15f83a70f524fce13a8320966b4fac3c98b3f075e16cc3c588b7114e1dc43418b3527df029408353eb8d7a2cda9f2c3b3035a2cec3ca85df27ca2cfc2dc93e98d4245ca9f2c3b30f2a0fac1e98b1d0aa649942e593e51672405e2da9016a7cb0d1c9edc71b27b12cee0d98b3aa7b31cfc95a90c2a7a30d4439f90c30e36156495a53c18d464ef6052826ea77716ac8b253b98e7e0c8a65dc0bf19754ece9d993b7838206c456f53b3964e06b45d253a7836606c464b539397761a0c5d9538790060a12877c2bf21dd4e0e1e783d116f14dee1da90eaa6f3076c13453758d8a1e2a9a6c71d02523ff298ec2bf07521c748b2812122c345841745315916e229c8b25313811e069a97ac5ab0e361dba979c71b22414ad63ae923d8f6222e291cd14b218546a641088bca217216428150efa45e1e32875c3d507d5437688290c2a1a7171c861c3cb21631cfc3c450178b9a405a848c3a50b52025c839c129034d41062da85daa0670dac1f650178ac6176a7fdc7b111553ec639c87889f1b22ac3d887609ddb12042ce4ccd8c561cc430186aa90f3146c35a487387a206ac3c481470e720cfa3f6c205053519fe60c80971999153e1e9836107d1144e8ea8078821318849d4407f80a20384039405983064e943f3807a801719fc005805902120c6c861807f0c92410410d87ec80ff144c2a7867f0016042418d90c300fe4de23f6c00b0fda076c02c867f043e500c98e47eda06619fc08480590c524e9a2a7c67f0016042418d90c300b23e340168033006a00c401793db206642c47fd8fb12122074c10c83f901064ecc820854f202e14d6032910a82130164084846921a610e403f8535262a0164084846921a610e47c693db2122063497090728a6b0164084846521861ee4369853500fe002c33f8273052e41042f3c649040114d602c866f21d50a4642a8508821341cc858810921863e3401a80590cde10e403f800b0cfe0a443dc91c9263a4a4c8204291887201fc9808f8c84c74ea407691f682133e3401a8059087201fc00583fb00d2119c98990d30f761ee442591970da61f3c27c90ef04c640cc10e9091256a042480b82911f62121c9de84051ff613c402382fb021e050a148c059043241040e98f8d006a01fc0058043010600ac0878ffb01aa4e2c13985e30401042602c821d2122086482081d31f1a00d41f8807f001621cc18891a9080e05547fd84870212011c91e8fb084c73e3401a90d3087213e487780590cde19b433f862103ca102416984f1247101fe33f805900163e34027805300aa015c80b904121864eec14b821922ee0c6c232903326460584041939280b33e3486e92f320660164029805500ae405c82090c3042e4fbc8484059a0e60a4486190dd00b23fec33f8655001601a497a8f8d0062098c1a0887b0f76465c425831b0dd601fc23190b10c2a101c204928f25de120c7d8863f0a6a410203fd0dd0522430c02c8ffb0dd64fe497990330cfe1954005806925ea3e340188263068221ec3de88090f721b4c3dd831b21a611d43a98759009643bc848821705ee410492a81cf0c7e4bec10182410cca09cc18482bb0bce0f6c1b687ed202e) (ReplayFast.packedGroup 6 0x1e5480b423583f62d944328bbd105e2e9411a8b7928cd44be45c88ab218615e43b84b79868e1a141d6871d0eda22ac408836b06be2b7c5cb8121225d08d64328bbd03f62d944178ba5046a0f941ea83d3172e489439f8b78846b07ec5b28865177a44a44528801220a0dec1be8235172e4fd419e8739228e2ed25bccb7927061afc3c353f583f208145bc9383045a0aa49fa542da20a206c3c5822d0d6e2de4a10c205053908d60fd8b6510ca2ef489488a5220a0f2c11a5417857e0f2c38e834d0e7e0b9c3ad832103b6197c0fc822090cb07ec5b283ab10c94fa632986cea76f1e441f64865905e2e941da81fb16ca21943c9879117722eec0e18adf282e2e241b393b707ca4eb41de83d5172e2de49f4822d0d7e22dc45d87a910060a140fc830b043e089c82681ef2679505e4178ba510ca1e4c5dc81c315be0ed40fd8b6506d60f9498e83bd07aa2e5c5bc93e9057e08b491753b785520f941ea8b7897670d9c1f6486590ca20bc5d283b50b7e1dfc3898bb316f2505c9c1882f174a0fb44178ba5068e0dac1b2835f15be2e245cb873f057e1e1c45b88b9101e1ec417481810eb94e4e06990e297674dec5d24865905e2ecc43288b7276e2ee45d28793076a4e4c5cb83cb0e7e0fac1ea8b790f0e505e3628bb4a7eb1afc14253b790ca22dc4178ba503864edc56f53e98b8a42c29dbc3b5263a50e45cb4865905e2e9443287930f222ee42678bba90cb20bc5d283ed06d62b7c43285b903862ee2432c1fb16ca20bc5d28865177220bc5d283ed06d6070c56f48658fae0ed43c980970b62069c1f6836b15be04840918b8910ca2eda9b4c68b0b5e1dca8d7d10522a545062d791ae905f20bc9b4512786c6087a51fc37704860b9a417d3b70ad607ec5b2839f105e16dc5d980970b3e16e45de91af115e1ed40d3811b0b6a2edc8488b89276e24be1b4819e905f509c9db46618b9a17720fdc1fb07b64ecc0fd912703f628fc9b48a3f0cc20d1c0fd83a1105e4fa45de85b32282448445787b506c60da45cb8b89057e24bca0b91e5025216d45db51418e362edc499c5b5284d24be2b88bb7020e04a4989482f947e2eec9f7882f1765227e174875d0f6e227a417c4b91769198651f81fb0cc250b45de946903922ee441783bb126624bc083493386a650845c4492f8b7202945d985b1011e0e84497944f171224cc08d8129033e15c45db49338776069c3ec881105d20b9438981db0f0608a410f86a728a924be41587d7034e046c2b5819e905f28fc0fd942d177a51a40e48bb907761984499892f27ea51ac04780a528a22ecc2d8836f06e60af45dd946d17120afc5cb81592892065c5bc811b0556069c3da882f228151b60969456a8d7041ca3453f5a8d62e5c15f8b8927ea01aca26546b82ba4fd2a34d12703f551761089248a85b50b40fd83a3147e1984a2e945f176e4bcc4588831289f0edc5dd942128ca0aac5bc81e7289d50861a79421172d51961e283dea8bf15c488f545d947e50b40fd87690cc20f6ca2e857124ad51765dd8b890e3a0d4c2d98769176e1ad4094904f282e0aac15f8b7928922e5aa16c1fb147e4da2330ca3f27d219845de53e983f628fc1dd93e926d307245dc4661947e07ec0e48bb9284e16d45db92f3114a441433046958d3a1a5430646618b02160c1e286610f12430c39c8b970ad650b2498c713224124b61e287888cc3171c5da4235a2a62ed20fdca3f174a0ecc3308bb903862b7c98e8b97079617142d3873f0f1222dc45381fb17760dac0fec3ed07ca1e441c28bbd22ca4484979945c83f728fc3308bb9174a0ecc0e18adf038e4c745cb85c50482517c5de9369070a0e1c1ea8b7906d60fb40fd941d171107ee1e5873f0f1222e43d88819116e24c449683a7057e0d340fd87a906421c7c38c823503fa09d44368f490f7601ea9b4ca3f174a19845dc81c322862b7a98ec3d326d1198651f8ba507664c745de879327d216e45dd877f0e2619845cb939387a60faa330d41516f21afc9c18931125a090439f8787116e22e440c87b103f62e24119c36507d907ee40783a7057e0d343d482e705d20c843ad8233007604740fd86610f421f948e2531d947e2e94a3285b3075e0ecc98e932107ca49945bc938307a62eec35f8b970e7e1e1c45b88a70ee21a049c980a527014c7651f8ba5263a518e1af8b96a63b28fc1a38ba528c62b7c98e946786ca2e2298ec5b32639519651f8ba514aa06fc56f9463a8be2eeca30c36b24c9517e1d9836b26420f945bc9383070a0f4c35f8b970e7e1e1c45b88a725e6448489b945d976e1c4c9fb8b88a8b74eb48618b96a8b30d7c1f254398b8a430a550c73f0eb928fe0d68a3f03622c9c9d3856b15414fae8a692f299330eec9f44aa1835e2a849d3943927d632642ef878f07a2172c64d83af0b661dbc45291050f12430c39c8c7702c217342a585830bb150ee2db85d8a7d750e49f5943aa8a30284a28543b99360ebc2d9876f114a44148868c92a7d716e49f59458a873516c64d87130e3a50e438d943b18ad44362e483d12219516e1dd85b927d24fac64c9459992212e4649544f8452513c10f545783ce0bf2a10c2c7284151563288670a8a71afc3c55451813600aaa27c651046e19c4311826aa89b079c10f544b858e0c029f5c0a50d524faa2c6c58d0941512611b83d7040a)) (q (ReplayFast.packedGroup 6 0x18c32483f91d1600e40d18d1701da110403b87b90da64a549a6c201252235e298dc59b034216240d181d50cae00ac1fc83fb0c0a128c9a68d4d1d163a9c01c93a71bea086468b8ecf01da116402b863d0c2a01dc1a0887b263619929d3c3f91d1609242438960a63f0fe4745862100720fec7538d1708824c7a9c1c05700ed4d362c4859b07f2128c91e85890b360fe4251824b12c24d0624484851a7d4c7e02b8262a47b0fec1fc923d049e12244b0523d834234fc6a18d310c32085c10c8d3b19ce352401a845900ae1b9c31e866510ee21ec4258341081201e42788169030604f469652399aa235343088381072609bc69b81a10712068c69a829d04f2254c1258d3103a646840158d3f07f6350c031843f1169254e0d081a312a625440155225849634c28a4c0d722cd451e0d181a1234234fc016804719ce34b422c866510f60d048898183042e34ea889c1a300f601fc06b80cd1a5544461028363044d1a6e337822303a600ac0f8860c8d271a4c34d860ca20f18b43158522999717142d3881e998713a42b28524998308341114cbf85f6318a64ac3f907fa126a12ec7270e56183205cc22d017209721b8c5fd0be21cd212ec2a7079e1b1488a425784ba0dc412b4c93838e32460d98a52853f10ec2298f5c83f7081414f40b7816e07ec9d94865a3f6080a0fec3d110c907ee05b81fd03f64e9a641c39f054a320a640c37f06f6081ca144c638c6607da5fcc207043d0a8e1b1820b043d0a7e1518387053d07ee05b81fd03f606c45fc94270b3e16dc64885b9193616d464a868b012e0eac63188a5115a22bc42487b5034e32046494c83845a0962640c5c908f2319642984f509190406047810098c716cc1d581b10ede318c8b2943d18ad318e0d8857125e63252628c353069e314261cc205263e0a72558c15f03390de62dc9426816f07ec0fe8379016e2ac259ec5b916792e2635b81f907aa0a7259ac5a522c92ac61b58ab1181249945c44ab186d62ac459a8c39276e318c1d8934098c70dac98e83e5070a0ef49a083ab281e06cc2e5873f19921e2445b88a725ea330261cd413166b0dac9328c6506d6517c66190330b964eb43c98c83199648e49794ab186d60b4c55890330f2a1e4c66585cb229206bc89b83d3263a2ad4452837d0fc2441408280b510e52ade39182e8956306cc5584ab389de0462558c2d306d6331c9db8cc907a2172c558837d06f6318c89b940f114a4414a24878895630e9463f931d187232041168b00816f07f459a8ab3016e1af459a8ab0816f07ec0fe8b35016e2ada5ddc3b522e52ade5dd8cc5116e229c0d78a7b07aa44a455b8cbb876a2fc63c983ea816f07f40fd8379166a2eec11682a90b9a15ac5f880b70bbe1e4c6628ab7116e1a141d688a70ee2302e2cf85d897e30f441448803117633125ddc1af14d52cd61bc81fd03f62eec59a8c3d181632ec5ef86bf198a22dc45c880f114e20643d8836b197e2fc48838be728be4bcc60251078752505a65fd3ad226e2f9a65dc3d1187a302c5bc8be70e3a448445291af180530f63c99032966b40cc65f8bbb166a1e4c45b88a7225231fc61e82a9197531fe1b5920c966b2cd41b085cb221a430c63f4b35997e483459a8cc4997f2eec1bd839b06fe0ed41b58cbf225216cc45288af0fc244143da9107032e443e08d942ea20f051c1e885cb198a06ac35b86bf016a0a840b090c3184933161e8910e863f0afc18f4cbf998a1af465f4cc58b960f443c588b7117a1f5c3f18107020a023c05a81ab028e06740cb8571023633142d681a69977172c1e8822d0d7e1e2c45d8803051202fc65f4c078ae2177a5ddcbbb06d60ed436c8bbd8f2e0fb25ddcb8906d648340d98c39079a0aa411685cb0d7e1e2c45d880319760a225cbc3cd22212e260d98c0696f30f548804b3f8756424439187df11624da259ec79322e52ce62d78770966f0be43984b018e7e0afc917878895e3090c1724785866201ac8c0437986f207f40fd8785035a2bc45808b3f22522294882910d166d2c061e883b50f2643ac59b8b351602454c11682a9017e444a2aec3b107d10de60fe8379035a2cf21bcc1fd0b961e143ca85df24ca154c1a38b790b7216d41bc83590aba06b459f93db16710de61bc813f0d6a06b459f934d16712de60fe878516771e543304b0f9136448256fc75d247a1e22432d107035520be40d87fb04a91e160d68b3a8abb06b458e4379835a2c3a11ac81906f107f64178ba5046a2eec2ae834703fa451c56f41fd8aba0d1c11a8bbb105e2e945bc855d046a2eec4328bbd105e2e942d283470b8a1e145c483b128b622dc45381fc8f0b0d1c8b2834d114a2e5c88283d3263a0df41bf94490f121e149c186b72841157611a8bbb03f62d944328bbd075a20bc5d2855d15be48945dc85a506d617149fa88a5115622bc88288110f6a430c5cb83d307ca44041bf8b890e3a071c52a942d05da046c094819f0ace2edaa16c1db043e08149c18107285a023ca27c2db034d512639c8161067d4fd611a8bbb105e2e944328bbd0aba2b7c9128bb906d616948b28b89076207f2912d46115bd157611a8bbb105e2e942ae914783862de69328bb8913f4da48a881a68abb20bc5d29463105e2e9411a8bbb0aba07ec5b28865177a0eb439f946702421c7415f889e8abb15742ac8bb9176e) (q (ReplayFast.packedGroup 6 0x93c15a88071102465c44981e31a0e012c67b400987260e24348829d054209cc34d802d001248943f7861b238a1fa440489530dd20ad24a9c39307124524150400987260e24348829d05421a6c1c0826f0b3606842c481a32342128c004888581ae0332004c047034606848d08273005a002444286dd12ae254c12782b5100e202c4408341112601cc6c8816902da060c6de8e5d17b70cc493349539a7e11044a949578dba068c0d091a100ee1eec3de884b1012255a442cd511d1e093c24581ed040a085c5f48bf3069a39c2004c1a3034246840028885001201ec3dd87bd10961f144048bdb1aa24b9c7474bdb8dba255e15a824f114334fc30c9341080d00260298057034606848d08169114200240b38957066236540c18e6092af014c004821712ae14e40c1818d1b31002636e86731a5e00246de49578dba19cc69d8e5d0013093c2458008914336940c182171ce1221602b843912a622844428eaa92a710e44428d4291431b7412782b5100e22044498e7f110b197418347ef805a166c2c885890b2e48946988df901da1b7445082b5100e202c4408341112637940248d870e0249c4039843900ae255a380c1a102d2060c0b68de31b620cc40b346918d36221491289530dba1a443808cf701da2f6c3f78dda97b72214380869119ee03b41c0839304de1a6c4a986dd244a00b4450918517b6086c6f191470f7a20249d5514781da00b42cd85910b12165c8a3807724e2015c029818d265e36c429c8deca28f03b4912802d0b3616248a3807300a636c40b084a109122bca8a3c183031a05e46c38ded1b62012429c8de5088237a25edc02d0dba33dc07688a1045237c41988db100a62f6c03b807308b205b46f280491b0d2f6e31c86110dba166c2c885890b2e1ef41a0880910f626043328d63087211344abc307265d228631b865d0ca237a46f880570c22113443e47cfa5fa01da380c6910d3622144a992250dba078c3f488831012260444981a30e0203546b747018d3601240d180d5034a357a348c381072609bc34d888512a648942c485910b36165c450802d1a62339c30d91c50fca1b4c3488d3500aa49f2348c6730dba34c430d802d238a1fa44418691232e21dc3f287cf228e3524328821b268234ec69881cd002a005c1c0838f0092189c69682fd0c1a0b7c380895717b61b0c43551478c72199422c844d08c234fc6a18d47009214e48bb8d2d1a5e0c245f0c05302da4b1a4c0c27b01b60ad24a9cdf90c36354401681e30fd60d0441d89530092346c6d2859b0b2216242cb81a302fa01fc4adc0d51af9254e6a8802d1d1e122c20384531a3524660918af2910b1a6c02388851aa206946d248858b12166c0d181a12342128c34d8381072609bc36e8047034606848d0802d03da246412788851a0e364407689531c221fbe13c864300aa0ad43f7820092a7068c0d091a1042e086472e8e87030618e422f88a925fa49c2442c24f091618644498be117d2221413c883b080e102c0948d8919de086422c8d9c92331b7433981a30342468469f8ce70c32246469a82191a9218e48a34919834609e4321805504021fcc44486c701aa12bc695469b87020e4c137859b03420e242c481a30d36254c0e981db23424e0c01584a307f624644ad824f247a354469f8d431a6a48e414e86dd04f235244c7866f19ce11044bf495b87f616242cd84a307260e246a68ee31d163a9c4ad829d1c4209e404b898092b7190401c82191a2e3b3c076844100ae01dc37092fd25dd24661c0839304de254c0d181a103a600ac2fb81f70712256c48c49538d360e041c9826f03420e240d19413274e48944af8953053a075401583f926820fe46a684871d15254e91281a10346254ca1e931b1dc637d413c8e2103aa4c7c015531b92a6068c06a81a1034650b40ea802b07f24c6aa1ec9530346354413d80d51a554896a1e92251a994e9ea09869b07020e4c137859b03420e242c481a309460fe401581d5053a50a4a168953287a4e9c6a6543d8492093c6fa542da85a09ec13b8e24a85b166c2c885890b2e359c13c8d7ca853068c06a54138d360e041c9826f0b3606841c485890346392469b8e4d1bbe504c12884a307f200ac0ea829d1c12254c141941781aa35a234dc381072609bc2cd85890d36392469b93830942504e6ef82510912257a9c1cd371c920e041c9826f0b3606842c481a303a6468401584a31c720fec2458619007238f44b080932826101c41e8cff0f864e0aa09c44119fd4e9e69a8d2b1a6209dc12589528d374e9c2cd81a10b12068c34d824b049e34c40e991a10056128c69f83fb1a864d04374843b13fa2774a07c66f08dd4fd60d180d522ce09cc06b93c8a76747ec03b469ba74e0e041c9826f0b36162434d84a32682257a4add1030362256a4afc1a10346257c4b0802aa63725944b08919017e35bc2458d2a8d370e041c9826f2636166c0d0858903460fe401589630d36068c0d083f9005617e42cd8589281d4e9e1c0839304de4c6c2cd81a10b12068c6a693a70056074c2fc8df504924ecc745896327ea503e2508422a7eb0e041c9826f0b36162434dc69b0942257a34dc6070c02182c0d081a30d3612e44b653db88ca088a9d9c381072609bc0e98df51a9a09242cd85890802128c243895ea74f0e041c9826f2636353471083fb1d4e) (ReplayFast.packedGroup 6 0x18b4317862b1c72377c7288cff009a11649b984f122fe102441e87c30f5e47b471a80eb00ee015402991e6a6e7391467f84591bbe504c3f581e523da0b4c9b98e34a82720ec99653db8eea39629d5c5190a2e36341718e50a683102c0d181a1268200ac9a6c1d303aa088a9a0c40b1c8a34dc2cd858907f20fec71c849d08a2121c251c46f13b9102e69b859b034216240d184a3081600ac1fc8e39093a121c67f80ef020e235a961c057031a01e2205cd3703a6377c01b8381072609a430381d5094649840048623081610e433786af238e4f6c71e8cff00ae4b0c07787b900ed102e311840aa5bb250c0d889cca58707549b88e08a4c306840d192c28d370a7406a44a38d3639042518e391a6e33fc22b848724c236340c29357106e49c2930c0ef08ae00b40238ddf265a20f43e1927100ee05a40c6817b00aa38d48f3cdb90f0a382260ac18924e11a6e2518e39005a002469b839307021a6c0238cff04d2377c60a8e4d01de114c9eb932d1c7a20f429c87c31b72014c03b4ee78872119c9eb8e3c982b188c2cd85890dde19dc5f4c49d0d5d1a6e25180090c461a6c3778677238e0134421c1e90d5d1a6e6c684a31c7200b469b8e4d0d3633fc077845327ae38f442182191c111a6e02684a38012188c69b83930702012c0248269094611a434d840b881619c24a9c6230dde19c2421c0550a7214dc6dc8e5502da042c9d3831d02ab1f4c0aa469b9b1a33fc1c98389034618dc32586510c9e19347268e09053a38f472a805524c236e410f819324ce0c2494c87f7108a10c42589416894701246c68cff1c8206142518cff0c4610e420884651c7a479c96e8e4c894733fc720848b88ba02da205c6f51cb1002634d80091c9234dc2058e390916012c6ef825119fe00b40f187e90fd61f1c1a084a31c8a1224077845f0132001403b44a3809601242348d371c92377c1288d8d07020e4c137859b0b120e3c25091ab0912145c728830505c62fa2245ccff1c82122c21c844b08c2128a245ccff0092363472081850096377c91c81e28817002469b8e490d36102c128848b1bbd128e4218e448917011c773440b8b12166c20084a3001234dc724848b0d360e041c9826f0816011c67f8d8d12a638d40c18af3182a4ae60f68be8982b363420085890b2e04a460785670a49254e4a98d8d08020bdc5f4821d228e391422c8c0092a7363420085890b2e39442958952881716242cd84010946002469b8e4909161a6c0168381072609bc6ef8cff009a4ae4205813905f2303c3c18c151ca14ae667f8ddf091618640f187eb045220ec20384390882210e8c98e3c8817122c30c840b02d206540c78e411b72115c02980eb1085102e2458619027e13c4205883d0f5e078a773c1a51b1900260048ee71a2d48960d28da09dcf002434d8ee71d16353401692251bea011c95c8ecf08b24d04963934d1dc54b1ea148297258e38829a6c6e10c7214529a0c0090d363b9c745802d1a9a48946fa804725723b3c22c8d79261e1eec976c84b251d4ae674592b9087211048c98ea6a5733a2c9128df51b424ae43dd87b910961b4c9a093ab1d4e4bb40d1864910fe4d329d5d3ab0a6e002c10c821d1c4201f473653ab9b423a2c75f848726ad4d0602a92ed8432388295cc0ed26824e9c03b8ebf1b92015c9d5522581da04243f5834125723b3c9128ea700ae110403b52b982121fac1a080ed08b24c3c03b93951af201547719429052e3882912c1090fd620ec97b932c9dcf3534016804b009248946fa8d171b4203b495c8ee726824bb475f53ab8a723a9a976c02d274e372429c8ea700ae4bb215dc80905754e9e029816d00e54d060c2845d24e13b9e6a680ed0f761ee43de91970da6472440491c528124f142f1860f0c3e3b3c7368ee7274e3afc9a08ea7255e086c36c8e21056a015494a8273285235e29d3c59b0b12145c250841ea683015c225842ea573345c076804b1bea01246d0802d082e10549a087bb0f72465c8e491c503be502430f82d31d9e3b9c23284691d4e3afc95c87350e0a3baa9a0c43900f601dc0c280571d7e118c753491987020e3c607812912322fa41b482fca5cf020406d809880130e041c9826f0012339c127859b0b12128424480f5229122860d28cee80131a6c97388a11a8600246a493a70dce00b40d081a32342011c69680fb1a7e116430890d5107a212c3e1887700f619940c2863b1a8e14dc6ac400980124b9c4508d430caa1a6c2cd81a10b12068c25086e9274e46840238d3f268234b48c784671986351c27d8d5d0de633429d3d2e701f61ba434d802d244a34c430d93a70fd21fac404834105760ad413994291a56070403f48a1a5ce002434d93ab1a56111c01680e100ae01dc3dd884b232e2284698861b274d228601681a10346468445053ab805a111c9c153a7a44a4714698538380ae068c06a82971a6a4c7e32493f4a6373a1c9638e10a5cf12242cd8589094203b41278381072609bc8a452c780aa18fc9fa523d8872117c18d8ea2a4731fac1a09270a293041c5364c158e36305274fc44708ba3a7a421c84300e5451e2c48597025204846078af30ae614925f9c40712af20dc03b49538a02303a442c1a326451fbe6f880470d2306946ce400987260e2434882a104e61a6c0d18009110a346c3f78ce69127465c40347ef8dba))))) (q (q (q (ReplayFast.packedGroup 6 0xd049d38db18a7236c277fceff25da21da77fd30325de18ec29b8ef49ceb1b6407d8dd10342068c3788dd70f76212c70291a1251e3a6a6d8c1a1034636c48d0928f1b79375e017930f00ee015402985391b6a22146b04dd1849250249a587e900a2014c40482b504e614e4a148d608f9f03ec36c8d470f0b1f3c6e88d310c2e00cc6eb834110f6199431d85370f09375e03b80531bad37463e783fb0342068c0e9862f234200ac69f802d008e34b46e893a71baf14e46974dd18f760d04425887b01864c0c9778d551aa218ec31f86771ab234d438292008f9f06840d18d431ba218f402b91a11a7e00d43e792ee9ba334c46a18b3780ae4f5206dc08101b61f3625892d6825704ac683804d1a1e339c0a786eb0a2a18ec31e8d230a6e342a095cce7029e00241c981a10702068c8d0826919ee09249ca8d1b0cee04ac3788d26825718b41fc81a103461abc3758c0912da1044015404d829e00241c981a10702068c026812b19ce341c31691a104d233dc9ca8d1b0cee1d4c68f8d270eea1bc435642f98caa4622095c14f0aa600241c981a10702068c3ac87530e9a0be48d082690f0a04ac6aa8e751bfa4d2c9ca805500a23bc47148d7f06664caa3c2cd591c024d2c9ca805500a23bd471688851b0104ae0d181a123420fe4095930d1aba38149a5939500aa479a095c1a303424684290812b1cf6357470287cd24725022095c5210e0a068c0d091a10c5a0e041c787750e620bf43c286d90de22cdc09592e10f9b06840b4817b030a360c19a8166825718e42cd85910b12165c3dd83410f9a21ec33286171a62361c01793d7030a04ac997810b0a8a36c259bcd511bf23694a04818524711e1631683f90342068c35686b10c0e44b217cc5890b2e39747498e9b05f23a5a026c553001210043ac87530e9a01342c485971a06347c6938d2305f318ac98687050eea2cdc292404d8012053c3a687530eb2154c01a8dd1009a20d442586d3239221dc98182f925de1b646eb8785182a3bfc7574f039e06195c3298e2c9e073bd432d8e248f0b1e1432a86591de9375e02a8201055a01da17cc14f00121d646e8804d109621dc981874d0ea610042a985890b2e18dc31e863f1bae148c88385251dfe1e1417c8ef51df239c43828775166d3bfe2c885971d66385438291349baf00246eb840b0f0a0be63788f030a8a0be26e8c0350e9a1d4c30a87bb0682212c43d8409260613c46eb8dd10c6e18f431f840b07f6482c3788f0323ce3bfa905c0350c2a1024278840b07f648da6e8c34110f64c0c01a86150f76212c20484f11bae1ee48e492ef182a1b646e8840a9baf3bd477c930d1de1374632a867707f60d0443d93030f721b4c3dd884b0c2a48dc02a920b0401305602b842e8f0b068c3c28e2d1dea3564991930f1b011e162a291891aa2504c6e642f99bae504c6ae404d806a18542008827081213e4278804d182a34ea026c2f901da49c403b8169009a015471492c91b11013617c80ed00ee015c938817b02d206840d181d5042e1e146ca804d25fd0be66968d5505f204fc0b4818f00f2014c69747858f0a04fc17c8dd0a683011c0a152ff87f600aa889c035031a49c48895237806a4a7c2038409090613c491b91891de148de31591e71dea4bfc78151e78c561c149868ef91c62396633b920088173acc75b930d1d5d053e2058e4523ce053c3ac8e34894b23a40d888f4829f102c72291e7029e116c05b85530342068c72c84a5005539661fc83fb08e11296205934c829f4d048f3840b1c8a34dc004814f1c124ffca2f802d02d233fc2309271246e1eec71c91970c5a518c20a80b6829f517c0168169068e34dc31f8e591b72063c67f8d8d08c20154938814f1c72012c3a684a51bbd4d068f3840b1c8a06849a08167066a4ffa9a0d1e70342068c6dc934128d20fe4a33802b03aa3822a34c553034216242cb81a31c724d546c6852509f605c448188ff00554d560d085890b2e04f49aa813aa8cf102c0fc81a10346505e8d08222a68336e48f3840b1c8a34dc00493411c12396672c846119fd396631f945f0aa634dc1c983810b12165c3a68e55282e199436c87531ca2396431587050eea4c34398813905ee1494134841b0d61505e43d834119fe504e0bd9270a7ff1d3472a5341a68238f432e8e4528be00b46dc85530b22165c67f846102f64ffc71c854b246f085c9388ddf0f76212c8cb84f90812079472884f105a618ac91b53ff80a61184a2f802d009601246ef8d8d26121eec8cb81e505c639443a68e550e0a4e8e1998744a683154c2c88597085215228f3c40b1c8a479c22f8cfea3cf102c722934128be479c0168e411a6e002467f941327fe505c9d18e34a8bf185430b8e390096377a9d1c7bb232e212c016945f1caa4eaca318e392746011c6c680c31ca21c1417b8734a74700b46ef804d27460792a31c02d009601246ef8d8d03ca0b4c17192371ca14eae8cb884b005a13c42048e390096377c9d581e4a8bf0d0443d87bb109600b431d86650db21d1c7288e5928b613c428b84091c71516e3ba8393070249ec35a943d83e609a2a0bc7bb232e212c01694171c72185420484f1287a1d3c72a543d8eaa39449868e58a82f012c0248ddf236e3632a09c05700a638f49b9c5391b71479e9a0802d002a005c720840b1c8a34dc00481a30c1e) (ReplayFast.packedGroup 6 0x19dc02681091a92068c0d083fb086e0754015814f07260e0431691a104d237c40e68249001a1abc3788ede801b01246ce8d1301f6352401684830822106c18d81031aea29c4463805101024b9c08f800c821310dc00483930702188c08486770dde086413486af255e471a084c43704364bdc084413988ba114c7414109a33a068c0d083fb086e0754015814f0012464c2338dd702121bd46ae8e7b1d96063497087bb1dfe212c74d8e05090e011c9ab8dac8213053c6eb80fb233a10dc09c8d5d1cf6042427cc18700f504263dd91971d36042410c8e048273375c8c984670b3616248ce849d034606841fd843703aa00ac016814f0012165c6098d3b1a7e351c88987bb109613e46aa877528b6333409c85249827053c6eb919308ce166c2c4919d093a068c0d083fb086e0754015802d0012304c72e8c4125c21eec8cb821907260e041348de50d6247b43ba8e929827053c1c98381090e4bfc76186e3043209a46f6824918254bfe243802d029e4bfc3718e7122261eec425932d26ae37e40238da4a5ff00240a78393070208641348c130d6209243ba8de30eae37f26ebd19308ce166c2c4919d093a002421b83930702340c6878be91a4e1d5c68f82190eea09a43584c419cba06347414c359b3206346c74bed99de0e041c7821b1a060bf416f8bed17d31bd469344379bae4bdc6eb83fb0b3606842c481a3086e2fa48d0849d25fd2fa60048dd7086e1bbc33b86230b360e4c1c0858904d24bb45f44437886e33ec6738dd7029e0e4c0d083810712068c14e8d1b04f21b8c61a91a108ca09a467b824917bd30d6673859b0b1212746838487186a19bc6204437829e03ec6eb80090c460fec2cd839303420e042c481a3086e34d402a946728c6127490580770f721b4c93e93ff1aa1518ea3384371a6a01540a780fb0342068c8d094631cea354403b91fb24f9519e21b8d35029e03ec6eb81a10346114c22e8d3f1a8e4684a31888b0a7239d46a88d2d1a5e05b497c44379bae4bdc21b54639bae4bb4004541788a6384297cc05525f249f2a09c4531d1d4bfe0048623072606841c081a327fd10de0a780fb1bae002431183fb0b360e4c0d083810b12068c97f849d086e4ffe33b86ef0d5e09a40e9918a886f00bc1fd81a103464c6c0e9802b008e10dc02a80770f761ee442586d324fa3a3c6d2848726ae4a6c7614437a636068c0d083fb03a600ac023802f0c9e38446c4848727aa1eec4259357086e38629eac07b274e4e560c28db50a72386298dc02f263638446ed9323821245bc996531b805e015403b87bb0f72465c369927d1bf2042474752ffa33a375a976c6ef255d375e026814f0342068c6a48d131c3a375ca0b8e869baf0154076802f090e114c03b87bb0f72212c36984070bc621fc1008dd71ae94b5e0d0804705ea065409d52c99a6a389470a80db1acd48e614e9428a41700bc01a8d3ea2fb2fec0d98b62a25b0f7473d5107a2fa1ab277fc7bb232e042474d4e75806600bc6984db1808e32fa3e7c6d310fe35d23e3cd0b087e341a026c0090f9e19dc0268439029e0e4c0d08381071e165c0d18cb707f218b48d082691b62339c67b8249006e5024222845b01ea1fa46858d0f0f8e195418d8ceb020614dc97388c50906183420f86b30e4a1c426d8c45f00991f3e02681a103461f3c8d08cb788be114468347cf809a053c0d1845f19ce346c67b86e10492502407a87e91012260415a8ceb04e6041c06547858f7601ca095cec326063a0a026c14f0256013400480fb0f9e351c37587848f9f197c0d081a3196e46843e7884388de02da3e7c59b0b12068c0d08cb723421274004862f03a61f3c1fd802b1b6219dc4214dd784e650a26d8c59b0b12068c0d08cb7234212740a787cf009a197c3758db11d0611d42438cb89b63053c09580fb196e1bac0d181a103a60fec01580470b3616248d0849d03b61f3c0048eff1b223a3c88386390cca184c7498dd70f76212c6d88e750c5e07b40f486af0c06159c39a4e75968e07a404b8afa9b6305b46d84dd7805e4e9c6e8c5391b7932de0a7812b01f6013465b92391bae44b43758dd09baf053c09580fb196e48e40268ded0dd6482c0a786eb009a37b409580fb196e48e43e78dd70f76212c9478de508c62ad418d8102996f00bc0d1863d00ae47ac9a593d725911f3e0a7812b009a00240d186d901f61f3c0178cb71cea48e431e8057166e47ac25492c9895637e46b193f501aa0a5c6ed52398cbe166c2c885890b2e4cbc9a5939500aa01440298eab1c2a35c46e0932b066208a291bce7f166e379273ac02f01f6197c2cd81a10b12068c8d0849d08de39d473f863d23d64f5c2558e8f1ade4c8c98d4e7583a606840d1928f090e145441e89dd0c7a1f0c01581ed24e2011c63081211b2932de0958009029e01343e7865f0b3606842c4859703460fec73a912d1bda074c8d0802b1d06127423a8047251e121c2928d99107a32dc09187c324e144b69a5939500aa01447618e19110a35ca73ac009029e013409587cf01f61b646e88e75225a482e6fc86390a2a379423180b6a3cf02443d0512d8cbe00240a7812b009a1f3c73a86fd0db203ec6e883fb0b3606842c481a303a64684015849d008e3bfc7478d910c72441c33286131d261dd431781ed03d21cc430186b2a20f00bc43b887b1096)) (q (ReplayFast.packedGroup 6 0x68c02b84a9095637e46be824901aa01dc13987c0848b12b46a141558342068c73a91a12415047e01c800d023e350c223814f01f60024026807523d618dc32092ab1aa1047e01c80050906053c026800d00ea0024243811f1cfe111c20a814f009a003403a8005090e047c12280391cfe111c004824d0dde0552126c381072609a40e981a1034628348c542458012053c36c86e323fe3a3a08fc039005e053c07d800509060134006807500120e4c0d083810346468413492df023e19fc37184cb1bf23aac02b91eb0bc6098a08fc48325be068c0d091a101f6188c2cd85910b12165c122932f1d56092404c811f100e19bc74f9197083e4ea428b84a6848b1bd40d181a12342111c08f82491c09047e3378c0280730014241814f009a003403a8009072606841c081a319ce342c2438d07234209a467b92df0492346c37184a917d23062002c009029e013400680750342068c0028ce7023e33dc8d08d07007203d632592aa8073342c21d803901ea068c68d86e30952190406d824519d6213c42680d51096221c1398271080d047e1c0839303b609a40028ce7029e0924004804d001a01d4311859b0342047c67784110dde192c96f91c7049a012433891b3027a050c27ac369043d104668581a10346346c2548c0d12c6259498591c6823f0e041c981db04d2339c0a7824901ea0034685804d00ea00241c481a30236047c68d86e3095229bc5f6869b0205047e1c0839303b609a4673814f04920024026800d00ea188c2cd81a1034619dc377864b25be1ab48e383f90ce246cc23484111a1e00ac4b384fd1a4e1dd468f40918c46047a002c009029e013400680750c46166c0d085910b12165c0d180fb012210e422384531d3e350c73f888b234236549978249000a0264755811f8dde46ea04cc1a30dc6260415a92911ae10016017880710161f148cb83410132077c002812100e502460a780fb009a003403a8091023e350a256c4a91aa1047e02b814f0342068c08f8d312342482c69f80770f761ef44258851080e09142f18d5123d610de25593831a55047e02b80090c46053c1c9838103b600cc13480770f761ee43de884b239221449ee8d3f048a354437792df049a34d4992864927ea34aa048c14f009a003403a80090b360e4c1c08589005e047c0ed88c704d2024424e8e7f082b4b7c0aad3d71d1d0246048814f023e0e041c981db04d203ec006843714da257c600810300921054607891902aa365221bc3f907020e4c0ed8269029e03ec0d081a3086e00ac08388c4894f187c757443787020e4c0ed8269029e00bc07d800d0092104420d8a6b180a040c0aa8d95024604a403d87e703bd055601781a300ae4f5c13180770bc61eec8cb81df01aa4fd40948d891b4a0814995411f829e013400680750012166c1c983810b2216242cb815504d24cbc02b802f01f6188c9eb80771bf21ee437792df2392471c126811e82ab0244017814f01f60024026800d00ea166c0d085890346468424e81550432087470a8e6100aa01dc3dd87b90f7a1f14369880925ce49f421b4155805e053c07d805723d2015c2cd8589034606848d0849d012200bc0a780fb009a003403a800902aa01dc9eb87bb0f7a1f1440492e7086f08640e981a103460c3c33b86ef0c964b7c36881e903ce09cc015899906a60aca0aac02f02a90c3e2cd83930b220e242c4859703460a744ad42458dc612a426f415580ae086410e8e0d264a19249fa8d6a823f015c187409182aa1ee48e487bb029e0924120802f0012013400680750c46091408f93d7012237e437792df238e0934187cddb264a19249fa8d62849b0fe432581a10346075401584110ce102469eb83f310960904017859b034216240d191a1093a4b7c74784070bd218747788db10122369208fc84b049209040d081a31bd2468473f83f1080e17a430e8eaf1b623654048c091023d09160a7804d001a091403a4155829e0924026800d00ea0554122c05700aa385410c8de882ab053c084c02f260101d62cd81a10b12068c6a48d131d4600bc07d844707e6015c0848075049237c40e991a1093a11bc74389db13ba024401580471b3a047c3dd8076823f212c3d2811f080901d66a48d131d4603ec0848057088e00bc2cd81a10b12068c0aa8df103a6468424e846f1d0e30044ee802b008e07cc6ce8c61024204a403a8837080905560848057088e00bc0d193d700ee098c76987bb0bc61f149738d7527ea035414b8e1c8213015c223802f0342068c2438e87234237c4124807704c61ef42f1880923d612ac25c92e91ae900360268437021200346a481a303420fec0ea802b00921a42006c14f009a04240068ed30dc6344c07d8d49034606841fd843703aa00ac0168e8708a6121c4638df1008e36743f7824d048a304c6e2805302da055403a87bb0f7a212c4288217080a137c73484ff09ea12b4253830f061a208a609c1a303420fec0ea802b005a35244638df1008e36742438453042e39a40c192e10f76212c9ab85391d750556029810b02da055403a47ef829e013421b81091a92344c7438453090e068c0d083fb03aa00ac01688c71be21fbc0238d9d0b36162424e8c01228e4ae23f7c1a303420fec0ea918a801b053c02681091a2635240d181a107f610dc0ea802b005a003474387ef118f114c991400d8012) (q (ReplayFast.packedGroup 6 0x16240d180af0152011424d40bb8b12068c00b8c95016100e60048d4d0342068c0e9804303c6388405d84ff234200ac74583fb1d4e018c32480391a2e00d49fa4039801235340d18043034213fc72481d300560fec75381e31c420e4c1c48d79053600e227fc4ff1b92256c72444ff9c92345c05d80fb09fe05cc03d44ff83c6388427f8ea70176192402791d492b713fc75380bb03c63884032926d1af113fe02780bb03c63884034806d1a2e35e46e480e309fe3a2c01a8e4904ee47c403b8ecf0f721b4c0ff8311043a39b227fc06d00d2345c0278d7901c6372405d81e31c4200246a6804309fe3b3c31f91fd1cda392413b88950dd61fcc3fb880906820ad403b82410062495417a8da089ff37246bc8e2107260e241c78465043a392414d8e6d067609dc1888c248177078c71084ff009e345c223845f08a6117449b8ea71d9e3a2c75f8dc900d2222c6bc8da101c600c410e93a7017639b227fc0091a9a010c0e981a10346468427f802a83c7078c68b44ff87f63a2c21d8ea683c7078c0d081a3088e114c7538e8b00de46820f1c1e3009e019c037806b1af2345c7538dc90956038c27f47a182f201ea27fc217043239b476781790c7a48520f1c0091a9a068c02181a12342074c01583fb016e08642374009811e13fc6bc895b12be1e8468b80ef09fe35e404789631d9e002402a81f900d2019410e81e292c7345c077802f00aa01dc3dc91c90f76212c3d084ff1af206840d1863f251e3a2c8d08069085e3a9a3d0cd17005e03bc27f8df50f423b3c22f861712c6388402a93fd00ee4d2c998496389fe35e4047806700111e8627f8d79011e1e844afce2100ce00123d0cdf50f423a2c4af895b9a2e023c4ad495f9a2e015401780ef00ee1ee48e480b7118f11949498ea68f43345c01788c71c9113fe68b80dd016a166c2c4808f09420e4c1c087a1000a09bc081806f09fe3a9a3d0c08f0f42256e2cd85890942111c22f84531d4e3b3c7458627276a003c00447a1810203740288e210f423724017930f0f72030413b8e488f4338840288937261e1ee48e493251d4e256c369820306121e824adc6470a8a3baa49bc44708ba3a9c29c8ebe8f431ee48e4805103424c94753806d02ce1514005807d1cda063c91245ed8506190c25791f88183073c3e486d3040207fc06085ed02961e8248cc45f0c7e4efa479c8c5175206b459548c5838206c457148a184ee29f227fc4ab09fd224e06b80d0910f01a4a144863888e48f2427c00f01a921369998406906f06cc5d348238c221992405c06701a9201e0d68a5c8fdf16cc9fc47e7895238f23e2c10701a11f060b992f88da339142268e3c8d3713f4348c4af09563aaa33fc937138606f450345e991e606b44934515895e354227fca6f012e2ae227ec59b0b2216242cb8d7d095235c2256c44525a5093612681c903622972253c1a1251110de44982b48823111c9eb41e39c4237247538e6d0c92111c8fe40f181d600140278cff19ce03c46758067082210dc68b824f094e12b400280f119d6019c67d806519e610440f1821d1a060c446738cff086e345c1278381072609bc1c78389067603ac53380c917ba2fdc15583e517dd078e0028cff01e233ac0338411086e013c0758d1719ce093c25380691a1633ec3248cf703c61f94369820104e6034c256c6f31a4d129e67d8cff1a361b74244443799fe10dc25386e31a35129e20884370db247fa21bc411000a03c4675806900ce33ec0328cf319ce33fc2c88389071e165c253824919ee0874681833b062210dc67d8cff07260e2468d829d04f22fa461544a7800a03c4675806500ce33ec0348cff01d6013c2c885970912346c21bc5490822024421c8436891309e4975927c886f104400280f119d60194679806719f601a46858ce719fe03ac2cd858910de4db46918d1b0c9a1bbc33b88631a0e12742438abf01921b42208c00501e233ac0348d0b00ce33ec324806519e6339c67f80eb009e0074689841104f2346c375844510de14546918d070ca610dc33b88711a3e184c9c4443799fe339c075859b07260e042c4826f1a2e1284127848922911046675806719fe344c1138ceb00ce33ec02780691a16192410087f3101210dc68b87f1232e502467b862f001e104412081f705ea2282208cceb00ce33ec02780691a16192410087f310121bac15a40f1800a03c4685806d19e633fc0378cfb04ee0e2405a83930536104221bc24f0dce0ad2078c00501e201ac67980b501d6040c255841583522962208c0b501d603fc0d48a4c81e333ec0028cff0c92339c04080eb009e12ac9a140eb81e234dc0758cfe81e303dc0788ce684e306b451b424d99262aa2122c5f70bf200aa0efc1ad0382070c5d64155888a114473f414f9cfe12a4747411f8366274204ccd7504ee387203ac43b1d0d01361c98389247100e625582771305003648581ad128d001601c8155000a053c026800d00ea002408f84b50132077c2438d43086e09120efce7f00ae12a42558e8f1ade19dc377864b0da20a5c98f8e108133001401c8155023e12e425a814f01f6120c026800d00ea00242cd839303420e042c883890b12165c0d183f9234209a496f8245049a4cbc7558249013212bc403880b1ae2465c1a080d503be4b8414e81d5005604840248d94849b166c2c885890b2e) (ReplayFast.packedGroup 6 0x48dc6c88265197e026474947c58b3616442c4859703464cbc3e28e7e90c7068c74787c51bf11f260d18d6f0f8a358a368c30f00e200240d18e3d1c9a18f408586d10d2300b43e4410b9c7a0754033810b0342068c016803500560fe471c430f80e200240d1869100aa18fc1878e3d1c9a228c6b485e50fce47ac3e4c035006638e46ef87c5892e099405845e580aa003c01693f4861f1a4402a8071011e17943e2800f005a010c03b8df905020c3a3e2c5e51d5600240d186eb166e37e413280b10d8f02dc24b846e8bcb18fc02a8009034609e4370927d116a12243f987f70bca1854120888906821b1c03b802d0162125c0a7469180e200247048e151c4a015c3708b371bb618bc1328043044e07dc17b8e290133184c93f407180e20264062410b8fce47aa062c00507260e24033829d0f89026606280090cee0014038806500ce0264431810b0d223a8c70e8dc510de4fa476d4691813201c4431800500ca013c07586910fee0d044228077005e350c697863d26d51a4604c8071018a218c08580090cee0014032806724a24fa43488e151b8249bc7594691800a01c40328067009e03ac3484207a51a3952085c00500ca019c02782730192042c7518e15040e4bea085c005009e03ac1f9810b1a92387401786492791042e002804f01d6081c97d8e091a6a36d49a586eb005e376c4708ab500ee089c23987b90f7a4b5c4048d89056a042c8f34207800a013c07587f7068201dc03d802f17b903160048677000a01c403280670132013c07586f10f922b3475b80c504e603242238005009e0264038806700ca1b6475b85f51306352469a82070c7a4bec38286d31aaa21d4309866493071b64002807100ce026402780eb0b36162401780770f721ef436988090446260c24e846f155e025c15a8e4525f638224c1c0b7000a01c403280670132003c00485910b1211cc11392d7180a46b435181f706d217744c14c058ade15cc4c14acd800a01c4033801d003e0024306862f04451f2632986911d46350c70a8dc11d6600bc22f93b324dd1a46103802f0d22111c70e8dc510de3b6a348c44d00ee1ee48e486911b6a2b346ea46918c6e4daa103cd491a5e34d46ac844d10dd03163e280718132001402780eb00e23a8c71e8d711a86020422f930f0f721b4c3e493051c2a1a44062827b040e3aaa348cd711c7a350c22f930f0f721b4c9828e150d22081e00280090cae081c92886f11d6d1a463488d7080e3001402780eb00e21134606806b180a00bc03b87b9239218f4027842e980b18f42268d2b27da3012606c44d181a00bc69b8d2b24da34d2606c0050c7a113402780eb23ad036e30a840680e3001402780eb1c8a35246ba802f088e01dc3dc86d300e237140358e1d0c9221fa038c0091c8a35d46a48005088e036c76980eb0132051c0388657181a09cc76f8c0f8cee1bc43674c0d888e013c01780770f721f2404084ab0189258e9a78ed690e3358c96d8df88da31b4471e8d691c8a393431c84b1896247aa04cc00500de026411141a98c8649f410082831ad1030670e8e252606384204cc00500de089c1c4806907260a6c036804f01d6040c43881a90132117c6ba409988be35246e28e1d013200bc040845d01823aec3dc92d7274e36720d4c06900da01bc02781a91a9237146ba8e1d0132258a0d4c06f00d206a4a16843514f506a600e80090cee18bc00f86550c1a01a4036806f009e1bac0d48d671ac234ac31f802f00ee1ee41a086d310f649bc3328d810c261c146bf41a980da01bc2c88589180a1eec3dc884b0da64c1469a8db5251e384405b81a902e6118c51a85d906d60932602c07b261e2f72438c389000a01a41c9806f053601b400e80091c1235a47228d371b7218fc017845f279a4c3c72687bb0f720d0433b865510961b4c43d928f24de38e472a88711ca2184c33286d90d9d30069648e0897ef17643cb4bef8a421d4c6fe4983a37a260a20ac0e7095e1052253c049094d2fb636f8cbc97bb05cc6974a7da30e33ea0cdc1610335047e0d8811e94d724ac0e48946940f363427d8e3893b706bc4a149c3835a296203ac0751d45266691091c29307178490b42458342068c12249818702162435886af0c561dfa4b2c1a103461814303802a92c700bc987808101821ee20ffc647225501fe13b8179062201fc8fd81fe92bf0e4c1c081a3015602bc021826a81770104054403981ae47aa004c0bb007200246a68393070209ac08281e292b706840d181d500de00aa49bc4652679231e310803f09ff47dc8e240bb9c9200e46fa80091a9a166c1c981a1070216240d1826b0176078c06b8d17006613fc03488c7016200ac24d81d51c42256c21c8937063637243e08ee292b7015401c8df5006600246a68393070209ac0f180d7016e01dc23283411d9e21ec7e448c789fe01a401c8df5001235341c9838104d6078c68b803301ae01140208e8b1b42114c310817d016e01ec3dd8341109621ec54a8ebf08ce3b3c96393031dc513fe01c8df5001235341c9838104d6078c68b80d7017606840d18ea7088e02dc27f8e2103aa019c015804500823a2c2378da10c42016410d8e6c89ff00246a6839300720e0413581e31a2e111c05b8df50066035c2cd85890346018c32493f500ee003c3dc83410162472443d849b118e3f2476741e38b36)))) (q (q (ReplayFast.packedGroup 6 0x10e495f84531d0d000e03880031c8a049474380350326387415c8ea3025603dc324805500ee17943e787b88257000c0c98e1d00aa01c472281251d0e00d400480fb025601dc6f887bb0c5e09940fb884b044e0bd417b8d9d01863b5a15cc0030326387402a80711c8a049474380350012068c15c800f00d203ec0958d7500ee37c43dd87b904ca212c36980b1252a120c99b42b987f6000c03881a103460ae46f8869183a6010c01542b980e2064c0018e1d1c8a01540928e87006a1b1c03b87bb232e212c310812b0812079402081291b39064e00180711c8a049474382b907f6256c0378041008636746f886210d8e01643488e6900a637145ed8169032601ec75d87bb10962a52363c0d701c2459c6ba4691800601c472281251d0e0ae41fd895b008637c431080411b3a00d40048077118e1eec120884b232e101c20480c303ca120c2788ed705a602bc31587350d6a180c3ba86af00de1bf4199c88502090ae60928842825704947438621006a068c07d8077118e1eec120884b158a02c2092c0090342068c1fc862d008a125c95f842701624874120826501ae37c401981251c3a07544ad802b1d46013c03380771aea1eec3dc91972392471496d928d0c3e3b4c76d8f0312c5049601980d700aa01dc3dd87b9232e1b4c8e285e30c3e21fc1008ed71aea09cc28b888708e5032e0708076818336340708d5e8007000c03880cb0d22003c02280410086030436386d10dd61b8444287c90c2a049498192ef1bf2369431d80591dea39c4199923504e604ac41c883d10121f0c3d782b900f607941ed8169232904ae413853702550496007887710f6212c8cb8341081201dc03d805302d204946c18bdb0a7230d2092c1250e011f266f28d910c2e3a3c31c866510ee21ec8cb8341236e01ec9d38e5d02d22f6c6de46e18dd6003c02286c7008601041fd80090f9237946c88d6f0c2e014403b87bb0682465c43d81e50cca0b8c31d86391d263a5c3708e8e8f931bac00786c7008601041fd80090f9a46e42418105015e090440e87bb0682465c43d886726064bbc6c3863b01861f2240ec07700f601440be8d5e8f9b20f442587c310ee01dc03d92ef00a2014c0b4863b1ac2360419c9266824b04940f247c99bf238046fe86e18cee1c1431592008da31a44a2f80710086377c0228e390196003c36380411b1a002405b817d08ea01ec3dd884b232e4eac06181e51ca20b4c9ed86b48d8f035c07d828181c6486c6b440c18d22003c06080d701f6038c8c640c180e21a4402080cb0006030403b807b00aa014c9ca8d88818301c434880430082011400a80cb0006023c1a0887b0d8e030402a828081830d0443d87bb10960fec0048e091c2203046c486eb0cee195406192ef1c5218ec3158e2d0e0a1832140c6170f76465c0f28867074a0d0443d87b90da63f2448c92fb0dbe08b4140881c8d8f37946ef8ddb0c2a1bac31f86648d23032c00183fb00e200240d081a312b61b1c24184970d221b843e680770f761ee442586d30da246e46f28e1103a6225401580690f911f360d081a3009e015401581d31bb51b8600183fb12b6076c11146918012068c06b80fb01521a448b786d08d8f000c1fd895b00e200240d1830f8162099411140cb80060fec0388009034600b401a80330062256c065862d092e4afc21380b108c609946f68bef1b0d032e6f28d910c5e09940fb82f5044d000e0388009000619dc18780cb005a00d401980310d8e068c05882651bca361c31692bf084e146423940cb819603ec37087bb00ee01ec02b805500a2014c6b88e151b824d8419881871cc11b868cb884301f600242cd85910b12165c0d1862d092e4afc21380b108e6145c120826510ce4cbc6fe80570c7a184c03b92fd275d032e0048677001e011402187cd0dc2120c05180cb1096036c73f8de501f620d63758b368f9b010c007859b0b2216242cb82410142032c8cb8867265e03dc3e640cb81961eec98040cb8346015c02a80511c2a35c414b80ca8dc3010c0208045015e035c37087bb00ee01ec02b805500a605a473f8d951bd238546e0861500b22f6c73046e18012465c3708d91246e379436c861703ca1abc171862b1d251b868cb884b0012185420484f10f9a36546f480c303ca3abc16981250c5601ec39a86af06821c1436c887b1d6618ec977430f8012068c71e80570c7a0c3c28780770f760d04425919710f61a4436880b1008a0104a2f8e391b1a199420480c30db213c4728927b13011b462418497237238e2348c009048209944338dde8a1f068c348430f80ae00240d180d7061e00b401a80ab092e38e2187c0d70012068c18780ab0152120c24b824104ca38e48dc8ddf107a1ebc433430f81ae18f40218ddf061e02bc120936f10cd0c3e0228e3928be18f42418407106a143c8e492ef098e10b2001c0710012000c06b80fb1c7a393402b830f1c9a068c05580a9092e1f9c23786a317d90c3ea2f927e8167219c8e5842c800701c40d0830f03aa1b4400187cd1d5618e437088632606185443b887b10960d04204807700f613c4027805302d237040b383311cc2060c0598d9490c700240d081a31cfe0fe4022802b0f8a013c9df47cd80ae18f48eb4099848202c2001c1d5001206840d18001005a000c01a80330062218c37087c50f9a1f24033802b07f2) (ReplayFast.packedGroup 6 0x240d191eb0f9e190412080b10906125c9ee8e8e829f015c033921b01ae01dc3dc91c90856015c06b80770f7247243dd884b034606840ea802b07f210a4254814f016e11b42b2856d0ad210bc09e85e31b4a101c0be84b71215042e02b839307120a7408582b901a2035c8eb42b9821610a407d869b23d50a06001864b0e01098e8c48008840f007c90440598012000c07a8058818b192c33b86ef07260e2406291c08327020426e40c58c961bbc33b91bf0009016602b80eb00ee1ee48e486d30072000c06280590326178c3208d5104c6086443841938b3616442c4859723d612a42558d7c821719043248e2480b310a4600942d0bcd00e60c9804d00b238f42238003057211a471c80350072193410392608073000c15c84691c7200d402c8e3d088e0e4c1c4810b050235a40338e090c921c04726829d0fce00e40684343880e45bc8e24281806a002402c8e3d088e000c07184ab23d619049558e4c8217000c15c834308d238e401a80591c7a111c02b828100ee1ee48e491b51c12042c9bb8d688217016471e844705022214726864102150a0606b8280840f395410380e31ad2019c0328e0910de36e2103c05700ee1ee48e482068687000c15c84691c7200d400480591c7a111c02b86230b360e4c1c08589000a03ac69b849d003e007403b8ee7090e1eec3dc8e4d10961b4c33b864b25be101c30682690c3a087410c8e511c6a3824382807d1ca90ae600480591c7a111c001846d057234dc9eb80f51c990ae6004804d00b238f422380570346143c24b80b1243a090413280d71bbe01dc3dd87b9232e47248e285e3085d064e02c8e3d030b111c05b4059830a10e402c80691ad20fec026895b1c1201540018009012239340c980eb1a6e02042f64193a582114c71c418580b201a46b483fb009a256c7048055000600240c28e4108ce024472693cb1a6e143c9e6418580b201a46b4838907f601344ad83930536382402a80030c9e00240c98d37279606120c9c05900da36e40bd838907f601344ad839300d20a6c70480550006193c004850f00f21ee436981a9030b4adc726405987f601344ad8e0900aa000c00481a103460014015850f2582074c71c8ddf0c42114c02c8e41032606146dc817b00f21eec425919727ba471404cc483013106160e9821f1c8216442c48597030a063c2928a070bb2174450a41859c8216249aa8cc31b1a281c0c288fe8327000c0048005258238e4060c453016d01667048389071e14dc29c84671caa0d146dc831d135901360078005008a016471c8453001e001402080591b1a010c6ef80451c7200b4001804d1c7a030410d8e3527220d0c720805326e5030602c804d1c7a003c00280451c72010c6ef86210082363401680030012382402a80711c9a4f346b4916701ae01dc3dd80b71096119c54a8e4080e3193c955404d801e001402080591b1a010c6ef80451c7200b4004800300ae0d0c71a821b01ea3824726804d114635a202cc00f000a010c0208045005a000c03882b90f92064c358821b00b2015c36880c1030612c403c83430f72472443844b19d1e35bc07093b08183003c0028041005a36940608d5f0c8212c2368ce711ad6190436843438d8e060c1a187ea80b339fc6ca8de91ae2398431080e100b11f3e3dd87b9232e472421685e30c8247146fc46b1801e0014022807103261ac43e6c46d016d1ac600180710572064c00780050086010402281a322ce035405080a30d6219bc05b46b18ca2002431186af0d62180c338821b07020e3c17e920d0f9a15a43cf47cd870216243bf8cc30e691f2600182b90ca21c06955800885730ae40388009000603d40078005008a384470a8441005a389402686411ace1b4607084b0857301c40048003032603d415c46bb8c9247ca15cc1f9005a003c02682b91ae24db46bd42b980aa038403b87b90da6472493e93251d55064e0078005008a049622984471cfd01c60078005000601c494d80550c9e010c0208045005a005400780170012188c09c81250326361c07d8077118e1eec3dc824110961b4c9ee927d09064b7c6d24193808a04e402a8043005a002498087bb0f72212c369927d01f6064c54a84071bda3b0c24188c704824b7a0c9c0430012178c31082011bf209cc95b412ba4fa08043238ef4824b04e402a80091b223794741812501f64c2497c92b30f723a3c74986d30cee18343828e970c8e21fc9fa8d6e80e303ec001800f000a010c038812b0326011401682b904361b440c2807b0f76212c8cb87011cba1aec6f14701801e0014022804100860e041c782fd0b2e1624292802d00121c046f280c326ae37f42418e050dea1dd4666470180121b1c9e291ed04823a4c74d86e18dea49ea368ce831bda399431080588d8f18849d245e58252048c51c42b98006003c0028071025602dc02081931b320ae410d8d8e8573003c00280430082361c0228d910c4200b40018009031a01ec3dd87bd1096465c40493dd238a120c12092df001e00140208da50dc60e4c1c482b90542357c13d84af0cde311a15cc1a301aa09cc94b4193801e4a6a095c0710006003c0028043008201140168e111b12376c31080fb27aa1eec425938b1c32119c05b4125830a04ac7414071801e4bdc001c00900e2000c21c92bf196e0492095c16d1ba1049600180710012)) (q (ReplayFast.packedGroup 6 0x3c421c80090432086c04c80eb1a4e159498640eb9a0633dc01f862103420e041c782ff1a3e47b43f5883b0812030c278877919dd026610d800308d2341c004821919ee10e43118d030132349c3ba80eb107a1ebc06286c7048233bc28d86e081d700fc31093dd0812120c27892788133340c691874b1a3d0166004862300b2515402c80090c4646ec0018cff0006002404c80f0818b00fc31091c481334afc026405980121bd40018d26809b342c68d8d0719f610ec9b640398d4602aa001c009072606841c08389071e068c001804d0072016421c80991d3e042c0ea86510256031409c86f5024a0fe495f888b005603ac03382a1020603d410c821b04f60bf41f38d6b09fa4cea09cc00900b2000c085865108724b42095c43912a5042e004800300b210e4048805901323a7c0958039018a09e40048059013203141c98389053a10e401c8003024a4afc445800501d6013c07a810300ca04e43fb8341021600bc0188d2c827349f4095c4471c29042e2238d95274e370207ac0d10d3629fa062c4471d55026602c8039009a000c004839307120fec4ad8099000a03ac027806d00d20a6c14a942d020629fc06280f502161174761410b82060e241c9829b000a013c075838f03521fdc1a0810b067629e42578d61062235aa085c005009e03ac10e8e7500e6157c2578d7281eb50b453f80c51196233c5268389071e14dc1a28a7902561fc43f987f70f960d0408580f5043a39d403984af02923582085c59b0b2216242cb8d511afa3734017819281eb29fc00486430d7a47bc54186f5225903166b384af1c49026602c84390072000c07d8099009e464a04cc0590872002495f83fb009a256c001864f0072188c1c981a10712068c04c80690636505ca09802b053a09e4321891b0ce21b64993409980120fec026895b00060e4c1c4829b052a016421c800327c20fec026895b007250b41c483930536016421c8009257e0e3ca0b8139282614dc1a284531ade36f474b84af00ff0c74613405980b200e4026800303420e040d1807f018a03ec07a81d5043237a401982811d561b8c0858e7f0132013c028802b1ae2035410d920d1cc202dc1ee866f13a9042e0ea80090342068c1fc8497005602c40278067048201dc6b887bd04f64f9a07ac03900b2031407d807f009a002400181a31c2a015407a81db04ca1f1410e80b1006a398424180770f761ee442586d3080a101c03e84f10c3a102a07ac0c500b2385402a803901f600240018de9006601dc3dc86d301e9026601980770f76212c0d188c701324f72062c07f007201340018009034216442c481a307f6256c96082b90056074c062916701ae119408580b708ce10ac741410b87f6256c0d181a10056074c08585910b1200d403b87bb0f721ef442586d3101249f40a7831b27ea221c23385e304e6176420384830162090415982b507b612e433f410b82163842232c1d30b22162402a80531b6a14e470c842b8bb206242e889071286087c0d8836b139903161fd804d12b6031402a80511acd03161c483fb009a256c1c9829b0072068c0d082b90056074c4b2807f00060024960864f254e0312085c1a31bb6042c04c88c6857301fc001800925820fec026895b00720e4c1c481a3009e01b403480fb05360a54a1680c504ca08740588483085600d403b87bb0f72212c3698405080e0ae427885e30dc20804718442b9b7a38447478e5d0c8647f215cc035080e178c30e82011c510a5632792b6818b03ec062814f834637e47478033118e01dc12087bb0162212c9ef40c583461b8c06282410162120c085927d0fe61fdc428834109be01dc25780351add042e6ed8e110066255c9ee40c58912376c4638e1080ff00e402680090006188c1c98389000a03ac00f810b018a256c03493b500fe0a6c081920525be50b498d8a7f0a2a34aa062c03900b20014075804f0012000c6a1802f00ee1ee436980c500ce385407ad27d01ea3aaa062c0eb07260e246b88103018a3aac34d82a126b501fe0268039000a03ac085804f003e0024001862307260e244ad806d00d24ed414d8103241601dc3dd821d029e34d46978d2b00fe34ea0a7c38f07120cec0a78e111b6a359c1f884870102235452b8295152d053e215814f1b7a0ae46b0442b9cba35ac15cc4871141053e1c4838f068e0c4403f833b1ade121c54b410ba38e120c002801f01d600e4026800900060e4c1c4814f0216256c034829b020629ec976942c8217001402780eb00b200e400180091a86024401780770f721ef436988510215053e8e38483000a013c07580590072000c00484651a8600bc03b87b90f7a1b4c42880f50217013c75586e324fa137c70a80670d35016602680030342016401780310216482c73a8d2d111608746a38d3b0572050c17d814e8573000c0858059005e00c4696920b1116351c73a821d1a7614840a7c7571aa9042e0048003009a016401980350072188c0858de501f64afc23484971bda109c27881890ba201ec3df885d0ac1042e0048003009a0164018803500ae10a401c862303420e240d181d304ca07dc10c821d016202a424b80d71b22384472e864924da47f46b78dbd00ca440c01580b7030e11b40c884a480b30a0402c8057085200e40268003021608640a780fb00ee1ee48e488710d36015c03b87bb1096) (q (ReplayFast.packedGroup 6 0xc0212cc3ad04b2496c3b94a27875a4bd2400c5bf0d3e1e0a15ac3cf10020ad2413c133104d288e0328166878f22dc4a9427f878e441440a827f1035281e2d68a06942b0f3c144c6bf0511281e09185590a15256e4ad825293ab19643a249ad8cb61d124c1c7b5117926062c0852492cb490c007921e92c7023c9bc495b83b622d24abc15d28b90bc61c682f104d5254e1e39118926f109c8d6804504d124662ff86050d991bde3c886a10ded238635e8ca891ab0f2c8d748cf858e0cea01cc03904d12336333860c84fb0c2c13e48cba20a1e1a45ac11b05f9228e3268744914322f418c48958d8a336a13ec3c7062609f49be48898f1a1b14654488782920c8a442c147068921fe11d826a90e30e34182486387461dba13fc27f0f0d2176351826c90830ee4a0e482783da0c0a411c147032d207609982fc87df1a7c1f748098b8e4dd23f9c0450a4915360af84350a991b860ec86e08b1b16042c642b5856a0a1213fc37704fe0c823f6c56d03391f9e0f9813306051f3e38d85591ff51f360ed82fc8f97454489047c98e5e0c023e3c5bb0d8d1a6e337869a8f8b103424f47bf869e2e7a3dec38d06fe0bfa3d7c2cb0e211c065118a270c191b86164802a8da316ec20686030a451b2ea1a829c8787011423a43bf87860efc5cf46bb876e1aea364c045084d1b1e206849a8d7709ac17783988d630bd4136469b840a089a348c7ff190519fe0f3820105f9180e2c9849a8bdb1a0c59c45e783de08a22e8c23d04c5158611b826a8a2b1b24365860c8a270f2ca18410b887e042a287c05b0bd912b607484ac89fb18fc41144fb88964b0a273c3a5147d137e222927e89bb18f49d744b180aa4b92257c3cf28a501fe30f807e82ab189c49b407582aa01d2252c0c9020902e62e380b888cf00c49d34465876e506a216c3f709cd0c662e583188857018c2f340c388ae4a7a01ec03d0185102e1d6936886e70124950406180c24a32179d08b0e8e1d3c3a69088824b18bc09240f585e603d2059c63101650d0e1fd895a86670ed459e432780964952192d199257e09a218cc3d10f110c3e1dc81370e5a0c0215cc20524910ad688287870632206a159c38706f609aa14ac2ab23990a063c8917484c70f5c3f64201871a0df40d4c1e704d5064e14e82a101064f920a7c3a325e904e635483ee8257079c1144125808609940fb410b806a18f4289863d006a18542ac88410811040e1938373064903d6088934881e3015497d40b380924d7204cc1a103461a4203fc2e303c901c6007918e809f019406a402d83623282001c00907260e24001802d01e233fc687804f19d601c403f8d0b0c9e4b04683844f013233ec14d827701ea02cc61b40f5895e4adc68d40b3800600b403f8d0b00e20024027809919fe33ac67d827701660fec074843507120e4c14d81a1034600ac08288cc816733fc6758cfb04ee0e241c9829b01e24b046838d0f0b12165c0208cef0a4a13ec6214099805a000c687807101e2002403f8d0b2582341c22783fb013101fe001804f19d600b46878cff01e206842c88597034610a4221926d19f6075403f8d0707f20114015806b0a9101fe6878443085210043e640718006013c675802d1a1e33fc07880091a261bac22d80711a1611cc255805d0c7a4afc21693531a0d01c601680031a1e344c22d8cff0dd6013c67580e901e200240d183fb00e2256c67d827723e24c1468387f3092e20240588241056901c66878d1308b633fc078800f008a341c23a91f114f9013e001807100d2342c0168d0f00ca33cc0338cfb0c92013c67f800908864db49c2886f1a36211c69187f90ca6179c1398c0f1a4d01c601680031a1e03c400485910b1217642e8807f1a0e113c05b846d08ea0fec038809992b6086410d804119ee340c9c88cee80e30fec6878d07089e02dc2e881a1034619bc038802b128606b40d88099120d01c66838d0f19fe03c42c48597008201c467785251a3613ec3718cde8133074c4e6809186d6087a03fc1a103460fe402291a1005607544a1821f036206b44e6836b120d016631080b2809b0294355402d809a0fec001800901e233fc02c843908ce118c6898d070dd6185403f895b005a01040218cef19ee026468f862b012203d443b93030cca346c31d867724021c1469140f59096465c8dc80c50906090405740918012000c02c8439009a118c68384671a2618541fd807f12b600b4078804119de010c67b80991a3e18ac03781d519fe1bac0d094510146024468d863926064ca443b84f1232e079416986b50e6a1dd430186fd13010246001804d00b201fc037833280ff118c68384671a2633fc375843919f618fc8f892ef19d621d4369888704e614e4100805f19e50166026800300b2344c9e780030012013402c8d130a7233cc67f839307120e3c67580911a360a84257827b232614dc0378d23068a01fc67d4059816e000c0788009257e32da026c0030012016402680f1257e1f1c05b404d809a000c68940eb80c61aea059c03f0685016602680030012068c078846f00b2011424b830e8133030c171938e80b3344c685863d03aa10e400481a1034611bc1fc862d008a125c01584270162013c0338519048209946758cef19ee12ac01d80b2809b000c0048be9000601642348cff0132013432582628133000c02c84691a0e) (ReplayFast.packedGroup 6 0x3a12786cf0d1a12112c7404f0d887a115c68648a38eca228a781cf031cc53c1e28d872e9e071d547584eff9922360452e81b115513bd66e891d31de306b40e08bac9dd739f43a78f049dcf11142288e809dc71d3c75a476b8e261a043b54edf8caa1b5a733c74f0e9a399a76dc6df1c7e19547274ed78ece1d940e983f90c6a1832769c8a91d9f1d547744ecb908a46d2761c61509b903ae13c80ea9d7f3a9474484411a29213630a86131d2918662428619109a138a741c3b51d053aee12591c49d67092c7ce4eaf8c6239fa55fceaf15a61a2c55f4eaf8d0e1a145604eab806a18642044ea7806a18f493592ee9d471b8c2444e9f806601da74bc05500ed3a4e45b88a70fdd3a3e8a5892c9d173d2c21e8f4c97df006c5f74e87814a09b2741c7930efd39fe2da8563221139ee1b38bbc9ceb0b1c1ae93f69137226c4314e7187664c72394c2af07bd0fbe1da879107dd11f634b847c8d4b1a9439487829cdb1e7c09c4e69845a48bc2574e6587a206aa34dc3630d35042e02b810a895b017425644fb806613ea178c3a105e133ae1b18cea904f0da44134809879e202203fc03b00fd2ce61c980030d020e0413748738b9621ca0c9cb3903252c061e58b0098470f2c6114e618366070c4744e5d9ec611447bf4e5185fe4b1417e4e418b9e3902724c37b067d0bc61d582f09bb707246ed4e458032003c0584ddf825a377a720c11f039224aa71ec631084d38e608d81969c6b006400780a89c63197430646c9892e1b22716c0e901f63c32714cf5b087e3d72710ce1d1ec638847bf4de99bd214aa712c3b90f052ffe1c2837b05fd02b601080130159044e089813c8fcf074c71242f1875e2ffa098c4eb026107ce1db81f30fce0bc417e4e1d9c3a429c22090b89c4b075c1354e21887e3dc270ec44d08b2426270cd3e3093d385634080029bbf13bc6ef48cf82c2233a708d199083e1e9c31883029c1b199c8c24e098c4a18a417f4e05828e1522700c627084937f68d682fe9bf30f4c1ea9176946b06cc2e785e1038628d2178c3b705e137d61dc825d0f0537c607c80f301fa3c1a6f6c5bf093535361b481371a99375e0e98dd69bd346641814c13982602c26f2c0a3005504c616481309bc717e430386b29bbf0b249cc4ddb8366249a6ebc1d5043d37560588106906f072441b4dd1836607240e18adc9b9b18b420f46c98c5a1b226e4caa70e362ab26e2c09714ad37060cc82f5033936f62e781c90f02070c51e4c91838e07246484db98bfa17c439744f583ce13d251ccfa104a2406a3e4ca390f9136d61a78a3a9b4b0d445494963874e1f5c40787a9034e258c1724da18036003c0a14acd959a22ea6cecb6d035a2be26ccc5bd23621dfa6cac687012e095a6c8c4af229617b26c7d14b0ee10b7638982dc9b1b0afc6af4d898d6a31b483e4d3b8c661cc2636cc6d1a7631ca636c71d18d90b461af836505a1361e31781f69b070da40f6821e9aff0e9c2d690729acf359ca114d7d838a35f46bf84c7195133ae0ac8cea9b0307140d78bac9aff35f40e28cb29afb0fb41b585e09af751049dd4d79835e2dfa677c36107d915761b2855c8fb71f6c67781a69aeb01ac8c14c6d8e3631b26b9c2bd249135c61ce82e89adf31ac1a48c889ad730841a48c289ad3121465c4d678752054a6acd1611ab1358e7a78f5108923d32385c6590e15343e2f88d0e9ac30dac9db4d5f845a0e943d44d5d8b5e4592443c2bf0696221a6acc3a90ee535562fe928085bb046c17442558ffa1ea416e82549aa3458c33b922682730eec09c4d1b89d2346a053c1e9014d35362b9819e9a930eec1cc4d4783d609b2466c66b1199350e13486770c5e1aaa69fc5bb0b3a123c2954d3b8e42338269bc7090e61029e05382688e1f1c3c27782d09a6b171c5e54cf39a6a33cc62d4d3586a60d3463d4d31857e0b9a697c20507ae4572696c021002602aa695c0210155348e3cb94149a3f0f4ca2c41579912054e15f827e800f055c00381529a37159c2934d1783d208a2689c1d303aa0882687c5f30dad309e0948c26912b22546258d0b8d7a311244ac6bf1129340e31f82029987023c0ed88b7198609a267fc3b307d509fe39f827e885741fc8af907887e70fcc21547198e321c7c2f74cfb82521c841744cf78c9e1832145c713051533ce1a78c5299df0b7c16b936504a51f6e1d287da8f571c141b88744841b083411242db85b6094a215c0630f5610aa675c2cd0571339e1af83ec8fb71f543ed881b0ffe0dda3d6d04f19ce412a1bbc37705aa094a08ec11d024e1eb2673c62b220d3336166839886eb229489b428b83b60b9a143c28b06ea0a1a661c22b0f512ade0948ab695072a0c89b4cbf8b6604a4a214cb78e72152a649c2bf116e22e440788190f620ba419181710eb9310e2d98c41a62a50fa61ac6250e61309e8b582e8984b008c00a80aa9827010c02082fc981f0f541404c0d878a454a602c39f04a93006882892c97df003c09e4bed804a005c054481d83da20725f4c3b90e5a16f43c14bdd876248325edc43308e52cf62b284e9081a45e259cc1d703aa0a72566c8910dd92b1692d825a956b1d9c8fa4aaf89d2159454ac5bb081a148a541c8a50b8e437253fc5bb233d29f638291590e5d29ee274852b0a4e159495f4a79828e07e419d4a3fa75a1e6a51cc2fd0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd49318cf488c71d9429b914f1a1a4e3468e410980fa03c468081910c7e1d9c2cc83970b1e161c0e981091a120fe431a86eb12fe348430987470cca349438591e0821301f40788d01032218fc0848d210ea634443a38d251a52118c21f85371a19118e3b2876325de4c0c36c8d1d0f320d7c8a7410992fe01f2078c19101e21fdc084844d1d95042607886d310ea1fdc1a087f11096064431f807d0eca1d8c084846310de3b5c31a83f90ece16641cb858f0b0e074c23d86131d623b1c385874d1df9118e4bf84631c76390c0618e5288c7213402a863f08c600d422c84091ff64bbc98184b10ab21b647628ea105f23b02231ce950ea63a12217c61508b24ab2084c0f10da621d43fb8341032218fc03e897f085e3b5c23d80550c22184c7298eb11dd2117c0848463257e355a23dc45f0cca1bac76d442f80fa25fc07886d310ea1fdc1a087f110960644426845f0c7e199421786eb1c7510be31f866500aa00d406d84d300ed03c60c8845f00fa1d943b1886f00fa064427e897b08f621ec1a0842f00aa01f40c884fd12f621d48e4927d01e209cc7488675236a3a0233ac7671dbd11ee426805524fa18fc101830901e209cc25886650db219d43a38717006a0fc407882ad04ea015493e863f0406073c74b87bb0682212c06d847b25591c5e3b28e99229e3a4233ac0d31de511ee38b886108f619d41e3497b8c7e015410183090eca25fc72987470ea6395c72187450a6e25ec71f497f8eca1d8c43744fd832201f43b385990eca0e5c2c785870ec6074c1fc863509fa263c3858e570e8e25fa4c7ced700aa1d943b18e3f12f625fe4378e5292f7184c3a38e570ca6137c72744fd80aa064431f807d24fa25ec37580fb09fa0bdc17a8ef31b4e184c01886dd8cca4bf474b44fd80aa49f431a83f90ece16641cb858f0b0e074c36e8ef70e163ab44bf81091aa6049427e8ee48dbb015493e87650ec61d1c36e497b83223b5c02a807d0eca1d8c329897b12fe04244d8898f09621d1c58e8b27024a34ec6ab4b278eca1d8c69d8ee8963b18d43b3876305ee079c7748d57092e1aca4c7c19100fa263c4bd49b180aa04246ad86eb01f601dc0188dab05ea049400584fd89fa263e9b8887492ff4dc43dc497b9dae194c32a87650ec63ad43a38eb110df0bdc69d46dd9a763bca258c6e709f910be01a83e68323064403e821d1a2a387c02a8e4701f610bc76a927d0dc61fdc2448341048201dc01a80311d12367c17a8326885f01f410e8e471a2a03ec0c88e1f085e12c432a831b1dae11d429b8e890a723b7401a81ff1b8d12c610e8e471d4a1b7476b904b09623b7236ec21d1d4a391c68a80fb03a617fc3298edd10de371c258804b21fa019401780311a9648fc6cf44b19d4a345407d8e89006a43f2217ce1f1c8e1d9c1ca838b053635dc36b926d0caa3a920c8c07d043a34540c884531d11064603e821d1a2a06442238ea483233b5c03e821d1c3e345472381910caa0c9c76a82f501ee367c018817d25f10f9e07b8e968323090476b80551c8e195476a81911a96099476881fd8dba03ec24441919dae195476a824100aa391c0768ea281d705a4922407d844e01f44bf8f9d0706163c1c583910b2a074c3148cf701d6199c3268669067a07f42a38f5d07ce10bc258876507061d8c1c8856703221f22258d1cf163a0d3c593442f98a231dc1a68c5683fb074c3148cf70b1e16547e493e3088e3ad4739854681d7074c3148cf700fa25fc7ce87670eca3b5c30680eb1d0200d42298e171c7e051c3b2842f0e721d1429d816106123a840c684b111d20c642e581fc885f385c02a8eb5241e1fdc1a0930081d70e2c1c8842f006a11044bd833d01d60e441c5833d259a263c337873f1361263e7ae8e3281d70e541c58e571c5e1924786866f12320a7477b827901d61af44c74f0d8ce226c41a890851e0a09e43798ef692f710bc220876507060e2c3b187450a760584184897b1c36063447b866f1ea238ca4bdd287236910be3b28e130c9210bc74c87450a760c2478692a5253110be7098649241e1fdc4228057088e10ba03ed07f12fe3e740e98d150c5233dc686807d1dae25ec684407d99fa19240318d01072a0e2c1c886670c9a192c19e8d25053a347403e831304f21fdc61588450d7a10c24bdc40119ee343467e87670eca18344bd8d25209614ec786504b8c92018c3b292bd0e8925ee6808cfd0ece0e2c1c8873906260cf486e89b112f619bc82550dd8876343267bc7670eca0fec67b504f8c6a1d943b1904ea1171d5469050898e9e3492739c5170e963ac2733c64f044d36e63b187471cce39dc28b8db892ff25fc72f8ed720fe39ac3338e0f9eba39f24bfc2271a0a422473184411c1e0e541c581d30c5238dc4bf86670cd2192c14e8e7304f203ac61dc6bd187525fe71b8e0f0ece0e543b2838b0c1a422c14e8e7304f203ac4bf86bd0cde263a845c9190de639f24bdc39507161adc13c829d0e7e25ea844c7670eca074c1fd907f1cd618a467b507f8cbe089a839c74b0ea23b6475e904f8a2e1cba825c6cd1a393fee22c935e9f3b0e441c5833b0b1e165411388a31f3a193c2a84fc99eba3ae47d0ce9d088234a27cec1d307220e2c19d82270c52228c3b387650c1a163c2ca83fb0aa13d761c1838b0ec63d461f287989e1b3c346888ea10882) (ReplayFast.packedGroup 6 0x14407193c282f3014c0bc4613a75a3bd227fc057006613fa2f5c6170cc905e6019817900f1179e30d8881232e1a3c0f0876905a61cc22f1c4e913025042296ce2d1f72037c7a744fd8c363aea27cc4c9106d138e2da85d889630fb41f283b50f2d047e08f8a6a8947185c26e4409807e102223dc5b91d0510be73e87591dc1101631f80fb0dd61b721f9c6db259503b6076805527910e5e3b3921083fb1d9c3b186ef0d5507c650686e31c95017602e84ab262d07b63b2865b274506463a48e52831b1b1435f8cbc8307111c21d8d08821734347568e3f1d5203c602a81fc81d7178451a8807148901f63c08dbd148a070455440618dc609e42548c468097073c1f9403d809600f421c9277007a018402582191a1a117c752403d80c2012c10b821903a600f431981251cc63a9403e8e811dae196c771407d83a6012c01e8633024a01840758ea904323a9471f86eb00fa03ec10b8e630ece1d8c200846f01e2120c24386b304ca3512078c615006a101c41c883d10a21f0c271807b0b9e05a40c681831d4214b46cb40eb8096086403081d3007a18cc0928ea51c7e1bac3b385990eca161c34080eb093611bc740848513ba32e490086f881d701f4025806103a600f431981251c7e03ec10c8ea5042e398c76b8637115221ec1a087a100f6370c0b4818d03063a846cb8517232100f603e804b042e08640e980f1007a03ac32e81251dae183c0c881ed0dca199443b887b10960d040858e5f1c7636fc07d87a083db391c7448dc701f600d4242805317e5064629c865d00de11d48c740eb807a1a04078807d00c2012c10b82191cc63a9471f8ed301f603aa085c03521a900f6030804b042e074c085803d0c6a0642075c87b068213e201ec10b01e201f4025821703da18bc0f881ef1cde3a347258ee91da603ec43b887b10960d04217803d0f4201ec2788da301d6372a0f6c10b00c2012c10b81d303233c0c092c7670eca0fec718410b80c2012c10c87670eca074c7528ed107f6197409240f180fa0184025821704321d9c3b281d30c6e3b5c078810b1d4a3b441fd81258c5e1832085c04b0432085c030807d0c6e3b5c0e980f102161d9c3b28639024a18bc30683fb08de3ab44f486f11d7104967678e6e821701843b38599072e163c2c381d302161bac31d8e3f1cae392c1fd862f0e15042e030804b04321d947238ea51da21b8c1fd862f1cb23b52078c0f10dd21b9472340f18b32161c340849b0c6e1d9c3b2810b090a03c42f3860d07f6128a085ce5f1d121d5474a40f18b32161c340849b0bc617ac01a8485080e20e441e88830f861a34085863b01e23ac473b8efd0eb214dc76340f18e361c74078410b9cd6391c75280fb00f606340bc8ebd0a72371a078c5870b2a319c63080db8aca148a03ec0610096085c10c87670eca074c68a8d051a1a0fec32e80f10c19018603080db1a1201f402582191a2a18f410b8d050eca1d8c08587551a4234a469d872f05f63d742788cf10db24ca2085c04b0432018468a82171a0a03c6319908a81c3195c3b384ab0dae0a5c67640db809608640308d15042e341476b865b211101f6025821900c2345421491e080c3111c025821900c21d9c3b2807d0c6e19143208edd1daa1d1410286d680fb012c10c821700c239ac02b807d0c6618d476c8e890e961d5c01a8edd1d7a14ec60a883f1b8d01f60258219042e0184735805708521d942c7859500fa3a2401a80db1db21d2c76e8c15108e1f0c03c91350a7605e46e340db806a012c10c82171cd61d9c3b287631a761cbc0f382fb09e2367c0c180790f76212c75584051da2120c359407d8096086410b8e6b0eca1d8c76b865b20e63b72030c04b00c23b5c32d807d0eaa1d643a78ec9209e3bf203ec04b00c23b5c32d82171b7239e2030c44d0c7a015c025821700fa03c471b8e5f1cee04940f681e701b6018497740db806a21dc43d884b0682036c03b848301ae03b40708d3d248235b2078c07d0096085c078810b03223b1c23d81791ba61d3c29d8efc88f7113402b8ea70db23d74780419180ae1d943b18633024a0bec0c88ffb0f76212c39784f1085d0646085818302f2366c6c2853b0e9e36aa092c7650ec634ea078c07d1d2a03c40b4818d030605e47428d931b7e146c8c840f180fa3a5471d844d0c7a015c60a8847108a1f0c43d807924e222a40188d411d1a364c17d812480fb012c10b807d0eaa397a03ec04b042e113402b803500fa21ec1a080770eaa03dc71b407d8c7a4bbc3aa80618db2383a025c07d032203c4705804b1c26018470b8ec310ee212c078819119fa012c709845900fa018470b810b1c3625fc715803d1b16011c21784f1032a0bd40a0810f1b6e015c43d834102e63fea030c0611c3625fc71585370e8e38ba030c3fb0ece16641cb858f0b0e074c3a68e2f0e1618cc23d404b81e201f40c8804b1c2e163c1fc81d30c6a161c3b38599072e1c2c717897f0e8e38aa025ced7009603c467e807d1c16064410e842900ae018470d84730dd603ec99f84a91c4e194c3a68e2e88f71d4c715406192fe38ac309844d00ae3b5c02584df09ba03ec713887510f6194c8e483411c5e018403b807b1b6e00c40b48d8b05ea14649224463824a041a084c76513a903c608488750da601f40788d01032225fc69087470ea6349468884630612)) (q (ReplayFast.packedGroup 6 0x17dc3ac85d50ba6242c05286ab11920fec1fc88a9093a457433d821b00ea210a00bc01f004a033c00b94151119005e33085b90b6a17dc304872f11920fec2db8605002e0fe401286b301621bec3be90c51f6643b485990f10952121c33a8a12819f19842db8025002e02ac2dc85b50bee182439787590b02033c495838e819f17fc00f8609004a0ecca0a83eb019e0f4c7cc874511b2234439f8902871f232430285f70d661bec3be838f21e12456222845f1ec1240e46483fb21f212a486448e3a2964502464c9030052232448c88070de2237e2db86609193245448c890300521e5430285ff002e00944648107128202c2464c8c911ae009400b88db815637c2464c919120600a448a87950c0a17fc4a089030052251c2da88df0c0a17dc00b802501621acc08385f70c121cbc6f888e31192236c04b868b0e363eba4a3c919120600a459d89149283505436b48df9232240c01489150f2a18142ff83b511bd24ae2b58758922b240c01487590ad61102485c01f000a44c41c18395007a09a2481c11f1cc217fc30289190dae041414b8e4120660dac379822691ef005c01280b091d33c1c17e47c987621f2246fd0eb0dad230e20190b6910307dc11446158c2a00fc8b44871875a20be6c78cc48efb220451989730d0e280a3a7c03d04d51c067738ebe893b00f41ca838304d50ff630285f707fa0fe45f6849d093e16fc356411f8366047a358c3a30bd9047e0e388c28053047c01489d08d1f1cfc005411f87b6047a2e1c3bb0d421df2204c6b1270100a6474802887ff16f43c886a1177500a63478a2d276e18242fb85ff0c0a1c041ff868f145a0ed4438898b105e26942048029002e1b3c35f85c3055a237c3a789f70b6223dc485813b06aa3f8247bc87113160f3c41789a508124c744a389b9198a0afc1a68963116d170e35f89a5081200a400b8fd9209a04ec1a68e7113710ffe3478a2d0ec621c44c5882f134a0e9c20486050bfe17dc014801707fa18241ff896b03ee23dc38082a90d9e0f3c35f8fd9209a393480e814305aa16f473485c30b3923de34793b7145923d68a58cc48d1f20bc4d285b310e2262c8b288a5220a1a3a438c871105e269420485f70052005c30488f5145a1cc438e8ffd206604ea47ac87126f5233e350856090e320bc467882f13720f542ff86090e8a1cfc43888e986d60032438c3e5076a21c2467c3d50bee005c1af820507ca4c841bf81f7053a088437984b0905f0ec41b2920d105e22a600f8025111b03540824409881200323e4c35926cd1026204811e88b338a42268459210113c63cf8d7c881313c408d84090bfe18241b5819702c226e43a2873f10e20ec488083850ace1f22278cd6109e121c651685f70c122694398871d069a425a278c4f1105f237c0d7894689e313c44fb86090bee17fc3028701081220bc50c8129134a2de44c586cf0d7e15b430485f70bfe181438083f913ca19c42018663215d20be2b3840889e313c4516840902361d3c4b583ab105e26940948567143120be3a7896b076a18242fb85ff0c0a1c041b38b791766262c1e782a9045a21c4340877506060c040ed82bd105d21c61fe83f91bd91d3e1fe83f90d5202948b644f182361da4278874f143204a44d2836707621da430487c9070a0f923a7c5f70c120fe41ff85bb0a5639ec39844f18c1217dc2ff86050e0210244fb84f1143215cc26589e489e31da4304811b09e204a44d28367076244041c287c888131d3c45489e484030804232438f871e10242da800c8a030b1c1ac83d3067510261c783fb0052005c1fc813d08123fbc7f5800d087615a405b444190e224ac0e088e888131024091800d0b721c6c48a4409920606b44a0438f8eb20e3c2ee800c871f0fe420491311d360fec75b8381071222341c781951a4e0fa4220811f0aea02da1c7c3f91d360e041c783ff060236b429583670a02272c0d88940911b102489883810efe0fe474d83ff111a36b4295850114421c744cf488d87f23a6c1fd8eb70052005c0a18d270ae6187622080b688131d6420483fb1d720fe47d0856d016d102620484f10052005c1fc8e9d0a0204f46d744098eb200f41c183910052005c204888d133e04f4182440987f23a7401e8e07007e18741ff852b119e0b4c47a8439271e102247ac8f70ac623d247bc3fb1d720fe47d048f591ee070c4f248cf8052005c09d488d807a381c014801705a60b8c0a08dae90e306c40d688f48eb31d64446866f10e122a61fd83f908d91d661fd83f908da1d64438488d8e9e02da440c88113fa1a2c4b748818d061a144b048718e9e0fec1fc846b016d21be15f8cbe90c3418480c82511f3d1e0673891848c8312a43398640818b092c06246418c821e0215dc7e903820aea006ce61001921361248fa8908b4154220905c907f3874225846108ae426a41cc43d08923d923a7c74f107120f622a8f7290730fec1fc88391ec610ec7b8483987f60fe422384532131201e2db8c948f43174c2ea859c8f03018c13c888d24f91d662ff85f70ce11d3e22e83fb07f2113c2218f608e2f0edc0f3887122651c2e16383b728ad1b761ae88ce8d5f4414404468f9012282a346c3fb07f2503a33dc5d50ba644c233ac71b13e5199610380ce8cb72f14322c1b119450cb619693108c7b19dc33d82a08c7317c42fd86ae8c6b) (q (ReplayFast.packedGroup 6 0x1ca02ac03d01e201546fb40f1849609246a740ed805e03b2061c03d072a0e0c13492bf019d018602980611d1202dc2298d1480ff1bc46a8406180c201e622880b680e700f41114061807a379c30b86eb1a12117c07d8033080a2cdc0308e1280a7086c0294061a4ee3a0202ac24f1a65014e03b8767072a0e2c03080530c9e0c6c37991c080a7014c01e83950706163c1c585870ec6042c14e826b00e6015468e8ec51dca049422e86e912ba04246044055807a01546f78e1b1a22030c7604055807a1b8c02a8cfd19f2346413c824b17ca25440844055807a117407d80791c4637dc13c864300aa4f1c74f40798dc616642c3807919ee189c335849b1ad203c203cc03d12ba25f412582791bb901ce01e8e431c1637847278d011c96190c02a845d0ce6186c03985451cae01e439f81cf040626bc3f8873b10d901e63b2876306b630d40c84073807a378401980551c86163c2ca854b1b76228c0bd830910ca01e2029c03d072a0e2c29b8539053a014c7058de11cae36ec680803301f207fa029c391071614e41a2876502da05e47138db719fa1b8c07e80b700a600cc0b9845300e6384c3dd8627255e0dcc8cb86f51b16388c03f86730496179c7154179830605e477b8d2501fa00cc3e041838a72373c67a80fd016e00cc22992f91b7e05f431383731b0905e60e681791a3a03ec01981fe82f3191c02f831d04061fe413c897912ee33dc39d860f0cd617bc35c8c2a82db0e441c58345007a37ec6ee8e031b6609e4371831d12ee30ac084c66b19ed03c601e8e131d1a34246f38e910187092c078406180ee0034084803d0ece0e543b283830716018436c86f30dea199c335829d04d61834061844713be25744be86c5024a393a061ccfd1a0234743208d1880c30424061839507160e5c14e816d088e33f468080611a3905b61ca838b053a00f40b68dfb1a3a389c77b803301f243f20b6c18d187630da092c03d1bf6092c772410b8dea2fda084ce170ece1d8c6868e3f00aa03e408486230dea4cf43568ead04823a8a084ce3f007a37ac3b38ea90496042c37992108187163c2ca88a3066a15240618e171b8600f46f5876306be343471f8799006605cc07c86f325f23ab2061c00d114619343b38765016e0d7c0c1923b0c4e158c3068015084901de03b8eb90186111c69440c382f23b8403b8eb9018600f4703821b1c6634a472d91b50066211c3e183e680ef00340848f0501861d9c3b2838b07220494766807702f23b8432785390c4e222c6ec821b0c1a36bc7198345002a34a418e842502da159c4784179816e117c69440779a5205e401e8e071d3a188401f81251d9a396c07d82071dc214e46ec805300ee231c3dd824b10963bbc20384830186193c3b387630c4619c410d81fd0d661b647198efb04821222103cd291cb603ec0bc803d1c0e3a7401f81251d9a0424782863b0dd64bbc43d83410a7201dc0298dd882f33a742298d28824b04242c785950aa6152c0848f050e9a4f847704109816e042477085371d9a196498c87670eca081c694862708ae3a72084cd290a8a376406185371d9a00f4703803300a605ec23080790f721b4c0f681091c660c2468140c3818639f409288a31e0a1d2c3a88f010e9e3b32092ce7d007a1d941c1876307223b8421787551dd63b34780874514fa17c428d40c382f23ae40618ee1085e3bac29b8ecc818713ec0ea81791d72049473e803d1c0e34a4019838b072218943138f011d3a47b43f5883b01863b3429b8539067d05e600684fb03aa39f401e8e070ece0e543b28383072205e477086510c1a189431386231c123c047d08eef1cb609ac170824b17cd05e621484fb1cfa00f47038d2900661d942c7838b0722165422686170672376419f81790f76465c89a870103c90ce627d83391dd513ee1848e7d007a381c694838b072238cc19e833b0a8a3ae494c87f7068213ec29d8ecc8e9f00f43b283830ec60e4431288e91869146e927851b05f91c0601e8e070ec60b4c17082df1e0221e46d7468d89d2158c291467b875e025c44f4675871a0dfc17e4029805218268be860583622db22ffc00d013a3792220cfcb1e2e05ac795432b801a18bc72c4099801a0264002411f833e0cac0cc402d906e00b45e14029836607245b140258366070c56a401786ba4e82006c00d00521d642b58016801b0034720401f8b0e163c2ee40178882003608f8025002e23241fe801f0019047e454811e8bef0ebc0d341f187a607c2268c5c5095d007e01283b318fe00942ff801f0f010ff61ea915c823f005c08f802887f743d4822827920f50fe681c828320ed0e3e1d98c7e83e30d649e94075879e39a2012c1f10d1a0fe400b90330f2e0fe403a8105003e00941da8c7f01a901d603a838f07f90fe600b800c871f1a340f8c017005202dc25e81f080eb005c014838f00ea236426889ee871f23dc08341f1802e00a40d9893a80eb12dc26288d6802f232430285f707f61d6400b87950f2617542e980750d5a201c3be800922623aa477284a903e101d603a83b30eb2005c2e985d50f2a0e3c340800322620fe42b4875887f317fc2fb83fb07f219c438080b6871f242c403895f019e44c203ac3b30eb2005c2e985d50f261e5430285f71216029435580cf0cf60e2403a83e4819f0e543a74075802e0f843ca87930c0a) (ReplayFast.packedGroup 6 0x10bc24d868107a6163c31085cb1d26430a24dc60b07a618043a283d50a6a179c3208685093519064d4894d137a26442e583a50c2b0afc03a453587a60f54217858f0c2a06cc29a46218e3a264a30ac6070c021e5436b86fa8c23143424a458f8e3a247a255c3a50151126e005871d0e7e264a217c9a9129a26f44c880db874a172c054c22d160101762fc860b01521d8c2c383830b32440c39884ab085e0f941f5879700021b6424d805d01e6163c06d86c713fe12dc50740dba20602a43b185f90c161cc4255838307d610bc3cb86d900ba03cc00085990b0e165406d458f8152440c2fc860b0ec61cc4255838307d610bc3cb86d900ba0f9424d85a501e600042cc85870b2a17142c780db9bc6036c8d9458f8e3a0eb43b180f3000216642c3858f0d161b1c4cb458f8e3a1dc4452910521860d7c4c940db9bc6125c06d405d800210e43b1860703aa074c6ff8e2b1ca609241258d571dd2378c02e8483092e3b6474a863f0c29126e2fc860b0ec61cc4300853506be1d144da873f1df910be054838307d612ac88185f90c1602a43b187310b32161c303879500021ab42c7842f0c2228bc24d840d0dd203cc729458f8bf2182c3b187310b1e161c774873301e518462fc860b0ec61cc40e986850bce37fc1258e528957440c2fc860b01521d8c398860709ba394c78084ab0f2a1ab44b686e91dd112ae88185f90c1602a43b1873109ba25c4780800112aa25a43cb85a50b8a19bc8b28d13114a0d7c88290c312b102a605483b509560d941f2460d86ca375a255c0a9002a008c00e81d703b20ed41cc800501620fbc2c480030d021e0c2cd86010bf2182c39a934d223a10346f6446b838e35f2217c42f145e1a1c4ff442f8d161a144fc40a9815210bc25583ed076211aa26dd07d049640d2235c5f9002a009c30581d30122484c398846b09ba136c3068fd704963f72306c60d049605f47a1460d82fa3d62235c1d320fa40d42358ffc895710bc1f5446b849612aa217c1d703b218341cc860d07ca005400e8027220602441af921302ce46f448888f111de310c47240f388d61c7421740a9800644fc05480f30c1b0f8c6eb40f381220ec43068027002a04ec1f68347073607540e9822306be1844079891109b623c42d98773057e22ac4088ab7202e23fa079c6070bf207540eb801d004606b407986ad0dde0a7406a8105118103ce09085f90c161cc40798ff88c2323bc0d6891e8c1b07540e9822307da0d1c1d8839b0bf2182c398835f0c2218340e186070bf207540e98f9720fa43c481a904700664be435686ef21ed18464d089070a6a28a44da81210b660afc6ac460d8386136a079c1ad0e3a2532048c1d503a60242054c0150046035c05480fd0c1a03cc7d1460d802a008c06b80a90c0e17e435680f301ae181c30085f903aa075c30580231f32183414e86648c1b1bc47d245fb83ae07641d987e71c2a0e622f3c9a70e3a28ba29ac9a10e3a28a228dcddb25b9145609488ee831314540c0818903163c5a28ac5151ebe05fc78e4515830e05f47ef44ff89fe14540b9817d1f99145627f8f1d02d63cc227fc181031205dc78a4039876600540eb81d3004600e43f344fb89f6111c2298fe489f73c6c21d8f1889bf06c40d788d289bb255438e897089b723bc38e89108957255409088ea88d726a43908a1c885f1c6c4ce441183d2087a203c72d2735101610291a287cf1cfc54d4397957e29b453a868314ed0e5626d84c517990ce641c8f60840f01dc103864b08d5033e01e8395019e09a437881828157006400780aa866b04dc73f423f847e11f2195c2a523990c563128812862708dc8bd829b227a0cac1344297862a0c4481c425da0060c4c7ff42518106010400640c38ca645cc33b80c28197014406542078cee195403b42038b6e17720ffc15902ba17fa0fec0450d92109c318878283db19e40438480801b003429a4193801a37d20c8c00d0dc106360068d98830700340c9417b801a39620bcc00d0d2905b60068514828b00348bf4125801a1a4a085c00d04b90426006945081e3003490c40e1801a46c2061c00d028901de006860c805700340154073a31e17ec24040578d5e2292000c00100ad01860068dd7119900063b1807700020e0c1c580610cd63d42030c00d007a1d9c3b28dd70c1a194410f405d8c46017202ac03d00aa378469c82511c95017637a86ac80af000401e822880a706b45234025804a3672000c00100a6391c05b845f1a01000603080c300a601dc01e807300ae03c400092731be637dc67c8deb08be302430884dd0df221d411191c900ba04246b24001807a042c8f086170446049443b8875232e472443380010066343426f931701c23472092c6eb094617ac39e81ed1d69042e7688d151d4a03ec30d844709fd03c602b80c30ece1d8c31692bf0d5a1acc37880f11a2a352c75284111da903c600680f10db200f43b291e112ba300c34982230c6e08242f58bdf10ee1b148cb94091aa503c601e810a80af030c01e87670ec6015c31692bf0d5a1b6437880f1021733e46f58d33082237ea078c2491a9633a46a280fb166d015e01e80f101f6015c6fb8ed1106a3aa202bc0f101f60154022803d04961ba46f98deb0c22015c26f933f024a12ac6b2822302131d9c32b82970dad03c601e8cf904963462039c05324ee)))) (q (q (ReplayFast.packedGroup 6 0x22dc24b912089330fdc1fa8853103e229445b8863092f1d2418c43e1868e067a110c22106f317342b48c0b0362276414b8a110b920fdc1fa879514620f44189d1a922a508860d88737052e0fdc1fa822113921e5432a8a1b0b3e16dc2e5882113e222bc9fd42218b960882128c3f107ee1c6c2d591df029d08862d583f107ee0fd438d910b0afd081e283857b0a1507fe11b837d059a09ac89e8043005507661a78351069a2c320ebc5b90f05075627c80b683a70e7c39441cb8b4a4c54a1c41bb87ae0d7c61c407b88be01ea00ac015062506de00a864683270054128418d802a07fa0bcc015040d030e00a80c282db00542ff400d802a00320a2c01519ed049600a8192821700540c64109802a05e2079c01502d9038600a814481b7005409240cf802a042a048c015021101de00a80e080bf005403b402b802a00aa02ec05f2539016655180398362295a013c3cf222900762e593d8802b0054067805d06f100562fc801503ae009c30581d3003a06ec02e868d076600e4120826b184a1264241849701220dac1b281b702761cc421c8a7b0bf2182c3988015004e04ec0e980db01e63f5402c8fe8812300740dd805d0766074c0eb826b0d1a309424c80390c0217e40ea8221012219543384091839623740d988c0809b15c4271401d83b207540e9801d13ae146c1f0868f043e0da44d58347132a0afc4998cbf138d007602e83b3009a0244139801c83b30f6c34981d90a351a3e0ea81d30d1d1a4e1ed83788d1f449c1f0468d83ae074c96c805c8cf708b450a46658b7e1e0a32cc6fd0cee1bfa32ac56923c9194e1668ab2886f13f4125843680f703e403d464b86620ca408c46478342042459c46438236069a189c3d7046e0a6c108876307760c4c08481a119990c4e1dd876307ae08dc59c91a50625101e2b384068c8316c433d4621889620e2306c5b50d19181e2df86a48bf7172c73241ed892207b22f4c3ab0fb50dde1a68c9284fb0a0c13e41f3826607ca1b7c36f06ed179e0e38d808b1f0f24443453586d2207226dc3d305010a261678710837b0eec35493bc819f136c1444091802a009c04890eb07aa033c0de4091812223b40d6891a8a2b099c08344db8776136a26fc0a510b906ee0dd84df03b2249a02bc057226d10be3b18d48809b181c2fc81d703a609a402687e685130a241bcc51b06f20f8621785e8804715d42ef401d820a007401180d485130f8414487630bf601721f0c3b507d64dec1e986070c021b3c28a83bd0c1640cc11983ed0e8a0d1c1f081c3035a250c48d8923123e11ec88c873f074e1c4c64943e191da0f8435f90f88a2b252481981ad121913761a482bf1ae1136e35087e689370eec46741cb838e276a0dec3d50bf506ee0dd89271182072c4a141bb893606f40dd88d2893727340dc88dc880b2b3466241d9885e06c41d086070bf2182c4a684050b66509c39b85b7127a1cbc979871b115e1ed424d86b3255207640e98d7f034e247c08d92e2893724d400a80230936245c058868b012e3eba24dc1d703a61f74136891f011e35fa217c1c103622392202c1b1038a23021fdc35b08090fe6185904287c31cfc47842978ad2177a12ec22d0d7e0ad20dbc6010bf207540e986710445036e06d851511fd036e0918121133902a605480db04ba400206dc31d052e40da054d051052e400a02ec60d00ba0f4c1ea83e112ee25640db80db0ed202a42fc860b0e620a241d681d503a641f482384db04f223d43b643e181b61da4054805d07aa0f4c30085f90c161d1439883f912ea0d3439f909707c243ea1fcc5f90c16036c3b483f90e6202a402e860b07a618043a281d50e7e43ec1fd83e10de6344a1fcc0db0ed202a402e83d507a6181c30085f90c161b3c3a287310c0e17e43b486ad07f225444c686850d1d0fe60ea873f07f506de06d80a900ba0f541e983bd122e247c491891b057e08b41d6809111ca0d2c40d83ad036d036e054805d07aa0f4c1de80db122e247c491891b045a0afc1d2809111ca09561a5881b036f20340db40db815201741ea80db12a202441e983d512ee25d415f83bd11da05241a58255102e4ee212ac3d307aa25dc1a582bf074a203c0dbc12105d1036e12a805d07a60ef406d842f036e182c2fc83f8885f17e430589a907f311ec3c990170e69036e06d81b31341036e02e83d3077a036c819805d05130f846eb41b792e236344de40db81b636340db42558b9601741e983bd116e09544c9873f0f1a1b144cd425580ba0f4c1de825505120fe40d688f087f3205c45b85cb0e7e1e3444386c511f50a2602e83d3051222dc2e5805d077a42c2144c5f90c1626f423d8793180e1cd212ac5cb036625a425589b4836f25a40db88ea81b726d40db88f081531c4c02e837b03aa074c21780a912aa1c844b385bd0efe0f8410f40a98e2610bc23d805d07aa0f4c1bd82550f0616f405480da84ab10bc305805d07a618043a286810e2611ec1ea83d306f6036c12a877f0b7a02a62e280a90366247a054c3a50e42261405489b284ab0f4c1ea871308f6036c1de86070c021e441f092230b8a0a244dd899312ee0aa425783a5045a095445b42898b8a074c39f94391176200c24d81d512ea269c11682a907f20a2224dc73f074a0d3458090510486407a06dc943136a261c06d89a0885f01741ea83d309ba) (ReplayFast.packedGroup 6 0x20e6274854700da49d241ac5bf0249208608d8b3c903b2954403c4bd14b11fde31486708fcf3efc0718f588bcb1794521812115191f6e239846d0c4e109a33ecdb514790d5e1ab8da4811319f4044848083b31f9c0ec87da8fcf07643f3416582ca058c01547e786ae0d4c58547db96360d5462747c3a4b2317c38d8c588f83160c9cf47bd94b6294c0a78a608f77155452d47b9858e0d123d7c3c5079e308a3d2d277063645723c0c02109de3bb23bed43918f11dce0b080168edb0da40f38bf88e53057c39447598d4244f23a7c15f03311cf6166842e8e6315545d5454d8ada1532054c1b3015113460af940c8153173c77f80eb076631fc2e780eb1dfe0dac0e385cf1dfe03ac3988a610152293c8819033070a0e1c42040a98e7a297c52684d11172206435f83cf0b8a0e9c7388a510e7e2c0415f834d06460c840a381f904ea02a43a5d28320991cc62e78eff01d60ecc39847458986296239ec3b30e6235845304731a63a2944a1c88b7114e4bcc398912114b60d9c39dd1010e265002399c4b717511cc652781cb14a11ca60ad802a8e331c84388d4390e7e0d3495a47018ada2ac401546ef8e7e48b4a1c46758cea506418146e183ce44cc13687750f7907b60f6859c865b0cb435680f30539082610482228283006c007814085b71ff41ce83c1045a0b6c6af46d38d4e1a6402f46cf87ae5082363c9830f111ae62ba943a8d670d3c88d90d28d2b1a5496546afa252496c44e46ad8eca4692352c1e70fb91a5644186948443088438c411d8442047234ac22110bd17be11085ee8d1b0884435466384421e92305c55f0cc61d7a300c7990bb917e61b2812a8aff15fc3b745a58ab21c6c7c692f28a3722cc18c450589ce0f7a0ffc10903fd125e97a83f7a29650e21fac71325e10fc638d88c284a318c420f42218442070c0e481b30b4e0fdc1fa892911ce17146658821116e22bca1c892504a2253c1d7913722424bd44908713127e0ec473a4251844206cc0e188e7039224a41fb83f5199622dca1c892506c20f4c1da83e9241a1e4448e84d1129508861108251139e06c44a242518442094450b85051212159c1f889450b96125c2cf85b30b6228ac4fa83b5080e0fbc4d18a250a36262425788b91032169498e819d136e051c39f91248b4b0884282836b1211146e11084970b6628ac1da850518fe242224bc221092e26dc1fa83f70a36251224bc3f507ee08842828909128a172c41088bd092e22941288a170ace0d840cd8137134644dc51583b5241a153c4c48791095e2892282c221035a25121f8c22107a22512128c22104a2242409185ad07e20fdc24b88550ab2141224bc22107ee0fd424b42518b5a094411083f707ea0f4c4a289b70a37172c39f88211141094611082512202268a128c5ad04421c84094825112890a4627687ae84a30fc41fb82510521140e0a385fa8627163c40c8312892f214c2e38a08862722e418c4221892e15ac2a982210626140c09185a48627125c2b585630625088624b856b0ac60884189c901035a24fa110c2210b62125c2a983f107ee141442a85030626146c4a745a58a36244a281c5030af717342dc85dc862708842d8825187ee0942110c4970ad6158c2a985cd07e20fdc1fa8221040627c447c85ad0246141442a831313d909461fa86008443125c2b182510f2a140c50d82210d5a278a281c4970ac609443c985a50aa60fdc1fa851b0a06215442985c71421140e2d68251092e15ac2a983f107ee141428181230e2611ec489425184a2125c2b189c90bf215ec4ec45f98b9a16e42ee8251044226fc3c789d3097e271224cc35f02a1125e2e683790c1609441fb83f50bf21a344e289d30b8e126442989d90e6e229424b468d8bf208842ef87370f261e5450d8a310d1a146a2fcc6af06f208842fc89ec8bb716e43c985da8c17167c30585da8d2712fc05b460b84a2182c3c985b11381182e2d985b114010de62e6943a84a309442db85cd0bb2173430585530ad60de435243138b8e214a128c60b0d2a0c4c4fd85cd0d26126450082510e6e27c2305c6af0c1616e40e0942711f91abe25f86948c171a5411086af04a2182a357c6d907b61e6434a90170d5b12fc50242518aae0942349c3130ad61a4a352c1c10e6e240234ac221016d1a4e0e088f888370384015841b0a49191e39691388c1727ac25f8a108bff108c30643138e6e0c4a24cc5b90c8d0c4e3058693127e0c4c50d85ff0442278c2af89010b965094a138a1f0b3e1262349c2210d1f155c05b468d8aae279a305c3130c1606c44a5460b8c1606c449f460b84a217fc30546478f1e176a305d4250362253a2ffc5530ad6158c2ff81c1120117fe2e6831306f317fc92e825106f118062e588528bff070448743138b6208841e283130bf3132c4f0431387ee0fd42e383128a1315a432a924b0bbd0de60e089128443088449c83790442253c2e3850904420fdc1fa85b3104222bc0a78737127d16962d985ad143d14261108379129e16cc2d283f107ee1cdc49f871b25e6146c45585530ab221644738509023604a40cf83671241169611089288aff1c4c3b886810da115ee2a9851b8b660fc41fb92f30e36477a283c5b70ca913e63ca8cfe892f4bcc4e44077a1fe01da110c22106f316e432a422184420de42e583f707ea16cc429881f114a)) (q (ReplayFast.packedGroup 6 0x1e542e6925d0bbe15a480b83ed068e154c05b81f515c22d245a185cb0e364f644838b1e83eb1e542e690170bbe15a4480925d042208cc35a83f103e908461198b5708062d5c35a813f16321c840948fe883eb12d45a5417982c6060c0fa85cd08162d745a3873716aa16a457485cb169e11e410892f3114a44144298809198a0c6486984e5160e1adc39c8b2507aa4c841fe923102f21e943f3421196ba2bec46688a5220a434c59293ad167e2c5a0fac163030607d4570863316922d0488688b70fae229c1088af30fde1a048908713075e16cc38d916516862c4473f8919081108463198b49221a22dc4538685075a1dc42d583fa83eb060c0b181f50c660c5c0bc81fb899602da0bcc737046e4c841ea83b30b9a15a432a85830b0e16241cc81fb07fa45548ab893702f209ac10e847483f70ca419b870d0a9507d631981f50e6e08442d781fb075e17b445288af220a1ed4159910d06322bd439f909116424eb458941fb95ca2d2c0fd8af68c671734205c5b90f26177218bc31715d62b8c56b83af0b8e364218bc8650b96331445b88a7114212e437b421189722d420fdc6bd10e1058e0fd88e703f62ca418b81830b6222c459983af0b9a1cdc596840b25ea2bbc45287e1220a2cac23c85c721a620244298b1b15fe13941eb8add198a0c6435b873922ba45ec10880b50bf6058c0a3856924ee1542205c68b012e1cdc59685b10e36450432088a5115a212459584790b8e31920fdc1fb08150fee39b8b4283f7060c18b81fb0e6e18cc3b583c519320cb41fd814f114a441446285c721a61e2c32986b71a5d058e2e685d90f82058c46946918806420a319c73719320cb41fd814f114a441440488c487f706c457241fb862e060c43988c511620cb48a088a50fc2441439b83c50d22171c869876b0f1624b432986b70e720f5c10281fb07f60a7405a8633104922c62e6925c90e706c456a4633871a18ca412c8d915a91a460d88ad50d16450404b869111591dae0d88ad68ca706c456d4317862e2ca4205c1b115c10c5e18b828185022ba218bc31709722caa18bc1b1062d0cb60d88aea862f2ba4159c4b915c50a060d88b308307060c075427ba2060e1c35241bb862e17ea0c1cae71dea23c414081bb168a16bc0c18b23287e22dc4539165162a09660f3836522060acc3b58bfe83070ecc57383d3275a0f9458a83a922ca229445791050f6a331435b8b4d0d8a2c1411b832d011e02840c18653034d06ee5a28ef515f20eb434585af11fe2c5438e81bb0816229445588b10fc24414408825916460f241a682bf09ce209212cc3ad07a6347c1af837d06fe21cc41780b504f61adc1508b0483771c7420588a5220a244c38e840b114a44141d6868b0b5e09641168b05105e0c6435b87390375096634585af012e0962140cef511e22d6c607879105020fb41c382f716b63bd44788af90f220fb448b83651629245e77a88f105020f4c591873f181e2c1457385cb077a233c45b89170f19246608d9312922f1b145a64913a87e2c8a488c5c71012243e9158908921b2c0415f8af09217256c0d349098e7e0d3447e82bf27e523c65ac88f11689241e1af9264920730043ea462f845618ba480cdcd23561bfa47fd3ad1646238ca1f470d8e1a26b247ec3a7160123ee3c9937a91f30eec35386250f0523de089859c91eb0c1c082473d846e0f5c39e43399c4220fc19c48f189722d32432c6bf10c9239e4738b2891df30b44048c9c91db0d6ca25428b84d60a2c3c148b583ce22d2475c6fd0df21a843cd48e9875a125a473cb2b097628f2329c11b0ca5239604887588c5f0f5c90341ff818e0324015403d807a07fa196c23723362ce4317803d065922a60e188d703662b82442c1c303662b5a37bcb4f16a20ebc6c84633910a06aa17bc791076a170c35083ff04d618cc17b88a90ded237626480b691b32bac56c8b3f15c90fde56d83f725e5235e0e181b3096e2b8a469c091020d23460e38a60919f0f3c6c64805870e0a02216cbc509862efa15bc1c315c5043608682b7085a2012466cafb22822d720fac6830d0e2bf2078c0910da609bc136823b01e207d402f4215842a151a464c6bd16f51bbe1e586ee8cf70aa433d4337866e35d23acc3bb0eb1231e11b826287f70f5c1fd467786ca1ad20bcc67702f11aee24e86ba91870eec35087829183028408348a99aaa1cd2067c3b9019e1dfa451d10510122ea2450cb0927f62c1a195c39f0655227e0489132913b1afc65541ff846e07fa446c66f10e9221e327854690f71bd4114487985e643323f3c3310aa10c968cc832504d514962dd84190a491bde1d986a10dee087413540fb8cd6017a074c7e701f603a4789487586d6089a0ffc21103fe02641cc44ed842613b2436cbcf03962e6a3bdc77b0d323bb2167c065230507fe167821303fd21ae3908bd490cf03840cf48658d7a2c0a42fc581250921762fa915889db1d0c0a84433886619a4238428989da0a2210ac2150a91210e8bb884290ab49dc421465382c6194a425d1850fed210e73387f685131d0414447f7844e1fdc10f483b844e087c314933c8157499c0558d2b02cd1b5e9f085468b2f17c49ac45958b2e165232cc6fd0cb21b5a317c26f0c5e09a22cac5950e1e0e62203c5bd080d180e2c186028c9b04dc59e45778c9a15da33fc3b70cfd) (q (ReplayFast.packedGroup 6 0x30841a68c2881872fac5f18b6d17ea172c4878b96809708b43b580c3171d009e025825d272e009412e804b22060ef41b2811d029a2b9c5828b230b962e5c154822d0d7e0eac39f80271176200c0eec28504fa052a0a6c12706a21cfc17f82a90d7e052e3a59050824f06b45cf411d84ba4eb4025c02504ba08349bd83b5241a0d1c1ea82ed0ec60b6c1d28d1f009606b45e58b9f023a04842e391170e7e455c58088b7229e08ac407890d1caa0a647ed411d97962e7c2e39117057e0f2c39f8b01117208ac40c86ca80970e9413985bf15ce241459183d10b960afc47e873f045608c411783190b2a22dc45c880f1032194c190832316a607e40a6814b0c0e0a748ab914f03ba34c417287130e3e046c0938665155e0474295804b05f24cf431f83272049077611780d703ba090c1f88f56841b083401240bd869602f2106c2db05d60ca40d68b7f17962e7c116820c86530e945738b051646172c30a42db85b62c5217fc1ad16fd0bb647882d9035a1db2175c0cf04b90b6e0d68b8e85b306b45e142d7988a12e461f42d598d20a5625c8c6a85170ddc3c4425d85160a5412e805b11c22eb466288bd0fc60da408280b5018e032419b85fa852b016c5d685cb07a2316c5fd825d075623846628295116e22e463d8cf3101e206415f873f0ca60c8c65781470ace0b5416d890c85ab1e7c21542958f3e016c5d6828b18b62fec12e83ab198a22dc3eb880f02c20b5465781290e4235fc14a824905d608141b18d7285ab0974160c1610ace448a14ac1290e4208141b18fdd20fa36c410f428b80b632a40698c3117f60aa435e879f20f1097602d8ef1165d08362e388fc839f0ee417f8229043e1cac3938651135a46142a6867082f715cc36840cf876a347a061cb9f119e0f1a05ec35518a5025635f8d0a80f74e1c45d405b8f0a18140e081b1055e0e841e2805b1796454c45f88310f7e0f7a02dc1b1078a016c1ed82210b7e0abc1d083d71796454c45f883107be0d1c1fd8b8f00f6455c8aa879f0772030c8b9817b234501ee0d8805b15ce0f141ed822117961af48a988bb112222fc41883fb171e22dc3fe83b907b61d8c3cf80cf1df218ba02dc20d0742034c145805b09ba0ee416980d30d7e09743fd888f045a0f6c11085bf055e1e7c8b986811f2a320c60286ed00f6025430b90f280b70f141d080d71ad609743fd805b0b8e35ba02dc6bf045a0abc1d084af004e22ec4018285039e016c05e827d18a502f6157822d0d7e009c1d08349191202f403a82c105aa0b641b782d7012a0fc4176428b855e519441491050516097688282af04ba3034644420d85ce06c41ed822116fe1afc1168295171e1bdc3fd888f019f0d741dc85bf055e0f6c3cf91730d021a5c3768c05019e197c0ed820c852b2dfc1d086f710520a52176cf911e8236c479142e787b63bd216dc11b03310a2e6068c4484771a845c7835d0d4a079c33f812d854608e40964061825608ec3938060800f001c0ab822103620a2c16d42c5901e0b143d4428b8b7a230c38982d319e61a8436c80d7073a09045cf8b7f057e1cfc0a9880d112e0b9c6b8828b0eba1d6c30b81270456471458087e90b8e214422d84e085b70b4c679839d173e2dfc5e88153101a0ca2162c22b0515001e0d8816306c60d4c184816302c2001c129c5670339001e2d8839d02c62f440948721033a065c2a9856d0f4e2ee42019049200a142c003885b10ae1f443ef87b71132465c6bf82ed28121d820abc60502c6055c12981b1171e1efc0b18097073e2e7c1b485b1080e2f4439f82c5033e09fc2b680b71c221a42162c11b034e1f5488282b59a6a24b213fc1970a76067a129c60505a633cc0d883c5012e16c41ce8b9f057e1cfc1fe8bd10b7a13a42b382530236069c3ea87d90fae206c408882b05ca090c1ef4253857e0e740cc8527028e1c4c41988171032203c3d4882d0a09055e0b1822102ae094c1eb81b1171e081436e425385a607461b182052222087c33580d903ed055e0ab81b116fd055e01482db02ae0f041a782a5012e08b41d085b1065620a4415827f056a1f5c3fe81d1058a1b0c36081a71906094c344803b0d1a1f940f243c198a60ee404b822d054a0e842d883c10bde0d1c6448809116e1f5c3fe85e90f5117be1958829220a202464445e9857a242a0abc2db02ae2fd41a482bf073a0f0413f8829239a244460b415785b6055a272c0e10331055e1ce8353065620a4882880902ad0b6e0b182db0c0a06c404b83a1171e0d742d88bcb101222dc3eb81611c72069a16dc6050b620f04152822d012e17a4161882b06550b0e15283a10fae0b6c0d3422189ca00b208ec11d0bde088416182e68fcf159c0cc477187ba4252272c77109ca32ca3b8c7710f0b06c45eb477183621db625c8bca8ed71afc2e5870da806009a37bd105181a2f2a18bcddf062d198e35f82ab20f1194e1d38cfa8c830e9c6bf8721184d16a613780ff071a08e419dc80b0675139625c8ca88823081467588c706c6104226ec34f1851104606480c7082200aa1fec32922d635fa145c3bb05150c5e11b8316865304a419443fb86a6074a14ac35305290fc63318784866f208c096c12d026600aa194c72109b90c5e3b6889e85670e1c1c2836910810846096802a83eb025c5fd4183869a359a0bcd233148d058e0b1818302f2) (ReplayFast.packedGroup 6 0x2f417f83cf02420e9c09382d9035a0afc0a985b117ae1f544068953034e330c172404b804e00b41dd8d1e805b077c003c02727de040c0b18d61004e040c0b180070d421a941b480610401001e01381030d42001c24d81db005233cc01685bd0096316c63d8bad0e7e0e9c1e582bf03760c62025c103004e230c38981b1173e2f2c5c785c7073a1cfc69888b3125900b60138007020600a43ac808f009606c45c78b9f07fa2f42014c015019223940db873c800f001c016808f005233cc3d7802702061a842e581b1195230c462d8c7b00961b1415f83a70e7e16f43c681bb858a22da016c007004e040c35083bb04de08ac01487af0b9606c46548c3118b631ec39f86c5074e43ba003cbad000e2f0a014c163004e0d8c01485cb07a2073c047809b02ba00b40cb81b1023632a46188c5b0d8a0e9c2d881a70faa44143c68739020a202c0a8415d82ba06ea0e7c16306c6009c08186a1077609bc1c3823901fe013c2d441bb82b20242003c007171d04762de8725118500a60148bac8207040c9f780268207040c0b19033004e040c0b1811d0566440208ec0270776040c0b1810718fe023c01383bb263a0dac8a183bd01a604745eb8cdb1896323463885cb0d8a20241a688b9209a2064484411d812a04740dd876d178506ee16b85cb012a1cfc3c388b9103206ec16a411d973e047466241bb8e7e04961a689090295047645b87d718a632141d38d7f0b62322c0d3811b0ace067a081c0271cda0882061c80505ed012e63d8caf19e6049462d402982c60f6c11080271786001c11d4027804e012c1f7860900520ee4025802710021c9c395869f07de3bd40818bad075632a40618c7b0e7e0c6445b88bb117a200c3f18157023a30c20abc3d1045a1b1405f87a903760a32061c02700960fbc0148ca90d3e2fa465785ad07560d740b081970186046c6188809116e1f5ca174103804e012c01483b910021c9c395869f03622f2c0818b7f023b03cc11f86f90cce20d2081c5c7045a0a94362870c81870ee440087270e561a7c07984ed047e20d2025c04b018603b60b480248187012c6088029004e058c02d815717f5016e3c88bb28097009c02580290f2208ca025c05b009631ec5d68ef50e7e0f242e5878911721ec445b87d7194200a40fa83ab0b62069c0618407195d030e08d8ca10b6232a423c84b5103e325c27984f70ada0f843ae404b80b62eb47788ca1075600a40b180c318620d743b981610e72065c18c811b116e1f5c02540c382c600a41d5835d194205840cb811b0206012a02dc0c31de900a602d80271ac200a402d80271ac203b45c780ed0362316a076c05b004e35840e78cf300b604740768bad18f60f2415f81d10b961cfc2558c310f1222e440c85670646051c08384a50332027407041d180b604740f785bd0ace13a40838105018e07420f7c0ed039e2eb46188c7b0792172c39f88cf116e2222076c05b023a073c0618cf3077e0e940f781b1173e0afc39f8bcb0b8e2c043c488b7101e03b4273811b0ace13a41fa41ef877e0f7c414910503622e7c39f82b483a3391405880e10fe5030e0b480c2839f016c160811c82930b34097c12f2855047602d80271ac20472092c2bf0c81047609283a5023a33cc0a48caf175a31ec3908129057e053639f851b05d1052608e81b1173e2f4495483fc823b0474092cc5b03622e3a08ec11d00b6009c09281d1186104960d881d116fd047608e8caf020e023c0818d7e823b06c45e885ad06a60cac41592a90585040e3ea9105101232a2061c1570059016e012805b004e3bd41f783b50f22030c2de877f0e260b6c0b183a5057e0f2c87582ff045a0952061c3ef076a1e4416d83cb02c60e941a582bf21d61cfc17f822d1036030c406865317a1016e0138ef507de058c02d812681db0e944078af10f51016e01384db1de9012e0fa85b1034d009e013804b191a307407681030756016c6598b7918960f3c116836722060e145eb873f061e0c6445b88b9117a1ea43d887e3039e049408e830d0bf602fc66d41258ada336c6e080bf0a05047666f8cc710864f8c22c85570ebd040e0138b5901da009c02d8cb306ca012c646939718960d4439f8bd70632052445c88bd10321f8c08185fb050609dc0a540ed80b6009c659811d183a31c41d283b518fe347c62580ed191904760138c7116b2016c65983b51a3e323439f80ce81db08b466d85c71601033e1898bd681870afc11a858e8097016c01380cf1965009e12e83b5004e31fc013825d076a0dac1f283bd0096030c5f18b6d0b962e5c45e87e3182e02fc0d58147033a15b434940c3876a0dac1f28385061e0ef41c390331a3e030c5bf8c2918921cfc1d585ad063222dc3eb81cf03de04740a68c3f0b7e034c04a8c4508fa08348498f9301da1a043738247024a43843d4865107f103b6849800b0eea43d418082910eaa046c02f90e1034e18dc32884bf01da410a106c36b221e09fa0a6c5ad0756025c26581a7016e046c2b6892e823b076c18c88b70ffa365461f85bf01a60254826907704fe0bec71290750d021d5420240c39a3e0aa4116876b173e254c45d8803280619ea025c25d076a009c1b583e5077a347c06980950096030c1548c2116fe30a408e83a50b96331439f88b72126203c13f811b1219012e826811d00962fac1a68bf4823b))))) (q (q (q (ReplayFast.packedGroup 6 0x93c759439da056213483242d78366071c5274295820e0414141c295033d091e0d98283048e004c16b855b176e0e741b587ec873b051c0b0833717390b5e2aa82468507091c02d8555073d091e0d9801306d60e742d383c100b6091c1d282d702c21fb40cb80b702360a0c59a833fa86e22ba16bc3bf166a22bc3da81cb05ae2e72123c36b17262e341dc83af048e17140b083d31a3e04f4452837d041e441419f83cf1f610f0600982e5073b004c6b081b300260ed468f805b072a0f041ce8bd287831c645d084c317350e561ca8b90877f2f5438c8ba287732e4c5c688e917090e7e0d98b8c873b130c5e4439589862e2a1aac4bd16d10bfe0b0912285ef15cc0cc4247a5ea2e4a0bdc7232776477428540138366004c41b8077896e0bda009c05b03660bdc009807705fe05ec0d981c916ee016c02b834a82f70bfc648834b03de05240e5830c80ef004c1238077097a02da009c24700b607240bd8013036607245bb805b0696324440488b70fae0be69548354802706cc17c8c91018e0d2c0d98c9103de004c39484bd016e041c2b6819d011e0d1c32082bf0d362e520acc19d032e15cc0a1414982b205220bdc105192101de2b9840d086616ec34f807702f50ce60d1833886ef103459e846d086a03821b7d439116634c21aacd7f05f10d2e0e481b3170d0d260d98b8a867316ec2ce847f02050cae3c8832a866f0d3415f86ee86570ed42a74329993e12dc653431391aa2292187c3b518fd0b5e9548d7e80b7016c16b8dd083ab132425e8bbe80b70b4c0ea805a861b07245ca42f983922eaa17bc1c9175107560ea82f71bbe07ba0eac36905ee07541868ddf05f21c04063810483ab0b5c2b681d4861b0b5c0ea42ff83922ec217cc133033d0bde16b8c9085db452c97942eb838e292a172c5cf05b71e5c81942d9838e296a16bc2d3272e016a16ac8e3218507be08280c903dd0b16169805a85872dc49798b6a85670da4163820519d6255c6c1802b018e1742142c2130f71096e11e80c708fe0274046425582da127a121d0ff0d9908ee1ea84b08473388419c883f0c4220f2118c447217108be334866d00bd083611b83b72879016e12a820f041a08bc0d988d706ce083c02d81370462237202dc8d700b61ddc1b383b107ca0ef411c823b0b46090c5ce9439116e229c12c4243875e12dc24b8b9a847712dc5e7423991ae0d9c162823904862dc211cc8d706ce168c1d8822d012e0eac11d8239228108ee1d5809704762e8a11cc25b115d08be0d9822f0471096e3da864304b508e611c88d6845f235c1b383b1045e0fb415983e4845f08bc2678b6e845f235c1b383cf0b8a168c2678097075608ec5d08161045e07c408d87390d8e069a11dc8d70b4650e445b84c90fae02dc11d81a684b745041d6868b04b5090e1d78b61092e2daa106c1b304aa0ec4107820d06ce0a14121842d00b62f1c9d683e517320e14a1c88b7114e4484979871327ee2f02121c3670762090c02d93ad07ca0a641c380b727820b141618282858b159c88f42c3897a2da45cd88e917910a0e25e8bce84870b0c05b824305050b0e1b38298850b0a140e38a56850b08841f788d101520a1432680b7057b135c40e4285838e0a1452c42b5838e297a14cc56d0462041c082829583260672106c255041e09fc45483ef05224eb42d388a9052a070c5718809075e22dc25e88a7041a02da14ac1c307ee2b92148c1c315d50a1640488b7098a229c5258a2714b50a0e25e8bcc84ff09fc0e18ae884ff070c2618ae284fb1b1435f8bcc84ef296405c84c314bd096e45288ad10361ffc15e87cd04b508568bb821484ab06cc0e4825504df1ccc5d34157901222dc45d88bd10061f8c0ab42558366091c10781c904a909762aa8b6a84ab173c77a82550c9a02dc25e8ba884ab09545d88bab25e6228c452425583920ee440087130d3e2fa45d585c50e6216841e782550f16374445b88b91922215c3d88ba9097a2e942b6825d068e0d745508b9484bb377c0cf819d023604cc0af87290a1605b423f840122d909563628ba8848f07240d9823e8487130c26a8bb4847f2ebc2618ba884430e543a28a5e841f083c0d98b72841f2214107822103660d9c1d8931d16ea44041c283af092e50e45be88b7026e229c49883008477046c11842398b9e39ea11ac5bb1a3508c62b6819e841f2214110820f03662e0a107c05b0366083a117c161032d08860d981c916ed083e5c084c316f508362b2857e83eb1b1444e41ef82da041a0efc351154107462dd87c7081a1f142c989190a55073e05286a31c32137a0ddc6730d2904f6102903318fe0dfc09e41698ace219a09ec36b07aa223441d829c819f16cc1d28097019e450445288af10361ed4a274127879a507a081c5bb0835033e3458097158a4502061c567033502f620e802a80c33974025c44f08b611747b2402d8092108a013c011109d001e01393ef009600b4119802d0096009c00381690776079c1b286e10cea028405e82c900c102f61b28841070e440a030c13d17d21cb4370846501220b2c369820f2899012e003816905b6012c0168061181e001c09382d90e7e033c189876c80c300b400381690096018416d8791004e170c1ff800702d21eac09f80bd000e009c09081270e7e030c7f1406180c231a414a8c7080c3012c01380070776) (ReplayFast.packedGroup 6 0x3112156c01318610a660098cd28523004c646427f80262d3213ec013179509de0098c6a84df004c5ec425d80263322123c01318e2172c3c98c750b9a06b458b82470ad6509c637858325e6229488290c30632511462a424780261cdc63842219522088211fc01302c607040d688f3174e12e45d742218bca3ff2109c69d1a8d07d600981c102c507ce0e0801302c602dc0d688f3096a2e9a0e5c1c1025900f6340869d000600f20e3c2371a8644f20bdc12d035e2ab2096c013196a04b42b58b33035a2ec20aec011001e05ec06a412d802604b464d8cb50b9a50ec0ae8ca4825b004c0968655196904b65d8812d002632d42b48bb1038e0c6439c873f0f82058463e41c7802632d42b485b5196222dc3eb8107020a023c1418d7f06d2317a0dec8bd0fc622ec3d985c9017e1b1409381c70965057625a8cac825b06b45994109820a02d406480c702ba06aa02fc7650ece017a06fc1e7076e44cc096936281a30dec9bf409f876e0da468b81f30a6a199c1658108810f0dac8a19033070a0e1c04381e710821f7443d8796810f450c1c780d120661e5c0de80d7031a083c156838b07120dac04f89651a5a029c2b6819f033a14b402081430e5213a42de80870b3a037c2a187510395037e7db80df1e91029e26c80b6813f450c1c3838f1ce20dac1d980a7013e44e4104872902d206741b8856d1095072e1d99143071e0e1c06881bd01ae063410782ad03963d5c05380df0412490c7de41cb81ae063410782ad12ca039c7de41bd871e224c7cc40d1871e035c0688e71071e0dac9db81bd1a2e08240fa80d72486004c1b58875246a070c2b38c6d01cb03940e541bda2860e1c1c7903306d60ecc06b86f5270209ac0f48209248606f2104c36b0036057c26881970ace050a068c0d11f3107d68a1838f20660dac9db86b50ace13441d9838703ea34ec2fe80d704120344337852d033e148405b8443231e113c22e8f60841f004c6bc420986d64edc35a83b31ce240cc1c79143070e07d469d85fd0ace13448c2822683eb21ec13541b98372074e0e98b8d0e362e4a0e9c71d10d5072e7aa80df1f75070e0e1887905e642343a890e483871c4c43482f3219e1d5c84740f78d0e2e9a030d153117e20c40e9404b80c2012c22f8453214d039607b80e51e2106f607380f901fa3c2a0d9c0131b11040600981011785054e1a68ade820312ec5e540a9869a054a02dc01309e100566548013802606cc0548101056e016c0e18ad9002a0ebc3b485a7041212f445780b70f6a4aa40e540a9802628d200ac013146a040400a85cf1dea0fbc0de4015802606cc13f4013802a02a400941d583ea0752104d16515d507ae5e98c0d1791076e59e82dd155d00f611b83d70d5a03cc11b83d70d5a4574109803d021209aa0eacc330d7a30ba0e5c1b3034e35fc4108ae4839319440a841bd83660a420a4c37d1c91047e0079184823b036c37d410b8d524e72080c015115101de45387d7075e1fbc0d38681011e4e02014c27d077e2e0200ac1b3002601dc1c7801300ee00540e48b8700522ec40ea8411172a0ebc24b8d4d175500a60098077039208dc0de826e802b072400a8bb1226e22bc3da82f9039200545d881cb172a44dc45787b5074e05240ea857300ee169c0b08199023604d40d381ff020100560e4801300ee00545d587310e421c441868029047d0056009807703920eec1d381d50b9e15cc2de811d0f3e45cc3bf86810d321c4c001810b0b8a00545ca834d0a260dbc32f81db0411005611b83d7002a10bc06380c901c2047a08ec49b023a07ac33780f311d501de03b81d5041b0dac14c415d828e083203bc1b300ee0b141a540778026041c05281050026026c04781c903aa01dc027820f0faa441447784b70ef901de04781c90026057410787d5220a01dc477420f874e169c6bf81a70652046c17b41d5816e06cc00993ef03a908362b984e4838f10a470241038672040a0c6c2b523a105ee050820c82b3068439e413d841e308207fc7630ef502760d08780802706cc04e801316ce12dc5b4409d802606cc0bd82eb013a0d545b2409d820a041c041857306ed004e0d9817b013a15cc07f801300b60dac3378229064e11d204ec09d027a027415e413d838e295204ec01302f602742b98105020e0dac141409d82b203fc05b81d500260dac02d8105020e0274110824707a64c7409e818d06fa0cea123c4bd10d9088625e834882b3004c6b080ff802605ec07f822106d60ad426a80b70ae606740a3833702c2071c52840ff80260b941108013076a091c07f8b810b8a08b447e8d1f174103fe123817b00260ed402d836b1a3e0974114821f0ca2461400d800f00d6019c0ac80ff0ce2181c722425d80260ed41b5817b0b7a016c26a80b70ae6067c09a8db11b0e1e0a123c30f0025088602d839482f705ec11081b316d508860d9817b00b62d7c390825d0b420e9c09482eb04420cfc161422180b62d7c00983b5263a1c445b0417b848e05ec0d982d882f7071c1dc856d04ee016c1108247073e0b5c0d985a10f7604a40bd840122e10efe13e88c8844306cc123822084ef06cc0e38247077209dc00983ef015e1e446e287bb0ada3eaa13bc1c70366004c1da824718fe09dc52643b9838e091c1dc81b3100d0ee60d98a54873f06cc46842b583660ad21cec39d1472)) (q (ReplayFast.packedGroup 6 0xf2c16e85c70766063421983d5046e09bc18c88b7117222f440788190fc6194c190832307c207e40a3856702120a6c3d28325018e032407085e2831b0e9c1a682bf0e7e0f2c16e85c70d8a1e3445b88b90f52206419081f904ea0dac819888d1076413208bc11500b6045c0038d61242d045e003824c8117022c1cc4115835a09bc0d68007037e0e7a02dc115022e014c02d836b0319045e19a818d022e0a441dc84bf06ce310c123418d897e063411d82b6831b06341dc80bf05b106361398013038e063413980d3000e07541b7879d0ee107560038bbc838f071c1dc8273022e0a4466288bb117a200c3f182870bf6034c188904c838f09cc0094117822e12fc1e984b0822f045c1b1830f03820dba08bc361022b0c3c0d683b88083010c3ca83d519760ecc11b9321008209a410b93ef038e0a72020c73726420dac9cb813f0766010c3ca83d519760ae405280410d9208c43118115000215a423a411587aa0ae465d80430f2a0ecc9cb932106d61cdc09f80a5008208c42fa86810006058c11b83990e1e0b4408a86810006010c27f85d30baa07b2020d32106d602940b180a10e6e4e5c09f82370766010c15c83d504d6127410b829d0536022402080c903fe0e648c1811703a908c60b186810d56000c3b3863d0cf22ad4167870f03ab1e8427f41b583aa06d41188f7082430dac0cf404387da0dac46f829702c6150c1ea83eb0572320429d837f0aba0fb4a0a8105018e041c05892670086153c10d9193053a4b7c05b84fb02d605f40908f351e52092c793454f820e041406380b10086088c93b8450824304840d68b5e8a870a5c46f84d5202e108229dc3d50aba405c09f445188a202da29acfd102e63c92290c1731e410cf609f816f20810ae6290833d275a0f541af83e524ca0df42a182b90a6a058c39b853b027e06222a6c71d0e42338a2a1c5210b6e0f54102835f19ce347c1bf942122aa089c32a933c8a6b058415c452b86aa45041a5452199ce0d7c102800707aa0f941bf9421044e1bcc3cb451b835a09ba289d0690db641aa285c5b9000d0f5e0d681d2867b0d7c1eb920d06fa081419e4505835a0f02281c5ff0c1a012473f44d789ae1b6c36f90de81f7199c07d4465878a0f3c156445d8db21e7400980d308c908c60ea84451efd07560da845b08863dca0dac45f08ba08c20c5c1ad03822e9a0bbc177005206d40ea417782ee062c0ba901082ef421c0bb9006826302cc08881311bf913de2c1858a84071e6410144538e6e1954212445188a6114448a44f3838206b45d7445389e6114c21d8f7289e73d94223909a89e3004c9c944d7a1da135c87144ed8b0a4d12273d0e700f242da272c585266913863e09426818704dc0614299978a0a6426ec1ad02c510b62e685da885706fc0b142998cb60a64123842b08590a665e2829907b6191214cc299194630f466b8bc50ad61734a138583226e310c1e885cb114a321c8828161196e1e22216c299190e1374668842d0c66335a26fc7930cc1137639b8298885b4bcc4529105287e2f12215d3ad0cb50cd6003842a80a7297c0d68a47085a476c0298c3d0ad62b4c6218a9d03e30d8495d4053a3b22aac0f88053116e229c216847b15a6091c0d692f3148e0cd4565405380a6091a0f8caab048e1374029c3190e721cfc54e81f102c2014a26ec42d0b9a1c4c45b88a7035a291c2b585db22422b4a232d07909ba1194331917c89bb0aa415782ac85b7001c16d446188c23a2c7a74461908a115c2259052889b358c226905d08c2417a226c44b089a418a26dc5df24961762189c3132251135e373907889ab011408344d18b6e509a267c71b0b56226a097c15b025d132e2e68795040513260d783c6898b06bc1e0441d835e0baa1cbc1af04f90e4e2ac81de848746241214381872e0ccc20e82f90d0e10b2020c21103420e040ff80c9000a347c020816d144646f40b1421186d60842151c79521d5078e002809907260e04001868104d6078a108c3d507020f9204fc0df03ce027c385809b0546084212ac0db04a9130e313862d0dfd119e23387d317c10e3e13781b1071d12fe1dc81b106dd12f62d98182896f1ba437186eb21b50af615b8683057912ce22984b2850b0f5c3a18284867306b45e64247972206c462e81ad162e0ce412394328027004c44a409580260252003c013000d058e009816287cf004c1f344b380261862257c01318d912b60098d6a8957004c256449b80262b9a24bc013153511f60098a8088cb004c5f1445980262dfa21ac013160910ce0098c4c885b004c567442b80263392214c01319a910760098abc8837004c61444118026314a206c013190910160098c7a8807004c64743ff80262b221fec013199d0fee0098bd087f3004c5a943f78026322a1fac013195d0fc60098c4887c3004c67043df80262f0a1e3c013173d0f060098b8e877f004c5d643b980262f5a1cfc01314b90e560098b2e871f004c65a4377802632821b7c01319650d560098bea8697004c634434980262a3a19fc01316290cee0098c5a8673004c6384337802631ca194c01316450c3e0098b58861b004c5ad42f9802629ca17bc01317e90bce0098c1e85d7004c5b642e58026306a16ec01319b90b660098cda85af004c66c42c580263222161c01315a10af60098c3e856f004c62542b58026) (q (ReplayFast.packedGroup 6 0x3c41dd8099014201ba078c283020d0266003850b00aa0eec083809b014a058c2ec81890b2202cc09d878300360444132826101aa10bc149821e80ab0154083406f83d2466c013405580aa0eec050850b000e1e0c353845280db142c1dd87830d02000c3bf9139000e174c083809b03fa143407f40558a160eec02a851727de07f408340558c62001c28583bb020e029405081fd0166108c288872d0e4a509c11e836d045e017c037821701320244036805481334ce4166832f013101be1dd8223198201bc32580f0847b10b40034099845e017c111806d04be0264217422f87760874117869910fd015605280548163001c058423b8a1616e405841c7838e10ca11cc86104723e6c1258fa684730924127902684631da40954215853e3d6c223908083730d5c33e41b589861092075c46f08a1039611c80b6816302c4075407d81624eb403e40b180ea3bfc0548367016202e41cb40bb89d2159c09b92f081632f7410740af8abe02da056c0bb1a7d02362bc808587960a2a035c08521ce01ac87d4085810a1d1c3a990d8810b43a43a490d080d71d3486b405589fe058a028d3e31ca100c6035821b0062056c0288107020a020c046802a80a300c410d833103f2051c1a3805100aa509c2e6804d0b720dac1b480ad04760f1404288a5102a06c4528831f149d02b66f880ab8d92012e0258475016d0156018821b00ea02b46f880550e510146018815b04360cc4035834700a200ac05694270b9a01342dc836b06d2136c37c86b700be49dc1e18df1015502b603a8df1011b0f0c022804b016d0146018805100ea37c402ac08306d608c2028c05500a20e34018821b0662509c2e684f709ca16dc10a821706d6158426d80af0df24d8404640558062086c198806b015a0dac118942706d2173402685b90d6a0152056c21b06624d8404186f91be201d42e685df07c6136a02ac37f06f60d1c02a82a106d60da435b8231284e16e405580e503721f0a055c23b078a021445291050f0e331439f8a50810b06c43de405f836a11cc05b4055a30a0dac32b805480a301ac0f18031066201440428083042e0dac135823106f202ba02ac2310df2173426d40519be201d4a1385cd09ee13942c38215047a023414983988063086c198806b00a2085c126847500620e443b1838300be18b420784130c621274055918102ce478c18280ad1f3201542f28a7114ee29943918da88157086c126847500a200c402f840f082e18b4198806b02ce008424e8dd48063090410d824d08e61504018833100d6059c010926704ba11d402891850caa50ec0838737020a124c0588293051e1aec020836c80630cc403581672302499c120821b049a11cc2a08475042e478c32a943b0bbe1cdc2dc84931c7a02ac1368f9900620d943ca83810bca2a447fc403184360934239833100d6059c8f182410a8250ec32a80ab1f3211d493392290c1e085c39b8163230210e41b682d300620704133c559154d0906198821b049a11cc12e853d0a8211d41208495066201ac0b3810723c63e6403a425da4ce0d0a120c33100d6097493381670042090212ec10704360934028833100d646141e1800704360cc4035918302ce00840588237020a4d8414983990766099c37c805b0f3a135a126c21b016e49dc0da424191b601d2065c4231d5e1082028c21b17b619740da80b6806314b40188ff11f8a3dfc81480cb20c500c60188f4f20363ee401990f30c6900c637582411e7a3f4c7da8051006212ac43e90230c7615148164241848200ec0198f1c84831bac0f287eb232e0d0443b85eb094618ec12086351ee215147c242419f8615147e340cb807643cc065423b95262a9c556886f150908c60828efe8413062488f8162838f071c21a81ed835a11620e3c1ed226e2294882820908360f4c1b0931d06fa071c22c4209a1a60ad20f6c2ad036211620ead3070aa1052e120868505621eb2054c0d7083a03ac043c0a9010e01d2092c07b06e9034613e880908b102a600390330f2e02a42fc80a920661bd413d40a9a0660ecc1b59145241a02a416d81e9024a1bd406881050136082406a412587660dac90688750213041c082809b101502a600390330f2e0dac8a28387076609ac43d903280af104402b82c480f71cfc1e5834d057e441440a80a910361e1c190845904562e2203aceff01d607b416183b500ea31fc23e4075873e3bfc0f682c301d60754084903307ce0c6445c88190b961b641da8497079209cc35f836b07ca0e141c3807505f22104092834880eb1afc13986d9075608b4154807500f60c2c0a541ed875e16cc0ea849701d63bfc1cf8c41287e0d2445b83b106ce229c979876f0e760ffa0eac0eb1dfe0e7c1b083d3275a0f941a4837d076a0b0c1e98361226e229488281c7a8920c6203dc3cf00f61e32011c795004506662a68246831b15ac0cc412b80b60454084812b031a058c1f781c507290636084805b025635842f3412b84de06bc084411786d213d409580671c19042608b838f022e0454186840305860dac13783c902120cdc1a682bf0b961cfc3c488b71172203c40c8323028e194c12983e08213016c08482f316f210cc13782dd0756055a084c3b305ba1cfc084836716f24404219838704de0c649e088bd08521f8c09384b5028e1fb412e4109866e0d3415f93ef0e7e) (ReplayFast.packedGroup 6 0x15ac77f413d835e08f209cc1c7027904262458f5881ff122c09d8f4a819f12e4058c0ff14b1024e2e68a7e811b1c1440980b10e6901fe1b4829480ef130c8aa406180c22dac09c8bab07f601dc5ea8c99019e2f4a03bc139175601845b583fb0766347c5ce873f0ed201dc151926528c22df41b28ae5171a074c1d4808d030501de09c8bab00c22dac1d98d1f173a2f4c0848ae506d631fc8a18b7d070a16cc4a98183116e2e3445a807680c300a452d806100fe00a452d8093054e04e45d583fb0f2a49941b2867703a641f203fc139175600a452d807f00c301845e9409382722eac1fd8b7d07aa024c65d8bd4812704e45d5802914b60fec0498bd3037e518457240938d0a00a452d82b10db20eb43b4813917562df41ea85b32252024c0df88ad115e2b943ff87b522020dac12b81a7171a074c16f814a827300a40e28a5a821300a40df8a5a819f00a452d83fb0f2604e42698bc080ff00a452d83ef178212ec5e44061898e2f22014c109171a01fc5ce82bf0796033c5e9802917aa05ec5b5868500c22eac1d281d3225e0d3439f881110321ec419182e9154205c408d855302422b9203fc0cf17a600a45ea817b16d61a140308bab02120ae45be86bf05520d7c0e986b520ea0fb403f90708053033c5e9817b16d601845d5817716fa0aa4069802907f61e4c83c406182122e341a9817b16d6033c0308bd282f70fec00680cf03d62eac0208b7d07662f542d98109171a347c0c18b9c8213033c5e9810917aa05ec5d583b122060d9468f9397077a2e745be873f12a622dc45d88a7100606a45b581dd8b6609620d4c6bf075a08b415481dd0cf505ee08480cf03d504261fd817b02122eaa0bdc793046504261fd85b9040501860308bc8819f0fec0678b6b02122eac3ca8233019e2dac1fd8109175613e41e98b9d00822df464c8bd50b66060c5c640cf819e06a40bd8233175506a61fd8795175605ee11b817a819f0fec0678795175606a412040cf87f6033c5d581a9178216dc33083fa819f0fec0218b7d171a033c2bd8bd4819f08b41e783fb0996033c5e0423787f651845d583fb02122dac0d484d1178106a60d48bd507f616bc3459141179222b423c8849012e0704246821515ca10042ba917083530fec2e681a882130f6c0e080f115ca08dc18b810909e908de1ed80f1001a2f542d98b8d226e22948828237173a434c5e44237801a08dc5ea4241978216dc101c1c1284e2b920f5cbd317aa0f6c1fd85cd04062f0435888a5220a07aa11bcb8d078a070457283fb02c206dc5e4873922ca171c8a6417b83822b92080c5cb07a206c49f5817a81e303c40808a5a81e306bc11b405980b20714078423f835e06c46e4423d838a2ea211bc1c5175508c682b905f03d2418a104d0550412414a05bc457016d08be22a80b68457133405b4217898202da10ac4b5016d084622580b68413112405b4201888a02da0fec443016d07e621f80b683d310f405b41db887602da0ecc45f016d075e22d80b68207159c0814131821e04c20dbc56b09c1027e1b1809e81bf0da406f4061878a0182054c0a90bcd00d601a84b2835349740034191a84a001a0c4c12d155905de47d800682bb08ec712415b8c4e00b20acc0b708c246ac226413b889e02da088d27509d21b5a085c24704022ff2081c4e9107249d40ad8102820306c455340ff83622a92078c1af174d03262358074813b04dc1b3819e810b0f041e3809d010e0bac1d2807b010902763cf879b0db208c2042c0850b8e09f2042c8a5078e0f041a682bf07961cfc58087891172206419081f9010a126c89b822b112e0f1c1e0834d0e7e04ac13786d90ec6001c3cf8075076a021c175822d08b20f54108839909a6136438783df016e02743ad865f10e90276389872107f615cc54a4085878e1cfc1a682bf112e203404e8085025609bc390860b000e0fec05b807503b6040204ec73f0ed21c741d4879b010a15e404e876e81430ebc2d981ad078e0f048b2809d80f62292037c4b700de144a04cd22908a501be36f86e520dd01b6075831b0df9015691081c1035a294a010c19f0312058a00dc371231d0036285800d23ca001a006c105000e142c4609427001a006c06480c7000e010402a810b00560564010836d03b201bc2b48539009f085405b402180360324063802b009e0154085850b0ec6027400d823707761a640d4400d809e008400d80c9036e031c11b80550216001c28583bb0ec6026409f815d032200ac00681130b3a120433c81d700da09aa04cc0070a16509a027c5cd000d00862b180068037001c2b180550216001c64c850b003611eca13823e8037142c02a80210132035403480eb11f2202c02780071932006c013810b197602840a1873506e21c143848671068a15d41b6806e814313d411f40218042026604d81068043001c28580d5101601a426f8021013213d40038c9900aa042c11f4099800e142c02a80eb11f232641b885690ce1008628580550216001c64c83bb08f61e0c0838265043e0f641b1823e8037008400d80d480df065c0b181d9088101b62c9848102320bec3d1405580aa01b428b809880ab0154050806f02090286003879307d901be0378099820e142c1dd80a503f901be037815d00de001c02a80f10c8e32641dd810702c608240c9813103fe034c0bb406f80aa)))) (q (q (ReplayFast.packedGroup 6 0x229c9798a710b6a158c274859d08ee06f4537415380ea405c538940707a6299c39f8a4b0b960ef40ef8a6503d2054a0efca4b00ea077c932836704e1077e52583d514c6014c5cb88b7114e077c9798a7683bf292c1ea8a63172e22e43d883d314ce01d423d8c3d0e26077c51b41e980ea1c4c38e847b14ed0666175809707bd06561e883c5077d05ee00a86c50559056e3c781910d3e13b49a884690dfd02ae055810682971c6c030413183620f1a016c033267900861d8807502f600840a5802d059204c417e414b8b6a15bc28c850d0a2e37a2016c02d0762480c17e8303070a0b2c31883e90f261cba016c5750ae23842010c02d004202cc02484270c4e4eb40a5402da75a00840598195005a056c0a5419580ea16d432a807482f701d439b91ac82bb1c6c530410b806619c207cc6f900de016a062c0a704560a6205bd0b5218e18747ca40ad815a02dc7b581e91ef102de10880b7214102b685590bd0c3a3e0a044c01320f1018e0cc8170806b17c447a40338c4e188c335866d0be202b401982990456014c01a848502b900d6056866b0cda18a431386230c4a00d40b8806302f2047404480f9030a408482980c5210102261b4824701123ce47b082e303fa3c640ca8f628113122c0c2902121320b8c0ca8fe480c719b43118627015a19ac01982990456014c01a80010c52042c10d811d040604140838063030a05f40b98fe503264022031c2990456085402d8d071e723d847a58f45049607f403184891ec63da42ea85d3011216747b081fd1ec6018c32485330a623cb42188177108e1fe402e410b8cda18943118627015a19ac01a81710c52047407c8185030e420207ccf391e9603147ad40e784963062062c3dd04960b840858231048d00d633685f10cd602b40198299045623d402940338c4e00d406280ad0cd600cc02980f91e950316056866b006603f402940358cd602b4019805301fa19b40ed80c10cd602b401980530be23d34060830701ce3c2a019c66b015a120c314866d0be2035c0bd88f50066076c01a403f84960aec0624035806a183c7a68f3b049600fc06284370fd209cc441924707e63dda019c66d0cd6189c31480ad0906188c06b8e8702f617c447a860f045e06148299021049600cc21b84fd04e61fa4923888307e6427a117c05b0b6e17c47a58f391ec2092c60c84a904863da20bdc6230c4e19b42f8815d91ea0472056c66d02ba19b434981fb014e2ae433680a700ea02b43b486270c4619ac42f85b70c0219b405386930c46189c03a85b710be02b431486250bb208bc0bd823302e24f8493b85370c1a296456185cb27a2126454c42338e3a2a2c1b2823197fe440a117d42700e902b63368693014e1894056823100ea11ec563415d8c4e188c335822e815b19b434980a7015a01d400382dc815b19b434981fb014e000431386230c4a17c41188aa50466217c3019351093e166c23f8ac72272057471a80ad1516463c561872102e108ce56085b9284e07d2118c6270c4619ac336822f8be2455447a820b823a1ba436d905901823d4a08ec11d03b606147b3411da13a03047ba4019805a494c2f8811d0032463a07bc1c1035a03da104cf1f04023c6a102cf81030a42ea101c20303b606147b742039efa030485241a7834e06c42d6806083e703047c340f796c603dc5d7408b811616720eac0c1091642a20b8c171214206147b54171818205c20e7c545038504762f9841909010406080817d02d63cd2080c5211f9d03fe3e585f6817b0a1406a4017802e16dc05e8163275a07ca079c64f11e9037e28e810681b703fc82a80c11e9d02f600b856b02c20d740ce4091820203c200bc07d01be05841ae801724ee054429b819c802f037c3bb823b0f36005c0b080910b3e16042c185510a921ce43a187410ace17040e780db023a0bc437f83150d6e036c3bb84651bbe209c7008255093e082c04786dd06f623b408d81a711961f5200bc0df02c2377c1ae8777012208ec16385810b06005c4ab82850f361d048c785490ace170408e825b04aa02f407940df81be08ec51f40df8f923bd2048c2050f923bd402d823b040608143e48ddf056607543a187f70416117404880de83ab058410185810b060752102c23b0f2d080e1ac835d1de907e60038074824f145437d409b820e230404d8728813b159c04e40bf879a02fc3628809117622f440187e3051a29e409341eb835a09fa0d4c0a7148105e60bc805b0b9a016c0d4873716a906a6140805b0352091c9d68b2508162d7497988a5220a50fc57441a983522d54094805b0502102c5ae9137115e1ed42d981c7875e50ba0d4c73700b5066e11682a90d5d060e118820903f208bc82e417b814e1a4c520414d8c2238020a5c85d038500762f38087030605ec0a5801d0236179c1ea91010db204ac1b58c7f07da0e6c26284c9057e0d3438e814d010905ee0a585e7010e0d840c18c7f07da081434d837f02f500760d485e7003a06bc22c836b272e0fb40cd80848353179c04382a70839060e20e82a7041d00762b6801c8297016c15880a8803b154c0a5856b0306021c20e84c905620a9c095820f272e0dac26283ed0e3a0d3400e80848307052c2b5808706c24c741f6841d06fe0a9c107820502f720ec367411fa7c6380408f821e82ef3db40ed8f7a82e3076c7bc414b81ae) (q (ReplayFast.packedGroup 6 0x1ee01e83c7010a229202bc6d9007a04ac1d7801500ae0f1c09283c080af1b6401e812b002a0284044811b011a015c621832880af1b6401e812b0112046c0469137114a4414094806f00da01d40fc943f081a0fdc03d805703de04e2046c6d9007a04ac00a80a100de01b40fc834b067e1044a1f88b7114e44843898235095d022636c812b0b6601b403a8089082250fc45b87d7038d02262d9806d00ea44dc45787b5038d01ee2758567025e4bc42928d3680df120c01e801500de2294882807b010e058c0d6807f078d01ee03788af0f6a229488286d9007a04ac2d983af002a02342fb811b011202541e3807b0781025624186d9007a04ac00a85b300de22bc3da88a5220a02342fb811b011202840b1943f08220bdc59f83f70ace0482046c4830332025ca1f82f6811300f400a83b100de22bc3da88ad109222ac3d888a5220a120c36c812b00da01d4044808d02c60d9c8808385020a041c0418c12811b06b41e3814b07260182044c4830db204ac2d98015013a058c01281ad012e1a2c1e385f721860d4439f81810afa2a843af848d0e26100403c85650a5101be241803d002a1b64095913722424bcc8a0871300de009429582e507620d9ca024085a20a01fe869827c80df1b6401e812b226e0054043816303ba141201ec06f275a00f403681f900de01d415c807f04de01f603e913680ff00f403681f900de01d415c8139010a0d8403f408580da07e40f58809116e06b44539137061900f603681f900de01d415c8139007a0d5411683c107a60d7c68f837d017e09da03fc07f000d01be0268ef4807b01bc01e861280df00f4036807500de4fbc15c808501120f7c1e0807d1ab90226036807527de1372042c06d00ea4fbc0b181f90a3501be77a803d80de01b403a81f91ce206241df879b010a0cec89b88a5220a331408286b702f6031c37d812700790216036809f00e901fe0b087ec80df01bc173407da2960342037c3db002a0136003816106c61fb200ac08d002a01b41e3827d009a01d40448ef521a622dc453814f00c201bc175914107be07bc5418ddf078101be08280c7094a038404d87e6809b0054046845900da01d402686d91dea01f415282eb020a045c03783c080fb01b40268ef503f21e6c03f808500f901fe0368f5903f215b42b381d9018206cc836905b06d2199c08f404d811200541d1806d00ea07e402d879d00fe1174069804d012a0aac22c85b3105e1a0437382bd1d0e13c40f3821d095a425203fc089002a0e8c0ca807f015206c4359827c8153005402d82af00fe01b477a808900ea023413e82eb062e2a0c1e0408d8362005203fc131002b02242d983af077e00542e384051dea01b40fc879b21a62a0c45b833b114e4bd43b783f50e261c542b384e9026e4bc4293837700fe160423c93fb05aa419c7f9881f037a0432044c06d03f209bc03a81b1025901fe77a855300da01fc03a40858cde2f6c32c407783b63cba036c3970bce37c406b85e1010e38d490d8077015206bc05c806d01d101de05485e70bc24c741bf82630172083a036c06d010901be09584bd078d01b61b38bdd08b101360698088802707ec0628052800f0134a19806f009a004c0b080071dfe01b402d82c1020e04140418077040623d4034864f017a12bc2734077a57e0114700842500ee135a036c04d00de3bfc0828107058201b402281b480db080c9e7806c800f01bc003407d8212419a037ccef009b0bfc2b5806f06c20132037c2ff0ad6013417f856b010e01bc2b3816100fa14041128151064e14dc075407da4ee03ac9f1822880df0bfc2b3856b002605841b1803300de01f4026808d25aa49dc0b8408d87a61e4488084ae80fb00740e4867080df222c0cb4051891607f409d8f60809b1e6c003c0071dfd0076019915a802f122c09d8f6a8027004c2e6804d002615ac2e680170d6a16e42ec4017802e004e009801d000e014435a87770f35014600381610ace08443cd401d80fa01440b08eff06c24c7496a83b5029249dc00e405180261ad43d183710eea3bfc3c8805b223a1b34037401386c6077c11880c3000e33bc35a82c7011a016c15988550026034c22e80b7076e0142046c23103be030c00386b5058e05840468151029249dc0288202811b023418a862b0dfd030e0648eff07a6157419586b4803b159c3a08075003a030c9268c35030508c60b0825283bf405c119835d03be1ad200bc017284d07c603a803900a61e54a1981f10072014c03a8795075e058c0d68a510e7e0d443e7901700c107c601c8053120e01d201cc02109720ebc2f688a5220a01d452c943f035a2a640f881628043295c2e58237158208ec54b90c3116e229c89092f30e262aec1188a8900722a8c52b8075035a058c1b381370ae20084294423b84622a2401c93ad154508de01c8aa300ea295c61e84dc8463295c11881b1154508c61188163035a295a118c07504621cdc55d423180ea08c40f88a96846715ac95d423194ae08c46bd8ac0846330f403a422f9efa080c0ec90c104571354700415382a629a40d88a4a83bf16e4a05415383be29dc0a983b517e201d20efc1df00ea29c452581e914ce06b451b81f18ad607c2108c361033907a6176943e83bf1cdc03a415380ea17341c4838b077a0f541e98a631496299c2e5873f02a61e4c3c48a77116e) (ReplayFast.packedGroup 6 0x8047994045841201140c28fec808b07641044037808a1094299851d0a7204140008065048a125405492bf008a06d4056402f80ee3cb2016cf45030a40ea00cc4d50849002e00581db01823d32005cf4b030a414a004c02d0016047402e91ab00da3804022858d0032002403f40198032002c2458204801300b4005811d00ba46ac0368e01008a12842cc93e30032002401781851f4e03bc01b405d8032002c24580a1040900de136823902a500be054822b020e13542868495268d0066005811d005a3dd40fe820511163464004802f1f1e02a400c8045029900be005811d005a3dd40fe8205014246aa016c00b005a3dd41008f86805b07640c290be80333c240d28f2080170064005807903e50066005864f27c20c1c00c802f005a04140608f35082a3e22017c0c11e1d006e05081f70d6a087c144836c8033002c0608f8e8017006400d807b006e01c40399277207e0024040809d0a7214dc809800b063a01743f887f5232e497c05a852f01422f8424a93e31fea3eb48178373005e183c2f881e5231e0b4c0a040818916432a039c0712326003c0268e0080e3006c01b90ad00e23f9c32783071f824f848059277207a0754071853708ce0c740054071803642b48c9803703aa02740508bee8033006c03d80370012006485693e100e2075200cc0b50032032c008800f231e01cc2f8841f234e049203dced11d1a189c0a24071813a037c0b1403780363d9c7c386270c9e00dc0388422806f01b432786271a3200248c99277060e02d40078f471e1e10940508093091e01ec78480dd02aa02042878f88803707647b3801b03ae3e0200dc53900364fc4080813c803702849f18f3f0c2e14e479a8537001614bc05a8d19001212547849277006e3d1c02e87f1232e079416987471f164a2c00d401980321e9a06fd00b02e63d9a057c1770182061485140ad8be2042c05e80af22aa02f407580df014a02b411740afa7c618a407540ad89ae080405690df20da039c81840ad840212a4871407d8112021200bc017020e01f404b806d0a39005e00b804b02f6014200bc04b01da021437a8129002e058c05780f301f9005e0428089032201440268183015a005c0a4818d8362074a03ec0b500f9060e093804d062a189405a872f0e0e147a0c0c4e9029505ee327810a82bb062c2798683039505460be816b1e6d04f604e816280a3014407ec0fd1ec6076c7b8405580aa266207ec18501824262058c13d016103c605a87290a7e054206dc1af179902b6056809d06d24f840ce40ad813a24bc026809d016a04cc07c80c30a92151c037818f062a026423680ad01b603f414a80f08133189c04c415b898e0a620abc693042e014a0a8c06d034644ea0a7c05309722a920a5c0b50216007444341498d6a1f0c00bc0171f06030485540cf8292014c06780208293016425d813c828f46b411140f1847e0574078413b8d1e03c209cc6d5038500560c680148263056c00a402380460052049c093002904be28380148257132c00a4129a6a20052020c0410029032e0658014824f509400a41258a060052090c33d0029010e0218014823f06dc00a41178cc2005208acc3d0029026604c8014821b0a5c00a410989da005207cc4f7002903b6272801481d3136c00a40e5a8160052070c9070029034635c80148193142400a40c7a876005200fc01f0029031627180148187509c00a40bf8666005205ed017002902ee92b80148173499400a40b7a4ba005205ac5cd002902a62e980148143158c00a409f8ae2005204ec56b0029026e2b48014812f16d400a40958aea0052046c78f002902263ca8014810f1e4c00a40858bbe005203fc5dd002901f62ec801480f7175c00a40758baa0052037c5b9002901b62db801480af015c0bc405b8c7200342cb4057802a058c2db85cd0caa1cdc34988f3002a102c5a58ae316a24bcc4529105287e331459082b910c9013639b8014802703140098020804b11c40724015809a01b402b8015004a07e4691405780fe021402b807d0781015e02b804c802b01bc0368075009a0ae400a81ad05d6009402d806d03f209bc1e3831304f901be03781ed002901be012805b00de01b403a807b00fd02160d6801480ff045400a406f81da0056012805b00da07e400a830d0936013402b833f226e2294882910d04fd015e1b28056809b3bd400ac04d00de40cc00a407ba552066a037c02500da07e43cb4057804a01b40fc8bbc807b118c11140258db200f4095806d00ea0054037805700f606b41e88025081a058ca1f85cb116e01fc45392f307f9009603d8057007a005436c812b010a02740368075035a0ebc00a832904fe50fc45b88a722421fbc3898681272e10d40ab8025014a102438b408580f606b436c803d025602141fc81e90651021601e807b07a2005402b86d9025616cc1d7806d00ea021c5bc8367020a02d42e5808525e6229445787e10f6a06ac0a381970236071a042c2e507e20fdc0ab82d680ff44041c28367076204dc18081970e26051c8908105114a02d4a23407b807a015c03786d9025616cc1d783c707be01ec89087ef0e26052c340807f116e1f5c0e883c72242052c03f88b90f6222dc3eb87ef0d021c4c39f8015076216cc05d849b06a202bc3af939704b20d94881865f004a0e1407c83012546046c828824f0bed))) (q (ReplayFast.packedGroup 6 0x4402b4009820a041c041800901aa0004005812f1c89002e08380a5009a041408380830012035403480270002026c3ed40098016002400586f9009a000404d80aa8017005c01880430112015c02082b9009a021c0839397027e1ad4024800b0029005e0648000801b06b4007400b825e0002004c66f0001001604d80008007035c0c4803103960cb2000c001000a005c0188107020a020c034831b000614e447a9277014214bc2fe85f10446089c06c802b001200f409f81f70e6a1be4006806b00ad002617782f50231000e07980018062006c02b80450216000402d8003017e00a40044003802e006c022810b0002016c93480050006082c00c8799021617f41b28c3500c5000e018801b00ae001401b81068003041c027801b008a042c328821f005a0014000804700e500060028017009e006c0228035039a0074057810524d2002c0008483021617f431b80330062015c06b8193259e00bc0b881730e06187c001820b0012092c01f81bb1ed1000e051806d016a005c01886810922000c0b788f680170014005402d800a002c0278001014601b4022801b02161944934803100ae001405a80d7020a00d40be816b007600bc032926102da13bc2ce84910416002401f8437005a09e47b4404f808a00c400d8057000a087401bc0370209011600280ea8037001407580190112018402c801b031500d6037818503b63ce200dc005002e0064083810500b200d4027821d00ce1bd4004800b01120234379807500661b6401880d727de43fc051802301f6006c16980450496186c15d81e080b3019c00b8019020a041c04186f50012001400580a1011202343798075006600c40b193ef0c0643fc0518023009603ec2e3801b00e20f74027821d06b601642a98af715da01dc57e4071802e028400280b50062035c0c48b2d25ea1c6c4528171220a0c54861855102ca2c6a033c0190dea00240828107000a002c04486f30062086c10c804f07ba00d40b193ef00462bbc02cc24b008b01640374037809e00d60c3817502fe00bc0c980728033080c002c005002e4fc426a80ca800b02d40008079002e041c0828019092a0014033822301424f8a00cc079020e4afc018803500ae1be408284d5002e1434277801903fe343a01ac107016a000401a807909aa005c01880710c22125401b8113008901c60828031094e01c40024035802e028401a801880f3005c050822a80e301948de4059830a0162037cf3b01824082035c3d700d605ac7f480791fed01ae80a80792019018610a802280bf01b40f88a9e805303dc006815c801f064405a80c700fa003c09685b3000e2b745d3805f115622bc42c87b500c200a438d8123140e121c2fb4061816a031202fc07d001e02d409692f3018a2eaa007c017016a070400740598952076c7b4405183622cb2025c3af074204b2002c1a1000a05b40f1404987ae054429a4047818206147f24031813a009400380bb00de030a012c09d00b20094003803106d602740a5810b0ca213bc0c0821f2682067a018c20d000e04bc038402586d60094018804a804b011c04e819d033e045435a810f028601240e78024808f01ac04e819d033e043c02f80b5025e011c09a8050808f050c0248047004a49dc112404b813a067c0ce813300be012c030812f01e204e2035c09d033a05840cf8061004a15140e180f50a7a057c02f80b5012e04dc09a8169034601ac04583b318c608a2035c09d00c200946fc822680c302740ce8161033e02cc02481c300c204dc42e806b07aa2a1a035d14311010186024885d084d017e2c380c280b30d9c14a8007018601b40384031880e04dc04f819f06ce00c4003879880a303c40814031812e0392011c05f00b2008c018805900a2001c04d8061068e02e4479406180a2154c03081ad179d0186091871b25e61694455885900f2081a018c03100de045a02fc03101790166003803102c601b408b4051810a00c6044800711e5008e0d68060802b391493392b102cd0046044810c801f001c0b1809b018d001e05a809d018e0054011804d083e14741098015000e008c026841f10ba008c00a804d04a246ac04e841f0be2108400780111b9a14748cc806b0112005c066918f02b204ec716839d02a5008e0188015013a008c028919327c202743a7819d06d23682018c09d012e13a42918015000e02d401185770221008e04e804a802b0254026812f002a067c0ce80230a8a19bc02580491c7a070a011c05f08da012404c4015806204bc01180150162016425d807a802b008c04a8127009a0da40408015020d02060c687c280f7047c39c8095009a049c01180b10b8e02445298e8f0f79005604a8031002a0da408d811f0e72030c2cf812f009a049c011808f0ef234b403d8061010204b45c387cb1afd02060308081075e218c45787b5034d02065e78b931afe171c481407b8b3e06c407f812c80630254018812f009a19bc0a3804a80ef1cfc267407180f601c403b833902c501ee038807b00ee1372038c07102b6008203dca5909a62efa03bc013012a0214067808700ee008414c84c7035e2efa03bc0cf00e201dc06d805280ef134c01c8ac680e312e425d805280bb055c0d48178808b01140b5807100b901ce78d81db1e31017602e8f2e80e306140ec900e805f00bc0c280c12011018e050806280bb) (q (ReplayFast.packedGroup 4 0xc003809b0001001e0028025000e058a001c00302f1000605380008013000c05a80e8800b06fc000c003000200240068087000a002c56340058002000c00480050072014a006c0850136000400180050025002e00280210972014a004c00300020024002814f0041002600480b500060f6c04e80e8801307d4002c0b5018e000404e800507b60152003c0b5018d0016002812f000600040ab89c300b9001605a80d10006000401281571549000e0018007001600240018005000e0034095842a801b06fc58d400b81c24882004c1c500070004002800900062a4c00381c11475000e05a8001000a0024001808900be01fa004c001000e038402a4005816a000400280890172000c03f80970cee001c00f858906ca04240908221016a001c002808900fe01b42154005801207140024009816a0004002834f0006001c00481631492031c2a9873f099e028452140098382001600083090006001c0028a3d037206240268267154e1c6c39f8b0e800b000c00381bf1666013459682ed21a6008a001c0b5016d0006000803100121adc002805702c6026c0058131010a03b400786f1198a1f1c45b88a70006012c97a8050800b0004002809b0019001608380170012000406982b922ae453c0208031000a03e405a812f002a152a005c0010062) (ReplayFast.packedGroup 1 0x80070011000604e8001000a058a000c12f000e0024002809d0002000a003c005004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37447 : (runProg 6 (evenMask 217) (s37447,get4 s37447 0) p37447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7332 u88 88),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4615,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6394,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7688,(R u1 Z195 1)⟩,⟨Z1165,Z4821,Z1165,Z1165⟩,⟨(R Z1920 u103 103),Z5667,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6536,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4095,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1356,Z4969,Z1356,Z1356⟩,⟨Z2156,(R (R Z5984 u68 68) u88 88),Z2156,Z2156⟩,⟨Z2893,(R Z6708 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z578 16),Z4388,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1487 93),(R Z5231 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6162,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z6864 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,Z7522,(R u65 Z28 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4668,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3866,Z7738,Z285⟩,⟨(R Z1198 u88 88),Z4849,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z5720,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z6576,Z2775,Z2775⟩⟩,⟨⟨(R u14 Z471 14),(R Z4203 u79 79),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1382,(R Z4994 u103 103),Z1382,Z1382⟩,⟨Z2182,(R Z6020 u68 68),Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R Z6759 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5254 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2330 45),Z6214,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z6975 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7625,(R u65 Z66 65)⟩,⟨Z1095,(R Z4743 u103 103),Z1095,Z1095⟩,⟨Z1822,Z5555,Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z6466 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z321,(R Z3982 u79 79),(R Z7786 u64 64),Z321⟩,⟨(R u29 Z1260 29),Z4874,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2037 40),Z5769,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z2802 63),Z6636,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z509,(R Z4228 u79 79),Z509,Z509⟩,⟨Z1410,(R Z5021 u103 103),Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z6064,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),(R Z6802 u68 68),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4519,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u29 Z1555 29),(R Z5278 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u78 78),Z6258,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3357,Z7132,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7655 u88 88),(R u1 Z103 1)⟩,⟨Z1131,(R Z4782 u79 79),Z1131,Z1131⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨(R u60 Z2639 60),Z6498,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z359,Z4033,Z7838,Z359⟩,⟨Z1322,(R Z4928 u79 79),Z1322,Z1322⟩,⟨(R u40 Z2055 40),Z5845,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2847,(R Z6672 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z548 107),Z4336,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1445,(R Z5210 u79 79),Z1445,Z1445⟩,⟨(R Z2264 u43 43),Z6106,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6839 u68 68),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4559 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1639,Z5422,Z1639,Z1639⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6356 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3460,Z7244,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z7353,(R u1 Z11 1)⟩,⟨(R u84 Z969 84),(R Z4631 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1736,Z5469,Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R Z6402 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,Z7715,(R u65 Z233 65)⟩,⟨Z1172,Z4829,Z1172,Z1172⟩,⟨(R u40 Z1940 40),(R Z5682 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,⟨Z1360,Z4977,Z1360,Z1360⟩,⟨Z2161,(R Z5992 u68 68),Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z6726 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z583 16),Z4403,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1491 93),(R Z5237 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6874 u68 68),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7546,(R u65 Z32 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4702,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6438,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,Z7749,(R Z294 u78 78)⟩,⟨Z1205,Z4854,Z1205,Z1205⟩,⟨(R u40 Z1983 40),(R Z5727 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2780,Z6584,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z478 14),(R Z4211 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1388,Z5003,Z1388,Z1388⟩,⟨Z2186,(R (R Z6028 u64 64) u68 68),Z2186,Z2186⟩,⟨Z2989,(R (R Z6767 u68 68) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z729 16),Z4462,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1507 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6224,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,Z7017,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7633 u88 88),(R u65 Z70 65)⟩,⟨Z1107,Z4749,Z1107,Z1107⟩,⟨Z1826,Z5567,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z6474 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z332,Z3992,(R Z7796 u64 64),Z332⟩,⟨(R u93 Z1286 93),Z4884,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2041 40),Z5781,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2817,Z6648,Z2817,Z2817⟩⟩,⟨⟨Z518,(R Z4238 u79 79),Z518,Z518⟩,⟨Z1414,Z5027,Z1414,Z1414⟩,⟨(R u107 Z2237 107),Z6078,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3055 60),(R (R Z6818 u68 68) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4527,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u29 Z1565 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),Z6274,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7673 u88 88),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z4802,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5620,Z1858,Z1858⟩,⟨(R u84 Z2664 84),Z6510,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4056 u79 79),(R Z7842 u64 64),(R u40 Z363 40)⟩,⟨Z1330,(R Z4933 u79 79),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5956 u68 68),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u40 Z2856 40),Z6680,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z565,Z4350,Z565,Z565⟩,⟨(R u84 Z1453 84),(R (R Z5214 u79 79) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2273 107),(R Z6122 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3158,(R Z6844 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z921 84),Z4576,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),Z5434,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2494 49),Z6366,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3491,Z7254,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7379,(R u65 Z20 65)⟩,⟨Z979,(R Z4643 u103 103),Z979,Z979⟩,⟨Z1751,Z5476,Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3829,Z7725,(R u14 Z255 14)⟩,⟨Z1187,Z4836,Z1187,Z1187⟩,⟨Z1960,Z5708,Z1960,Z1960⟩,⟨Z2757,Z6556,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z4982,Z1368,Z1368⟩,⟨Z2170,(R Z6004 u68 68),Z2170,Z2170⟩,⟨Z2942,(R Z6745 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z595,Z4414,Z595,Z595⟩,⟨(R u93 Z1495 93),(R Z5243 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6194,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3305,(R Z6878 u68 68),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7556 u64 64),(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4715,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1791 u43 43),Z5537,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2556 113),(R Z6446 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3879,Z7761,(R Z298 u78 78)⟩,⟨Z1217,(R Z4860 u103 103),Z1217,Z1217⟩,⟨Z1996,Z5736,Z1996,Z1996⟩,⟨Z2784,Z6592,Z2784,Z2784⟩⟩,⟨⟨Z495,(R Z4215 u79 79),Z495,Z495⟩,⟨Z1394,Z5008,Z1394,Z1394⟩,⟨(R u107 Z2218 107),Z6046,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R Z2994 u124 124),(R Z6772 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4476,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u93 Z1527 93),(R Z5266 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6238,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3333,Z7029,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7641 u88 88),(R u1 Z89 1)⟩,⟨Z1114,(R Z4772 u79 79),Z1114,Z1114⟩,⟨(R u40 Z1830 40),Z5588,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2605 113),(R Z6482 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4004,(R Z7822 u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1304,Z4896,Z1304,Z1304⟩,⟨(R u40 Z2045 40),Z5798,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2836 u103 103),Z6656,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z534 u43 43),Z4314,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u60 Z1423 60),(R Z5034 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2241 107),Z6086,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 Z3062 60),(R (R Z6823 u68 68) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4536,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5293 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6282,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3424,Z7185,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3773,(R Z7679 u88 88),(R Z139 u68 68)⟩,⟨(R Z1147 u88 88),Z4806,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1868 u68 68),Z5643,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2675 u124 124),Z6518,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4074,(R Z7847 u64 64),(R u16 Z367 16)⟩,⟨Z1342,Z4956,Z1342,Z1342⟩,⟨Z2136,(R Z5964 u68 68),Z2136,Z2136⟩,⟨Z2868,Z6690,Z2868,Z2868⟩⟩,⟨⟨Z569,Z4362,Z569,Z569⟩,⟨(R u29 Z1470 29),(R Z5220 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2281,Z6134,Z2281,Z2281⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6849 u68 68),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z925 84),Z4595,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z7272,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z7503 u88 88),(R u65 Z24 65)⟩,⟨(R u84 Z1019 84),Z4656,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1755,(R Z5484 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6422,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3859,Z7734,Z270⟩,⟨Z1194,(R Z4841 u103 103),Z1194,Z1194⟩,⟨Z1970,Z5713,Z1970,Z1970⟩,⟨Z2769,Z6564,Z2769,Z2769⟩⟩,⟨⟨Z455,(R Z4196 u79 79),Z455,Z455⟩,⟨Z1375,Z4989,Z1375,Z1375⟩,⟨Z2177,(R Z6012 u68 68),Z2177,Z2177⟩,⟨(R u60 Z2950 60),(R Z6754 u68 68),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4436,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5249 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6206,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6889 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7576 u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5546,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6454 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,Z3883,Z7776,Z310⟩,⟨(R Z1226 u20 20),(R Z4868 u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2033 40),Z5757,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z2789 63),(R Z6600 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z505,(R (R Z4223 u79 79) u103 103),Z505,Z505⟩,⟨Z1406,Z5014,Z1406,Z1406⟩,⟨(R u107 Z2224 107),(R Z6056 u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2999,(R Z6796 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z785 16),Z4496,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1533 93),(R Z5272 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z6246 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R Z7111 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R Z7648 u88 88),(R u1 Z99 1)⟩,⟨Z1119,(R (R Z4776 u79 79) u103 103),Z1119,Z1119⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,(R Z4020 u103 103),(R Z7832 u64 64),Z354⟩,⟨Z1311,(R Z4924 u79 79),Z1311,Z1311⟩,⟨(R u40 Z2049 40),(R Z5818 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2840,Z6664,Z2840,Z2840⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1440,Z5047,Z1440,Z1440⟩,⟨(R u60 Z2258 60),Z6094,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5305 u79 79),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6292 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3454,(R Z7234 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3795,(R (R Z7684 u64 64) u88 88),(R Z165 u20 20)⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨(R u45 Z1873 45),(R Z5655 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6528,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4087,(R Z7851 u64 64),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1349,Z4961,Z1349,Z1349⟩,⟨Z2150,(R Z5976 u68 68),Z2150,Z2150⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6698 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z573,Z4375,Z573,Z573⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5225 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3197,(R Z6853 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z936,Z4606,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7284,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z7341 u88 88),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z4616,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,(R Z5465 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,Z7695,(R u65 Z221 65)⟩,⟨Z1167,Z4822,Z1167,Z1167⟩,⟨Z1924,Z5668,Z1924,Z1924⟩,⟨Z2748,Z6542,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4096,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1357,(R Z4971 u103 103),Z1357,Z1357⟩,⟨Z2157,(R Z5986 u68 68),Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R Z6710 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R Z4392 u103 103),Z579,Z579⟩,⟨(R u93 Z1488 93),(R Z5233 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z6866 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7532,(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4694,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3868,Z7739,Z286⟩,⟨(R Z1199 u88 88),Z4850,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5721,Z1975,Z1975⟩,⟨Z2776,Z6578,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z472 14),(R Z4206 u79 79),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨Z2183,(R Z6022 u68 68),Z2183,Z2183⟩,⟨Z2965,(R Z6760 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5256 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z6216,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z6977 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7628,(R u65 Z67 65)⟩,⟨Z1096,Z4744,Z1096,Z1096⟩,⟨(R u40 Z1823 40),(R Z5559 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2588 49),(R Z6468 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z322,(R Z3984 u79 79),Z7789,Z322⟩,⟨(R u29 Z1261 29),(R Z4876 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2038 40),Z5770,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2805 63),Z6638,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4234 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,Z5022,Z1411,Z1411⟩,⟨(R u107 Z2234 107),Z6066,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),(R (R Z6805 u64 64) u68 68),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4522 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u29 Z1556 29),(R Z5280 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R Z7667 u88 88),(R u1 Z104 1)⟩,⟨Z1138,Z4799,Z1138,Z1138⟩,⟨Z1846,Z5612,Z1846,Z1846⟩,⟨(R u60 Z2645 60),Z6500,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u40 Z360 40),Z4044,(R Z7839 u64 64),(R u40 Z360 40)⟩,⟨Z1327,(R (R Z4929 u79 79) u103 103),Z1327,Z1327⟩,⟨(R u40 Z2056 40),Z5848,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2850 40),Z6674,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4338 u103 103),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1447 84),(R Z5211 u79 79),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2269 107),Z6114,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6841 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4563,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1645,Z5426,Z1645,Z1645⟩,⟨(R u49 Z2490 49),Z6358,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z7246,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7357,(R u1 Z12 1)⟩,⟨(R u84 Z970 84),(R Z4632 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1737,Z5471,Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R Z6404 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7716,(R u65 Z239 65)⟩,⟨Z1173,(R Z4830 u103 103),Z1173,Z1173⟩,⟨Z1943,Z5688,Z1943,Z1943⟩,⟨Z2754,Z6550,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z4979,Z1362,Z1362⟩,⟨Z2162,(R Z5994 u68 68),Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R (R Z6736 u68 68) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z584 16),Z4404,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1492 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6875 u68 68),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7547,(R u65 Z34 65)⟩,⟨Z1042,Z4703,Z1042,Z1042⟩,⟨(R Z1787 u43 43),Z5528,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3876,Z7751,(R Z295 u78 78)⟩,⟨Z1210,Z4855,Z1210,Z1210⟩,⟨(R u40 Z1984 40),(R Z5728 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2781,Z6586,Z2781,Z2781⟩⟩,⟨⟨Z483,(R Z4212 u79 79),Z483,Z483⟩,⟨Z1389,(R Z5004 u103 103),Z1389,Z1389⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨Z2990,(R Z6768 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R Z750 u13 13),Z4470,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5261 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2335 45),Z6228,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R Z7021 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R Z7638 u88 88),(R u65 Z71 65)⟩,⟨Z1108,(R Z4769 u79 79),Z1108,Z1108⟩,⟨Z1827,Z5577,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z6476 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3993,Z7818,(R Z347 u79 79)⟩,⟨(R u93 Z1287 93),Z4885,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2042 40),Z5784,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2820,(R Z6650 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z524,(R Z4239 u79 79),Z524,Z524⟩,⟨Z1416,(R Z5029 u103 103),Z1416,Z1416⟩,⟨(R u107 Z2238 107),Z6080,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z3056 60),(R (R Z6819 u68 68) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4528,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5287 u79 79) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6276,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7674 u88 88),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z4803,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5627 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2667 84),Z6512,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u16 Z364 16),Z4062,Z7844,(R u16 Z364 16)⟩,⟨Z1332,(R Z4935 u79 79),Z1332,Z1332⟩,⟨(R u109 Z2116 109),(R Z5958 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2859 40),Z6682,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u16 Z566 16),Z4352,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1456 84),(R Z5215 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2275 107),Z6126,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6845 u68 68),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4583,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5438,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6368,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R Z7256 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7383,(R u65 Z21 65)⟩,⟨Z980,(R Z4644 u103 103),Z980,Z980⟩,⟨Z1752,Z5477,Z1752,Z1752⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3830,Z7728,(R u14 Z261 14)⟩,⟨Z1191,Z4838,Z1191,Z1191⟩,⟨Z1967,(R Z5709 u103 103),Z1967,Z1967⟩,⟨Z2763,Z6558,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z4983 u103 103),Z1369,Z1369⟩,⟨Z2171,(R Z6006 u68 68),Z2171,Z2171⟩,⟨Z2946,(R (R Z6747 u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z601,Z4422,Z601,Z601⟩,⟨(R u93 Z1496 93),(R Z5245 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6196,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3306,(R Z6879 u68 68),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z7559,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),Z4716,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u107 Z1799 107),Z5538,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2557 113),(R Z6448 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z7762 u64 64),(R Z299 u78 78)⟩,⟨(R Z1222 u20 20),Z4863,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2003,Z5743,Z2003,Z2003⟩,⟨Z2785,Z6594,Z2785,Z2785⟩⟩,⟨⟨Z499,(R Z4216 u79 79),Z499,Z499⟩,⟨Z1395,Z5010,Z1395,Z1395⟩,⟨(R u107 Z2219 107),Z6048,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z2995 u124 124),(R Z6773 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4486,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u93 Z1528 93),(R Z5268 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6240,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3335,(R Z7030 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,(R Z7643 u88 88),(R u1 Z90 1)⟩,⟨Z1116,(R Z4773 u79 79),Z1116,Z1116⟩,⟨(R u40 Z1831 40),Z5593,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2612 113),(R Z6484 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4006,Z7825,(R (R Z351 u79 79) u103 103)⟩,⟨Z1307,Z4899,Z1307,Z1307⟩,⟨(R u40 Z2046 40),Z5807,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6658,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z535 u43 43),Z4316,(R Z535 u43 43),(R Z535 u43 43)⟩,⟨(R u60 Z1426 60),Z5037,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R (R Z6825 u68 68) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5294 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2467,Z6284,Z2467,Z2467⟩,⟨Z3427,Z7208,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3774,(R Z7680 u88 88),(R Z162 u20 20)⟩,⟨Z1148,Z4808,Z1148,Z1148⟩,⟨(R (R Z1869 u68 68) u104 104),Z5645,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2682 49),Z6520,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4078,(R Z7848 u64 64),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1343,Z4957,Z1343,Z1343⟩,⟨Z2140,(R Z5966 u68 68),Z2140,Z2140⟩,⟨Z2871,Z6692,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z570 16),Z4364,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),(R Z5222 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,Z6142,Z2283,Z2283⟩,⟨(R Z3183 u61 61),(R Z6850 u68 68),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z926,Z4596,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7277 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7505 u88 88),(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4659,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6424,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3860,Z7735,Z276⟩,⟨(R Z1195 u88 88),Z4844,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),Z5715,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,(R Z6566 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z459,(R Z4198 u79 79),Z459,Z459⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨Z2178,(R Z6014 u68 68),Z2178,Z2178⟩,⟨(R u60 Z2958 60),(R Z6755 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4438 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,(R (R Z5250 u79 79) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6208,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6950,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7588,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4739,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1819 40),Z5547,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2577 49),(R Z6456 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z314,Z3884,Z7777,Z314⟩,⟨(R Z1227 u20 20),Z4869,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2034 40),(R Z5763 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2792 63),Z6630,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4224 u79 79) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,Z5016,Z1407,Z1407⟩,⟨(R u107 Z2225 107),Z6058,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6797 u68 68),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z786 16),Z4498,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1535 93),(R Z5273 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z6248 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,(R Z7115 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z7651 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1120,(R Z4777 u79 79),Z1120,Z1120⟩,⟨(R u40 Z1835 40),Z5603,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2616 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4024,Z7833,Z356⟩,⟨Z1315,(R Z4925 u79 79),Z1315,Z1315⟩,⟨(R u40 Z2050 40),(R Z5828 u103 103),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2843 40),Z6666,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u107 Z542 107),Z4328,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1441 84),Z5049,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2259 60),Z6096,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6829 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R Z2484 u80 80),Z6350,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3455,(R Z7236 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3799,(R Z7685 u88 88),(R Z166 u20 20)⟩,⟨Z1158,Z4816,Z1158,Z1158⟩,⟨(R u45 Z1879 45),Z5658,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),(R Z6530 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4090 u103 103),(R Z7852 u64 64),(R u40 Z372 40)⟩,⟨Z1353,Z4962,Z1353,Z1353⟩,⟨Z2151,(R Z5978 u68 68),Z2151,Z2151⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6700 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z574,Z4376,Z574,Z574⟩,⟨(R u93 Z1484 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3198,(R Z6854 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z953,Z4607,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6388,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z7285,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,Z7343,(R u1 Z8 1)⟩,⟨(R u84 Z967 84),(R Z4623 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,Z7712,(R u65 Z226 65)⟩,⟨Z1170,Z4827,Z1170,Z1170⟩,⟨(R u40 Z1936 40),Z5675,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2749,Z6544,Z2749,Z2749⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4101,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1358,Z4974,Z1358,Z1358⟩,⟨Z2158,(R Z5988 u68 68),Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R Z6712 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z580,Z4394,Z580,Z580⟩,⟨(R u93 Z1489 93),(R Z5235 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6867 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7533,(R u65 Z30 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4695,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3873,(R Z7740 u64 64),Z289⟩,⟨Z1203,(R Z4851 u103 103),Z1203,Z1203⟩,⟨(R Z1976 u104 104),Z5723,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨Z475,(R Z4207 u79 79),Z475,Z475⟩,⟨Z1384,Z4998,Z1384,Z1384⟩,⟨Z2184,(R Z6024 u68 68),Z2184,Z2184⟩,⟨Z2978,(R Z6761 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4452,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1505 29),(R Z5258 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R (R Z6981 u64 64) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7630,(R u65 Z68 65)⟩,⟨Z1098,Z4746,Z1098,Z1098⟩,⟨(R u40 Z1824 40),(R Z5561 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2589 49),(R Z6470 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z323,Z3990,(R Z7790 u64 64),Z323⟩,⟨(R u29 Z1267 29),(R Z4879 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2039 40),Z5772,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z2807 63),Z6640,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4235 u79 79),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,Z5024,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6068,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6808 u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4523 u103 103),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5281 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6270,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3373,Z7152,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z7668 u88 88),(R u65 Z125 65)⟩,⟨Z1140,Z4800,Z1140,Z1140⟩,⟨Z1847,Z5613,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6506,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4054 u79 79),Z7840,(R u16 Z361 16)⟩,⟨Z1328,(R Z4930 u79 79),Z1328,Z1328⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u40 Z2852 40),Z6676,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4340 u103 103),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1450 84),(R Z5212 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2270 107),Z6116,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6842 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4572,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5427,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6362,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7359,(R u1 Z18 1)⟩,⟨(R u84 Z971 84),(R Z4636 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1749,(R Z5473 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2521 113),Z6406,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3825,Z7720,Z244⟩,⟨Z1174,Z4831,Z1174,Z1174⟩,⟨Z1949,Z5698,Z1949,Z1949⟩,⟨Z2755,Z6552,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z4106,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1363,Z4980,Z1363,Z1363⟩,⟨Z2164,(R Z5996 u68 68),Z2164,Z2164⟩,⟨(R u113 Z2934 113),(R Z6741 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z585,Z4406,Z585,Z585⟩,⟨(R u93 Z1493 93),(R Z5240 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6186 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6876 u68 68),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7550,Z35⟩,⟨(R u29 Z1044 29),Z4704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z5533,Z1788,Z1788⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3877,Z7754,Z296⟩,⟨Z1211,Z4857,Z1211,Z1211⟩,⟨(R u40 Z1985 40),(R Z5730 u103 103),(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨Z2782,Z6588,Z2782,Z2782⟩⟩,⟨⟨Z488,(R Z4213 u79 79),Z488,Z488⟩,⟨Z1391,Z5005,Z1391,Z1391⟩,⟨Z2188,Z6034,Z2188,Z2188⟩,⟨Z2991,(R Z6769 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4474,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1509 29),(R Z5263 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6230 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3327,Z7022,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3689,(R Z7639 u88 88),(R Z87 u68 68)⟩,⟨Z1109,(R Z4770 u79 79),Z1109,Z1109⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z6478 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3994,Z7820,(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),Z4887,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2043 40),(R Z5792 u103 103),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6652 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z529,(R Z4246 u79 79),Z529,Z529⟩,⟨(R u60 Z1417 60),(R Z5031 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2239 107),Z6082,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z3060 60),(R (R Z6820 u68 68) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5288 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6278,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R (R Z7677 u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z4804,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5633,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u84 Z2670 84),Z6514,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z365,Z4066,(R Z7845 u64 64),Z365⟩,⟨Z1333,Z4954,Z1333,Z1333⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z5960 u68 68),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2862 u64 64),Z6684,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z567,Z4354,Z567,Z567⟩,⟨(R Z1462 u124 124),(R Z5217 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2277 107),Z6128,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6846 u68 68),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4591 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5439,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6374,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3496,Z7259,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7385,(R u65 Z22 65)⟩,⟨Z988,Z4654,Z988,Z988⟩,⟨Z1753,Z5479,Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3854,(R Z7729 u64 64),(R u14 Z264 14)⟩,⟨Z1192,Z4839,Z1192,Z1192⟩,⟨Z1968,Z5710,Z1968,Z1968⟩,⟨Z2764,Z6560,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z4986,Z1370,Z1370⟩,⟨Z2175,(R Z6008 u68 68),Z2175,Z2175⟩,⟨(R u60 Z2947 60),(R Z6748 u68 68),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z607,Z4426,Z607,Z607⟩,⟨(R u93 Z1497 93),(R Z5247 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6198,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R (R Z6880 u64 64) u68 68),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7565 u64 64),(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),(R Z4734 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u107 Z1800 107),Z5542,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2558 113),(R Z6450 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7765 u64 64),Z300⟩,⟨(R Z1224 u20 20),Z4864,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2031 40),Z5745,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2786,Z6596,Z2786,Z2786⟩⟩,⟨⟨Z500,(R Z4218 u79 79),Z500,Z500⟩,⟨Z1396,Z5012,Z1396,Z1396⟩,⟨(R u107 Z2220 107),Z6050,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z2996 u124 124),(R Z6774 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4494,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6242,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7645 u88 88),(R u1 Z91 1)⟩,⟨Z1117,(R Z4774 u79 79),Z1117,Z1117⟩,⟨Z1832,Z5594,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R Z6486 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4013,Z7830,(R (R Z352 u79 79) u103 103)⟩,⟨Z1309,(R Z4922 u79 79),Z1309,Z1309⟩,⟨(R u40 Z2047 40),Z5809,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6660,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z536 u43 43),Z4318,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u60 Z1429 60),Z5038,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2254 60),Z6090,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),(R (R Z6826 u68 68) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5296 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,Z6286,Z2473,Z2473⟩,⟨Z3451,Z7212,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R Z7682 u88 88),Z163⟩,⟨Z1149,Z4809,Z1149,Z1149⟩,⟨(R (R Z1870 u68 68) u104 104),Z5648,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2705 u61 61),Z6522,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u40 Z369 40),Z4080,Z7849,(R u40 Z369 40)⟩,⟨Z1347,(R Z4958 u103 103),Z1347,Z1347⟩,⟨Z2145,(R Z5968 u68 68),Z2145,Z2145⟩,⟨Z2877,Z6694,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z571 16),Z4370,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),(R Z5223 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,Z6146,Z2286,Z2286⟩,⟨Z3195,(R Z6851 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z928,Z4603,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5449,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7508 u88 88),(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),Z4666,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1757,Z5499,Z1757,Z1757⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3861,Z7736,Z277⟩,⟨(R Z1196 u88 88),Z4845,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5717 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,(R Z6568 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z465 14),(R Z4199 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1380,Z4992,Z1380,Z1380⟩,⟨Z2179,(R Z6016 u68 68),Z2179,Z2179⟩,⟨(R u60 Z2959 60),(R Z6757 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4442,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),(R Z5251 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6210,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3314 u127 127),Z6952,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7592,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4740,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z5549,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6458 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z316,Z3885,Z7779,Z316⟩,⟨Z1254,Z4871,Z1254,Z1254⟩,⟨(R u40 Z2035 40),(R Z5764 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u63 Z2795 63),Z6632,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4226 u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,Z5017,Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z6060,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6799 u68 68),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u16 Z787 16),Z4506,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1553,(R Z5275 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z6254,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,(R Z7116 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z7653 u88 88),(R u1 Z101 1)⟩,⟨Z1121,(R Z4779 u79 79),Z1121,Z1121⟩,⟨(R u40 Z1836 40),Z5604,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2617 113),Z6494,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4030,Z7835,(R u40 Z357 40)⟩,⟨Z1316,(R Z4926 u79 79),Z1316,Z1316⟩,⟨(R u40 Z2052 40),(R Z5830 u103 103),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2844,Z6668,Z2844,Z2844⟩⟩,⟨⟨Z546,Z4330,Z546,Z546⟩,⟨Z1442,Z5052,Z1442,Z1442⟩,⟨(R u60 Z2261 60),(R Z6098 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6830 u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z900,Z4556,Z900,Z900⟩,⟨(R u16 Z1623 16),Z5419,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6352,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3456,(R (R Z7237 u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3800,(R (R Z7686 u64 64) u88 88),(R Z167 u20 20)⟩,⟨Z1160,Z4817,Z1160,Z1160⟩,⟨(R u109 Z1905 109),Z5661,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6532 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4091 u103 103),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1354,Z4964,Z1354,Z1354⟩,⟨Z2152,(R Z5980 u68 68),Z2152,Z2152⟩,⟨(R (R Z2891 u88 88) u104 104),Z6704,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z576 16),Z4382,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1485 93),(R Z5228 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6156,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,(R (R Z6855 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨Z954,Z4608,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z7291 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,Z7349,(R u1 Z9 1)⟩,⟨(R u84 Z968 84),(R Z4630 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,Z7714,(R u65 Z227 65)⟩,⟨Z1171,Z4828,Z1171,Z1171⟩,⟨(R u40 Z1937 40),Z5676,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2750,Z6546,Z2750,Z2750⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4102,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1359,Z4975,Z1359,Z1359⟩,⟨Z2160,(R Z5990 u68 68),Z2160,Z2160⟩,⟨(R u113 Z2927 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4402,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1490 93),(R Z5236 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6869 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7534,(R u65 Z31 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4696,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1763,(R Z5524 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3874,Z7748,Z292⟩,⟨Z1204,Z4852,Z1204,Z1204⟩,⟨(R u40 Z1980 40),(R Z5725 u103 103),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2778,Z6582,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z476 14),(R Z4210 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨Z2185,(R (R Z6026 u64 64) u68 68),Z2185,Z2185⟩,⟨Z2979,(R Z6765 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4454,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5259 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6220,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3320,Z7004,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7631 u64 64),(R u65 Z69 65)⟩,⟨Z1099,Z4747,Z1099,Z1099⟩,⟨(R u40 Z1825 40),(R Z5562 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2590 49),(R Z6472 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z3991,(R Z7793 u64 64),Z329⟩,⟨(R u93 Z1281 93),(R Z4881 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2040 40),Z5779,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2810,Z6644,Z2810,Z2810⟩⟩,⟨⟨Z512,(R Z4236 u79 79),Z512,Z512⟩,⟨Z1413,Z5025,Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6074,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3054 60),(R Z6813 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4526,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u29 Z1564 29),(R Z5283 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6272,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3375,Z7156,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7672 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1141,Z4801,Z1141,Z1141⟩,⟨Z1852,Z5618,Z1852,Z1852⟩,⟨(R u84 Z2661 84),Z6508,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R Z4055 u79 79),(R Z7841 u64 64),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1329,(R Z4932 u79 79),Z1329,Z1329⟩,⟨(R Z2107 u43 43),(R Z5954 u68 68),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2853,Z6678,Z2853,Z2853⟩⟩,⟨⟨(R Z559 u79 79),Z4342,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1451,(R Z5213 u79 79),Z1451,Z1451⟩,⟨(R u107 Z2272 107),Z6118,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6843 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4575,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u88 88),Z5433,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2493 49),Z6364,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,Z7252,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7364,(R u65 Z19 65)⟩,⟨(R u84 Z972 84),(R Z4642 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨Z2522,Z6408,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3826,Z7721,Z247⟩,⟨Z1186,Z4833,Z1186,Z1186⟩,⟨Z1957,Z5700,Z1957,Z1957⟩,⟨Z2756,Z6554,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z4107,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z4981,Z1366,Z1366⟩,⟨Z2166,(R Z6002 u68 68),Z2166,Z2166⟩,⟨(R u113 Z2939 113),(R Z6743 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4408,Z594,Z594⟩,⟨(R u93 Z1494 93),(R Z5242 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6190,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3304,(R (R Z6877 u64 64) u68 68),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7552,(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z4714,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1789 u43 43),(R Z5534 u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2555 113),Z6444,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3878,Z7755,(R Z297 u78 78)⟩,⟨Z1216,Z4859,Z1216,Z1216⟩,⟨(R u40 Z1987 40),Z5733,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2783,Z6590,Z2783,Z2783⟩⟩,⟨⟨Z489,(R Z4214 u79 79),Z489,Z489⟩,⟨Z1392,Z5007,Z1392,Z1392⟩,⟨(R u107 Z2217 107),Z6038,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z2993 u124 124),(R Z6770 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4475,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5264 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2337 45),(R Z6232 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3328,Z7028,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7640 u88 88),Z88⟩,⟨Z1111,(R Z4771 u79 79),Z1111,Z1111⟩,⟨(R u40 Z1829 40),Z5587,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2604 113),(R Z6480 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3995,Z7821,(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z4894,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2044 40),Z5797,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2835 u127 127),Z6654,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z533,(R Z4247 u79 79),Z533,Z533⟩,⟨(R u60 Z1420 60),(R Z5032 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2240 107),Z6084,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3061 60),(R (R Z6822 u68 68) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5290 u79 79) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,Z6280,Z2435,Z2435⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7678 u88 88),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z4805 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5634,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u84 Z2673 84),Z6516,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u40 Z366 40),Z4070,Z7846,(R u40 Z366 40)⟩,⟨Z1335,Z4955,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5962 u68 68),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2867,(R Z6688 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z568,Z4356,Z568,Z568⟩,⟨(R u29 Z1469 29),(R Z5218 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2279,Z6130,Z2279,Z2279⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6847 u64 64) u68 68),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4592 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5443,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6376,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7264 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7390,(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),Z4655,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,(R Z5483 u103 103),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3858,Z7730,(R u14 Z267 14)⟩,⟨Z1193,Z4840,Z1193,Z1193⟩,⟨Z1969,Z5712,Z1969,Z1969⟩,⟨Z2768,Z6562,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),(R Z4194 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,Z4987,Z1374,Z1374⟩,⟨Z2176,(R Z6010 u68 68),Z2176,Z2176⟩,⟨(R u60 Z2949 60),(R Z6753 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4434,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1498 93),(R Z5248 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z6882 u64 64) u68 68),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z7567 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4736,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z5543 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z6452 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z308,Z3882,(R Z7767 u64 64),Z308⟩,⟨Z1225,Z4866,Z1225,Z1225⟩,⟨(R u40 Z2032 40),Z5754,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2787,(R Z6598 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z501,(R (R Z4222 u79 79) u103 103),Z501,Z501⟩,⟨Z1400,(R Z5013 u103 103),Z1400,Z1400⟩,⟨(R u107 Z2223 107),(R Z6054 u88 88),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z2998 u124 124),(R Z6776 u68 68),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4495,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R Z5270 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6244,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7107 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R Z7646 u88 88),(R u1 Z92 1)⟩,⟨Z1118,(R Z4775 u79 79),Z1118,Z1118⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z6488 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4016,(R Z7831 u64 64),Z353⟩,⟨Z1310,(R Z4923 u79 79),Z1310,Z1310⟩,⟨(R u40 Z2048 40),Z5812,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6662,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z537 u43 43),Z4319,(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u60 Z1432 60),Z5040,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2256 60),Z6092,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),(R (R Z6827 u68 68) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5303 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R Z6290 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3452,(R Z7214 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z7683 u88 88),(R Z164 u20 20)⟩,⟨Z1154,Z4811,Z1154,Z1154⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6524,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4084,(R Z7850 u64 64),(R u16 Z370 16)⟩,⟨Z1348,Z4959,Z1348,Z1348⟩,⟨Z2146,(R Z5974 u68 68),Z2146,Z2146⟩,⟨(R Z2888 u88 88),Z6696,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z572 16),Z4374,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1477 29),(R Z5224 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2294 u124 124),Z6148,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3196,(R Z6852 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z934,Z4604,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,Z7520,(R u65 Z27 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4667,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1759,Z5501,Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3864,Z7737,Z283⟩,⟨(R Z1197 u88 88),Z4847,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),Z5718,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2774,Z6574,Z2774,Z2774⟩⟩,⟨⟨(R u14 Z466 14),(R Z4202 u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1381,Z4993,Z1381,Z1381⟩,⟨Z2180,(R Z6018 u68 68),Z2180,Z2180⟩,⟨(R u60 Z2961 60),(R Z6758 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4444,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5253 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6212,Z2329,Z2329⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6973 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7618,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4741,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z6460 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3886,Z7782,Z320⟩,⟨(R u29 Z1255 29),Z4872,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2036 40),(R Z5766 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z2796 63),Z6634,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4227 u79 79),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,Z5019,Z1409,Z1409⟩,⟨(R u107 Z2231 107),Z6062,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6801 u68 68),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4515,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z6256,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3355,(R (R Z7117 u64 64) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7654 u88 88),(R u1 Z102 1)⟩,⟨Z1127,(R Z4780 u79 79),Z1127,Z1127⟩,⟨(R u40 Z1837 40),Z5606,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2628,Z6496,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z358 16),Z4032,(R Z7836 u64 64),(R u16 Z358 16)⟩,⟨Z1321,(R Z4927 u79 79),Z1321,Z1321⟩,⟨(R u40 Z2053 40),Z5843,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2846 40),(R Z6670 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u107 Z547 107),Z4334,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u84 Z1444 84),(R Z5209 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2262 60),Z6102,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6832 u68 68),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4558 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1628 u64 64),Z5421,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6354 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3458,Z7241,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3803,(R (R Z7687 u64 64) u88 88),Z194⟩,⟨Z1161,(R Z4818 u103 103),Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R Z5664 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6534,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4094,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1355,Z4968,Z1355,Z1355⟩,⟨Z2154,(R (R Z5982 u68 68) u88 88),Z2154,Z2154⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6706 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z577 16),Z4384,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1486 93),(R Z5230 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6158,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3207,(R Z6863 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R Z957 u20 20),Z4614,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z7320 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37447 ok37447)
