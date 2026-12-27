import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 14295867525) (lf 1130493675953225742) (lf 14295867525) (lf 14295867525)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 10201096216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 95669054717996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197556295) (lf 16846094424) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 101165136543766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854093) (lf 6346391609265000529936) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 7822338320538517733428) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748119) (lf 16846340144) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 16510402630) (lf 2056427) (lf 2056427))) (node (node (lf 963857191877664914) (lf 756688305114120216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115288703129) (lf 698136016694919176) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 8559919828922833928200) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 1044943972181000240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 9298167906335885885470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 1098963530759962638) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241445) (lf 8707754992490189996044) (lf 15638241445) (lf 15638241445))) (node (node (lf 9814001136676590682123) (lf 954857684640227372) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 59926403964965) (lf 94563235069996) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 828752501791981604) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040935654) (lf 8560117995003019984918) (lf 16040935654) (lf 16040935654))) (node (node (lf 114358941237388) (lf 7084324422609508073488) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987412517) (lf 7896125303430559924288) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 972886381565771846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3129438) (lf 16510681192) (lf 3129438) (lf 3129438))) (node (node (lf 10330573011789929414664) (lf 95667712540696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056381) (lf 1130517864806744072) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 1108004267937693752) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 95668786282536) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214667) (lf 1130534358286712852) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 116553870278723) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 891803996086911014) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 17181212708) (lf 7852679221) (lf 7852679221))) (node (node (lf 5704687637) (lf 810727102596153360) (lf 5704687637) (lf 5704687637)) (node (lf 6936804533563976614036) (lf 116553870327880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 1130534362313244752) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667668) (lf 112160387203096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 698140415009931276) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 6789149491433807593480) (lf 778271) (lf 778271)) (node (lf 3506487) (lf 1153049061244076102) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 8265060171711282511912) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 1130534358420930582) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638233256) (lf 8559964871516177481748) (lf 15638233256) (lf 15638233256))) (node (node (lf 81605370723237347941498886) (lf 15033172003) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 7896161322331974303790) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449557) (lf 101165472088112) (lf 16443449557) (lf 16443449557)) (node (lf 1103514964915290292) (lf 16375513136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080579607) (lf 9664315408) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 138552156323916) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1099005862830047336) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 7969822193439333613606) (lf 3211535) (lf 3211535))) (node (node (lf 157236471259150) (lf 7084306415907579953182) (lf 157236471259150) (lf 157236471259150)) (node (lf 1441187618913452080) (lf 1130531059214909452) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474257) (lf 7969885227341442498568) (lf 141302345474257) (lf 141302345474257)) (node (lf 3342663) (lf 1108019663248195672) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 86866653675550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302557828) (lf 137998239137806) (lf 15302557828) (lf 15302557828)) (node (lf 1925283) (lf 9395634188) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 10603487262) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181017131) (lf 7822230229749414133804) (lf 7181017131) (lf 7181017131)) (node (lf 100948774286038799349235726) (lf 16846258284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598572) (lf 17181098006) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398543) (lf 86871082516496) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 963869282075787316) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311441649815) (lf 936849887965347896) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585126035516) (lf 129756331606096) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1253401) (lf 9297915701458217795608) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 16845438984) (lf 105565532881048) (lf 105565532881048)) (node (lf 9224371956932425629850) (lf 639585917098639368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 140751447654448) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7084324435803647606824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 10403086356) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 90169483231246) (lf 2007269) (lf 2007269))) (node (node (lf 11476787339) (lf 918829986595848227) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 112161729380396) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556881) (lf 1044925283906158628) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040902830) (lf 8707908120375079010326) (lf 16040902830) (lf 16040902830))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 963875879145553984) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603593) (lf 1130533262130511942) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249042656) (lf 17181802604) (lf 17249042656) (lf 17249042656))) (node (node (lf 10330573028832560971784) (lf 98966247473176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056383) (lf 1130531058946473992) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 134149546344456) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 7969930297422576746566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 57727649128487) (lf 8264952085320225423400) (lf 57727649128487) (lf 57727649128487)) (node (lf 128656552321162) (lf 1130493676490096662) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040911015) (lf 7969741115451901263886) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 138546787188803) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 98967723868206) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158293) (lf 972868789379727398) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852564533) (lf 127554489745446) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 9297969740255699828752) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1008922871206674504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 140754334384208) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 7305739405685070168100) (lf 3383707) (lf 3383707))) (node (node (lf 1302683) (lf 1008889885857792024) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 1130493675819008012) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 8707836094666878156880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 8265096200508301541416) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832771277) (lf 11007123492) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 114359142055956) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 5829855753602429288464) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 117659421818926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 114359611818032) (lf 16443416725) (lf 16443416725)) (node (lf 16577872086) (lf 114361557975096) (lf 16577872086) (lf 16577872086))) (node (node (lf 47830836371475) (lf 117657408552976) (lf 47830836371475) (lf 47830836371475)) (node (lf 532537) (lf 14362001486) (lf 532537) (lf 532537)) (node (lf 680011) (lf 1130534364192292972) (lf 680011) (lf 680011)) (node (lf 3277077) (lf 7969930279830390702118) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 92369580261406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926222979120) (lf 1130534357749841932) (lf 175926222979120) (lf 175926222979120)) (node (lf 1153045214564942040) (lf 1153030365385375752) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391821) (lf 140753999036520) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 954849988058923038) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1130517865209397262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 783720896249823267) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 7527136367765052981292) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 2015387) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 7305649325995941199894) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 44533509398537) (lf 7084306408210998558736) (lf 44533509398537) (lf 44533509398537)) (node (lf 942131) (lf 116560312827956) (lf 942131) (lf 942131)) (node (lf 135804116164759) (lf 1130531062167699512) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 127557845188696) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759301641) (lf 7822194189957278826520) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 1130494775062216712) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 6124994647185017716744) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 140753058463792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 7895981175048344272936) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57730333810761) (lf 747682760227078164) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 114358739402766) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167489035) (lf 11677491246) (lf 5167489035) (lf 5167489035)) (node (lf 90673421238059478307651596) (lf 1135001672419491884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15034097808) (lf 1071946881670430756) (lf 15034097808) (lf 15034097808)) (node (lf 16443662547) (lf 101166076067876) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 783705504831881232) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8265096213702441074752) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 135253219041350) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 17181868148) (lf 17248813248) (lf 17248813248))) (node (node (lf 119307280507017) (lf 8265006119719660945432) (lf 119307280507017) (lf 119307280507017)) (node (lf 1400987) (lf 1098963530357309448) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 738665108900970504) (lf 6510338127) (lf 6510338127)) (node (lf 3309873) (lf 1153035867104346182) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061861) (lf 105564391079976) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124504285802504266) (lf 137998776008726) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9076870068535266164902) (lf 7969930266636251168782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 1135019264605519939) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810447) (lf 8265006131814288850990) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632852) (lf 1130533259983028262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 17181229094) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283269) (lf 105562780467216) (lf 117110136283269) (lf 117110136283269)) (node (lf 3422871575) (lf 15033172040) (lf 3422871575) (lf 3422871575)) (node (lf 119311441764505) (lf 1071975468972752984) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 8707755005684329529380) (lf 3293449) (lf 3293449))) (node (node (lf 156136825323532) (lf 8265096191712208519192) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980123837) (lf 137998104920076) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 972852292208689160) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408193) (lf 1108013065641459792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 918813493921603600) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 1269808) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478765) (lf 16509992980) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 6420178585566483398790) (lf 7084234350616960499728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 864790089736650804) (lf 35737416622125) (lf 35737416622125)) (node (lf 12617996333166656897094) (lf 127553751547952) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 7852597337) (lf 134152767569976) (lf 7852597337) (lf 7852597337))) (node (node (lf 118207768879251) (lf 6420178589958019465240) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 117661971955796) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 135255903395950) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 8781623047872106397734) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 138005219213324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1134993975838097438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 1130531059349127182) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 7305649320498383061004) (lf 7852564517) (lf 7852564517))) (node (node (lf 756688309946753158) (lf 810742495423397932) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 747687708499165220) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449927759) (lf 7305658333195195957270) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697059465) (lf 92368640737296) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089970077883973778) (lf 138550545711156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798002144061571270) (lf 135252279517240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 16510550104) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48929945329673) (lf 9297933715856727310360) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 1130504670667014152) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 7969930289725995352120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 783718698971414568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039095304) (lf 1130512368053829652) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449927719) (lf 16509943822) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 1008911876090257472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 8265105209906579554348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718215763) (lf 140748495478820) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 127554355527716) (lf 16309182643) (lf 16309182643))) (node (node (lf 3556941843) (lf 7895990169053459496976) (lf 3556941843) (lf 3556941843)) (node (lf 103916265447573) (lf 123158187999296) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 1044949473161969744) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 1008889885857742872) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 140747891343368) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 8560027915313891016712) (lf 778327) (lf 778327)) (node (lf 3506485) (lf 9002983994349209714758) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 963862685005971496) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153036) (lf 1130517865746268182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638249700) (lf 1153040261392826382) (lf 15638249700) (lf 15638249700))) (node (node (lf 43432789811215) (lf 138546787237955) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328842871013457934) (lf 112161863598126) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443416787) (lf 1130537658029604902) (lf 16443416787) (lf 16443416787)) (node (lf 134705544077493) (lf 14496235568) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087049461892) (lf 9664266256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 170427658059798) (lf 8265096220299510841420) (lf 170427658059798) (lf 170427658059798)) (node (lf 119311374647448) (lf 140751985139800) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195149) (lf 1153049058962374692) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 9298167903037351002136) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 936833944040112140) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 7674674271766769500168) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 8781695132953935151192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 83567716098072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 7084333445201925619756) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523139655) (lf 16845946950) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429720636300764741676) (lf 9003056024455457079316) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206245908614) (lf 7822104113566684741648) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622097) (lf 98961281581108) (lf 35737416622097) (lf 35737416622097)) (node (lf 12617996333166656798742) (lf 130852286480432) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 206715971371064) (lf 118760544075846) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 118208171532435) (lf 8264852997332330070040) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 138552827412566) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 138005220065396) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 1071957873766367280) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 8264925058224903012382) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1130485979371716622) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 8781623031379431981064) (lf 1892581) (lf 1892581)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 864777995108745246) (lf 29140078370853) (lf 29140078370853)) (node (lf 15302557900) (lf 747682759824424974) (lf 15302557900) (lf 15302557900)) (node (lf 1990887) (lf 140753998249992) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 1134990677303123992) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 9297942734051098345516) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 15570526312) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307497500845) (lf 114359276273686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 6420178585559972954128) (lf 44531361898509) (lf 44531361898509)) (node (lf 11215908654132681343016) (lf 7896125296833490157620) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610110881991) (lf 17181925424) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 17181491270) (lf 2072701) (lf 2072701))) (node (node (lf 963853893275631750) (lf 7822176175558769311768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973658265) (lf 1130481580922486792) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 78074452492296) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 1062958370958917680) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 135250333253646) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443613413) (lf 1107994369380106252) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 11543085091) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 954857684640268332) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 891802896575283236) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877742) (lf 7969885235038023893014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358941237384) (lf 774698305577123856) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 8265060184905422045248) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1130522267014070342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636487262) (lf 17181769832) (lf 25636487262) (lf 25636487262))) (node (node (lf 10330573028832560988180) (lf 9297942723055982067736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564851) (lf 972862740790706184) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 114358336749576) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 1108013064030847032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 7084360464600666636328) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 10403102742) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 7305649321597894688782) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 117653516124227) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 7527082325669036064814) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1130512369261789222) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 11140464678) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 810727102998806544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 117653516173384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 1130537660848177232) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 972867685371478052) (lf 3482023) (lf 3482023))) (node (node (lf 7969822186296669536392) (lf 9298077831044803428376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499765) (lf 10403020812) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 7305658325498614562824) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 1108016363505303622) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 112161460944936) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480331) (lf 1130537656955863062) (lf 15906480331) (lf 15906480331)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 15033720928) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 8265096203806836424750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564368533) (lf 138001057775664) (lf 14564368533) (lf 14564368533)) (node (lf 1135041811574325428) (lf 2015280) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836387863) (lf 1134986279256702992) (lf 47830836387863) (lf 47830836387863)) (node (lf 466997) (lf 963886874261880910) (lf 466997) (lf 466997)) (node (lf 761931) (lf 135255500742760) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 8560118003799113007142) (lf 3244303) (lf 3244303))) (node (node (lf 1288081172555022350) (lf 756691603649003550) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187618913452080) (lf 1062934733606715404) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345441489) (lf 8560181037701221892104) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408201) (lf 140753998905432) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 10603790366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358554316932) (lf 891797947900542990) (lf 125358554316932) (lf 125358554316932)) (node (lf 1990819) (lf 101164465455116) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 10603749406) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 7896017206044386557996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 15973179502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 6125057705276382412822) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175837705) (lf 6346436645261274316816) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1008905279020580916) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1130517868027969592) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088509751603462204) (lf 130855843250256) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 13745439023113) (lf 6420241640352802766872) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716906541208) (lf 738675560167014408) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810525) (lf 8559928836122088685576) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 1044953867785797680) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 774711499716657192) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 16845537300) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 918829986596020270) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 954857684640317484) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034097868) (lf 1130531060825522212) (lf 15034097868) (lf 15034097868)) (node (lf 131407344877742) (lf 1108016360284078102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 9297933711458680799248) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 1008911876090347584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 1071965573368102982) (lf 5973401685) (lf 5973401685)) (node (lf 17249042624) (lf 16510730350) (lf 17249042624) (lf 17249042624))) (node (node (lf 84122774184073) (lf 864774696171208728) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 1130533257969762312) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 16509894664) (lf 16980353229) (lf 16980353229)) (node (lf 3178801) (lf 8560226107782356140102) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 98967321215016) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 747682760361295894) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 8560036925811680657422) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 112155421147203) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060967) (lf 7527136368864564609070) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 1130522264866586662) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 130853024677926) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 864770298124697616) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 14227767368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288921) (lf 1044953871208480856) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 10201186328) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 747682759690207244) (lf 1024061) (lf 1024061)) (node (lf 12986944728738600517712) (lf 9002758780282980319240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 8781623070961850581072) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 684626312694005776) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906513101) (lf 16845668388) (lf 15906513101) (lf 15906513101)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 6346364587667236257808) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406036) (lf 138002668585008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259798) (lf 118759604551736) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5838659603) (lf 123154966773776) (lf 5838659603) (lf 5838659603)) (node (lf 3825541145) (lf 15033172046) (lf 3825541145) (lf 3825541145)) (node (lf 1558297154291384394) (lf 1130537662727225452) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153))) (node (node (lf 999903581552459926) (lf 6420241643651337650206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 1098963530625744908) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 7969930263337716285448) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440973) (lf 1153052362329145452) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 963857187447881758) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 972862741193359374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 16509927436) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 783720904101576748) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 864785691690139692) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412365) (lf 2056438) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 7969732112650693017622) (lf 1957999) (lf 1957999))) (node (node (lf 10035244958226898321416) (lf 756683907067609104) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1130533261190987832) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 129756868477016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 85221278351368) (lf 499755) (lf 499755)) (node (lf 794717) (lf 7305586267904576503816) (lf 794717) (lf 794717)) (node (lf 3211559) (lf 140753461166128) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583082487970) (lf 8264916056523206393896) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933703852041) (lf 85222083657748) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 118756785979406) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 12080021539) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 7896161321232462676012) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329734800) (lf 1130534359360454692) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662515) (lf 108862657576996) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 7527055287578597376016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 116561118134336) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 138005219688518) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 2097398) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 8560262136579375169606) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 918826688061177896) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249052440094493458444) (lf 891797948437413910) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 117653516173379) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262711230484) (lf 1071947981182058534) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664461525) (lf 12348489776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810731505810817156) (lf 79170072281104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 170428060811302) (lf 16912449608) (lf 170428060811302) (lf 170428060811302)) (node (lf 123709622509721) (lf 1130534362850115672) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217))) (node (node (lf 156136825651220) (lf 116558433779736) (lf 156136825651220) (lf 156136825651220)) (node (lf 12685058221) (lf 828747552983023628) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1044909887320358920) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440961) (lf 1153049061915164752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 954842291477438480) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 9298167911833444024360) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 2056240) (lf 14832738445) (lf 14832738445)) (node (lf 68726792429645) (lf 17181081620) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 711647915559436422) (lf 684626313029550096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 7896071253637961613364) (lf 26941189365777) (lf 26941189365777)) (node (lf 103366625961301253300994070) (lf 138004279394352) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597305) (lf 16510287928) (lf 7852597305) (lf 7852597305))) (node (node (lf 87421443301511) (lf 711652308840333336) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 123159530176596) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 138005220016238) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 9003056034351061729318) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 7084333437505344225310) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 140747891376140) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 1153035862943596552) (lf 876647) (lf 876647)) (lf 3457359)))) (node (node (node (node (lf 729663413244969092) (lf 3490145) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412526040113757855906) (lf 116558836432926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15436792007) (lf 1130533258372415502) (lf 15436792007) (lf 15436792007)) (node (lf 15906709733) (lf 7674584201973245181964) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309946753156) (lf 94568939323436) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 1130494776941264932) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 1044917583901753366) (lf 7449927727) (lf 7449927727))) (node (node (lf 114908697043081) (lf 9297915697060171284496) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 963875879145504832) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 138005219573816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 17181638744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846101) (lf 783709902878392344) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 891797947497889800) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 1107999869891117112) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 783718699374067752) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593320968) (lf 936833944576983060) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 6912794663) (lf 17181032462) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 12885450816) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 91269867372582) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 129753378816036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556974613) (lf 95667175669776) (lf 3556974613) (lf 3556974613)) (node (lf 101716973625493) (lf 9298167925027583557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 1130531063778312272) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 10201137176) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 140754333794312) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 9002749773083725561864) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 1108004268877217862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 1008898681950765096) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504204) (lf 972862741730230294) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108541542568) (lf 1108016359747207182) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863553039) (lf 14227767363) (lf 43433863553039) (lf 43433863553039)) (node (lf 11142328842871013425166) (lf 963865983540903982) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14295916693) (lf 135251071557670) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980628) (lf 15570108464) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087250813060) (lf 1134986279256653840) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515577) (lf 116561923440716) (lf 1515577) (lf 1515577)) (node (lf 123159866687640) (lf 1130533264412213352) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 972868784883105830) (lf 3244301) (lf 3244301))) (node (node (lf 157232243326990) (lf 138548666662936) (lf 157232243326990) (lf 157232243326990)) (node (lf 12953575583) (lf 1130517865075179532) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 7969822176946659196936) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 1108013066178330712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 918817891968114712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 783720897994670124) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806791) (lf 13959913552) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 1153055654958497812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 83572547584016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 954862082686779444) (lf 35737416605737) (lf 35737416605737)) (node (lf 12617996332616565440534) (lf 138004682096688) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206715166064696) (lf 127556637229126) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543129) (lf 138553498501216) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 17181925622) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 135252278706224) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 95668115193886) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 10403037198) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1153040260990173192) (lf 1925349) (lf 1925349)) (lf 3391829))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 8265006123018195828766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14228750468) (lf 1130494775464869902) (lf 14228750468) (lf 14228750468)) (node (lf 1892515) (lf 78074720927756) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454791) (lf 86866250981406) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 7084360466799689891884) (lf 3154485291) (lf 3154485291)) (node (lf 61028197523471) (lf 16846225512) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 118757322850326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 711647910793822224) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 891813891691561016) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037500) (lf 118761215164496) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 963857191877664902) (lf 8264898033328603856920) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106115288604825) (lf 698139315229851656) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 6051171642093026263048) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 972891874627551280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 6420241649148895789096) (lf 3154452519) (lf 3154452519)) (node (lf 48933703852103) (lf 138005219229710) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 1153035863212032012) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1008900880974020652) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 1130512369127571492) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 131407344877742) (lf 7969930271034297679894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358941221000) (lf 774698305979777040) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864357) (lf 112163071557696) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1044943975603830854) (lf 1777753) (lf 1777753)) (node (lf 25636487262) (lf 130857722298476) (lf 25636487262) (lf 25636487262))) (node (node (lf 84628054252196339615170568) (lf 7084360455804573614104) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564843) (lf 1130522262853320712) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 118756383326216) (lf 16980386013) (lf 16980386013)) (node (lf 3359023) (lf 1108016362565779512) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061863) (lf 810740296735686696) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980235) (lf 16845553686) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8781388847497343172622) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 1335368) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 810743595673223214) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 936839992360697894) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8389566549) (lf 101166210285606) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 7822230214356251344912) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 639048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385241) (lf 135253890130000) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 1044925280483147812) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667656) (lf 954846689524039704) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107765) (lf 16845471756) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 7674593206973476683784) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 140753998757958) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 1008898681950814248) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 135250333319190) (lf 13758980237) (lf 13758980237)) (node (lf 16040960235) (lf 9932505108) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 15033172035) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 108862053597232) (lf 16443482325) (lf 16443482325)) (node (lf 135805928259798) (lf 2097200) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5838675991) (lf 116557896908816) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 14227767374) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 138005219967080) (lf 778323) (lf 778323)) (node (lf 3457297) (lf 7674737338654227218470) (lf 3457297) (lf 3457297))) (node (node (lf 105014031999119) (lf 7822176178857304195102) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223011896) (lf 1130533258238197772) (lf 175926223011896) (lf 175926223011896)) (node (lf 9445746397716005191888) (lf 8707754990291166740488) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424585) (lf 1153052362060709992) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 8265060166213724373022) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1130512367651176462) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016482) (lf 114358605185036) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 92919001325701) (lf 1134993975838007326) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 8264952087519248678956) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929432590) (lf 16846274670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930401964) (lf 738672805482364950) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361882121) (lf 6420223621556246741008) (lf 44531361882121) (lf 44531361882121)) (node (lf 434227) (lf 12080234548) (lf 434227) (lf 434227)) (node (lf 135804116164807) (lf 1130522266074546232) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 16510484560) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301653) (lf 774702703623634968) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532782744) (lf 1130493675550572552) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510321749) (lf 81372987424776) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 1071975465952673840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 7527046293573482151976) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 738675560972320788) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876133) (lf 9529851918) (lf 1876133) (lf 1876133))) (node (node (lf 7453250302387237781643) (lf 95668451000366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1008900880974069804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027423888) (lf 1062939682415673380) (lf 14027423888) (lf 14027423888)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 6641611572038928285712) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 12885540928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603545) (lf 1130534361642156102) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304157438144) (lf 17181818990) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094462613) (lf 7527136356769936703512) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 1071941932593037320) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 17180983304) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 8707800060372300988486) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999399) (lf 9297969753449839362088) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 1130494776001740822) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 972855590743572494) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 954875276826345539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 864786791201767470) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262711230546) (lf 1044926383417786406) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 134151559610406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 864770298527350800) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623079) (lf 1135023662652096584) (lf 3825623079) (lf 3825623079)) (node (lf 5973286937) (lf 1130531064315183192) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 7969885242734605287460) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 1134990677303214104) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 891787497708060680) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 1108004269548306512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 774708755769425936) (lf 40133852209157) (lf 40133852209157)) (node (lf 128105521160359) (lf 9298113868637915480104) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432077) (lf 11141341222) (lf 14027432077) (lf 14027432077)) (node (lf 9224444023324234301610) (lf 127553281785876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 6420151563962208682000) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 9298167915131978907694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 118757658394672) (lf 1761367) (lf 1761367)) (node (lf 16577773782) (lf 127555697705016) (lf 16577773782) (lf 16577773782))) (node (node (lf 5838725143) (lf 138548129792016) (lf 5838725143) (lf 5838725143)) (node (lf 466985) (lf 1135030259721961550) (lf 466985) (lf 466985)) (node (lf 1827037) (lf 1099009161364930670) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 1153035864956862502) (lf 3424537) (lf 3424537))) (node (node (lf 999903581552459918) (lf 774706002158518302) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728441) (lf 1130537656284774412) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 8560226073697495678984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457357) (lf 140753999085678) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1008893184392675358) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 1130522263255973902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149))) (node (node (lf 756683911430455428) (lf 783720897659125804) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 7822284272944942678060) (lf 15772016811) (lf 15772016811)) (node (lf 44535523155985) (lf 2097307) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 8560027923010472411158) (lf 7449960527) (lf 7449960527))) (node (node (lf 79724190736521) (lf 7527028265980833103888) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 1130534360702631992) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131196) (lf 130856380121176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48932092846103) (lf 8264916047727113371672) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 137997836484616) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 7674521149379438624776) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 17181884464) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 828747553519894548) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 12080144436) (lf 5167521805) (lf 5167521805)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 114360215797796) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 783705505234534416) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 8265105220901695832128) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 972891879123910736) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 747687701318516772) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 83568118792216) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 135250333204488) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 7305649318299359805448) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 8707836089169320017990) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 92364211814440) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124497688531386380) (lf 1130512368188047382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7047028777) (lf 8560262105793049591822) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171471) (lf 1335374) (lf 1171471) (lf 1171471)) (node (lf 11142049619144025096206) (lf 95662746697774) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14564368595) (lf 1130534359494672422) (lf 14564368595) (lf 14564368595)) (node (lf 139104664461493) (lf 13288128560) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954846693886673028) (lf 954842291477479440) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 170428060811286) (lf 1008918473160114252) (lf 170428060811286) (lf 170428060811286)) (node (lf 123709622493337) (lf 135254427000920) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457291) (lf 1108004266595516452) (lf 3457291) (lf 3457291))) (node (node (lf 156136825651212) (lf 117657945423896) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980091061) (lf 891797947766325260) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098192) (lf 140746615554056) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506497) (lf 140753998839888) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 9664225296) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 138549740404776) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 12349300792) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 9002902902068126203924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783705509597364358) (lf 7526956208386795044880) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622121) (lf 8265006135112823734324) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996333166656897046) (lf 129752774836272) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7852466233) (lf 17181376568) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171548823) (lf 7526983234382605828120) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 138552693194836) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 140753461534830) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 1153049059096592422) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 783713201413275678) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 698139315632504846) (lf 140750441922744) (lf 140750441922744)) (node (lf 843843) (lf 8560262102494514708488) (lf 843843) (lf 843843)) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 117658348077086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14362927238) (lf 1071941932995690510) (lf 14362927238) (lf 14362927238)) (node (lf 16443580645) (lf 8560036924712169029644) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 918828892922937388) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 9298023798844391161900) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 90170355744804) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449731119) (lf 7305739397988488773654) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724123619464) (lf 6420241635954756255760) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579237) (lf 12885491776) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 936857584546742342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25636487262) (lf 129757942218856) (lf 25636487262) (lf 25636487262))) (node (node (lf 48932092846089) (lf 783709903281045528) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 1130512367248523272) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 9127198728) (lf 761933) (lf 761933)) (node (lf 3326251) (lf 1153035866164822072) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1351813) (lf 3309935) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 7895990182247599030312) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1044920335634071572) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 112155286896707) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 137999849750566) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 5704458261) (lf 9297942718657935556624) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 1130533262801600592) (lf 6510288981) (lf 6510288981)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 1134990677303164952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532541) (lf 698136016963354636) (lf 532541) (lf 532541)) (node (lf 778319) (lf 1153011673687425032) (lf 778319) (lf 778319)) (node (lf 3408183) (lf 1153040265150922822) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 11274879016) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027432139) (lf 1130522263792844822) (lf 14027432139) (lf 14027432139)) (node (lf 128108541542568) (lf 140753998299150) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863667727) (lf 1135023662652096579) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842320922066958) (lf 1008901980485697582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14832836821) (lf 138005219426342) (lf 14832836821) (lf 14832836821)) (node (lf 1135041812513980596) (lf 15838576688) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 112159850332176) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 117661435084876) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671256) (lf 1071984265065775208) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293453) (lf 1044926379994775590) (lf 3293453) (lf 3293453))) (node (node (lf 1288081172555022350) (lf 6346436652957855711262) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 972862741059141644) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 8560117987306438590472) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227975) (lf 1153049062452035672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869319544422404) (lf 954846689523949592) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 783720898397323308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523106831) (lf 16846028880) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 90170020102166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 9297843639466133225488) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 12080185396) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748167) (lf 138005084799024) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 129755660517446) (lf 2072827) (lf 2072827))) (node (node (lf 711652314142883974) (lf 6641584554839210524696) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825541145) (lf 698134917183275016) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 76974940848136) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 936857579513495600) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 7822230222052832739358) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 16845488142) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 88255274414894044227608610) (lf 105563719991326) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15302492292) (lf 85221681004558) (lf 15302492292) (lf 15302492292)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325703) (lf 954849988058832926) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020251147) (lf 810742496161595436) (lf 3020251147) (lf 3020251147)) (node (lf 100949364644900102929465414) (lf 15838961772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 16510009366) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 7822131135164449013776) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132681310224) (lf 954862082686828596) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804250415303) (lf 1130512370469748792) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585662906428) (lf 127557308317776) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 963857191810515078) (lf 92369177608216) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532881064) (lf 10402988040) (lf 105565532881064) (lf 105565532881064)) (node (lf 1663131) (lf 6124958618387998687240) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 1044949469739221040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 6641602578033813061672) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874311) (lf 698140415546802196) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1153051256375050252) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 95668450951214) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 11543314476) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 972867689868099620) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040935598) (lf 1153035863883120662) (lf 16040935598) (lf 16040935598))) (node (node (lf 1543675923) (lf 7822194185559232315408) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 954868679756595264) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 1130531063107223622) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224555201) (lf 16510713964) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10330573028832560988168) (lf 810731500642664472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564827) (lf 1044920334828765192) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 3408175) (lf 1108019661100711992) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 7822230227550390878248) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246155) (lf 738675561106538518) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 747675606690611214) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 589891) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189349415) (lf 8264952088618760306734) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1130517866820010022) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 114360350015526) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 963886874261880904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 138005219770448) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 140748494602276) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 963853888912998424) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499757) (lf 738675560435449868) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 7969741112153366380552) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 8560262142076933308496) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 11274928168) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 138005219295254) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 101165002326036) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 9298113871936450363438) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832803989) (lf 138001997414448) (lf 14832803989) (lf 14832803989)) (node (lf 16577872102) (lf 108863999754296) (lf 16577872102) (lf 16577872102))) (node (node (lf 2080563219) (lf 9298113855443775946768) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 1008923970718318670) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 140753058881640) (lf 778315) (lf 778315)) (node (lf 3195157) (lf 7969885243834116915238) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 8264898036627138740254) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011888) (lf 1071941932861472780) (lf 175926223011888) (lf 175926223011888)) (node (lf 1013431976714764496) (lf 8781541966586139164680) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375437) (lf 1108019664321937512) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 112160789856286) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 936833944174329870) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 92369916067880) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 16375832692) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 6789140491931134230550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 6641584550441164013584) (lf 44533509398541) (lf 44533509398541)) (node (lf 7717953587) (lf 7896161325630509187124) (lf 7717953587) (lf 7717953587)) (node (lf 118211661586583) (lf 1044936279022436408) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 17181573200) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945346069) (lf 774702704026288152) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845361676440) (lf 747682759421771784) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321741) (lf 82472499068936) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 1099005860212703280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 774711500119310376) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 1130493676355878932) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 11677319203) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 11543363628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123159329734800) (lf 1130533259848810532) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577896691) (lf 11006246948) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 7084333429808762830864) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7896161332227578953792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 1130537660177088582) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 16510779508) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094462601) (lf 864774696573861912) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 1130534357481406472) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 6125057697579801018376) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 8781587036667273412678) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 85222217875478) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1044913185855242254) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 13690830915) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049810471) (lf 7822284274044454305838) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200349672429731860) (lf 1130531060959739942) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139104664576213) (lf 16510140454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136316053) (lf 7822284257551779889168) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825524759) (lf 14362001480) (lf 3825524759) (lf 3825524759)) (node (lf 123709622509781) (lf 1130533263338471512) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 8560181053094384680996) (lf 3227913) (lf 3227913))) (node (node (lf 156134677839884) (lf 7896161310237346398232) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 85221546786828) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 936823494652854280) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375425) (lf 1153040265822011472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 774698305241579536) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 16845684774) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 134150351650836) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 6641512492847125954576) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 138550143057966) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 138003205521456) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259798) (lf 129754720993336) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301523) (lf 6346391613663047041048) (lf 87421443301523) (lf 87421443301523)) (node (lf 466969) (lf 16912449614) (lf 466969) (lf 466969)) (node (lf 1810643) (lf 1130537662861443182) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 8560262118987189125158) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140077751713934) (lf 8264916051025648255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 135250333237260) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214430691536) (lf 8707800026287440527368) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3539277) (lf 140753999134836) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 10603839518) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 1044920335231418382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 738667307924226060) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 810742501865848876) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8633859947400709554314) (lf 7896071249239915102252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 2097403) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960495) (lf 1107975678353244182) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697059469) (lf 756683907470262288) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 9298167918430513791028) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 1098979474550980664) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 134154915053656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 172627352502314) (lf 828747552714588168) (lf 172627352502314) (lf 172627352502314)) (node (lf 8389369941) (lf 7969669054559328321544) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 7969885253729721565240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3162479) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 7084333443002902364200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57730333745161) (lf 891797948303196180) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 134149948997646) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167751181) (lf 918839882200670272) (lf 5167751181) (lf 5167751181)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 135250937339940) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 118758262374436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893651) (lf 7822203192758487072784) (lf 1677893651) (lf 1677893651)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 1130522267685158992) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 954846689523990552) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150015983770) (lf 138005219180552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 7969732104954111623176) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 8781623065464292442182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 954855485617012776) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 936833944711200790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 8781623034677966864398) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 639043) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328842871013457958) (lf 11677532206) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134704738771155) (lf 1098969578946330662) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 13959299120) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813074) (lf 963849490866438160) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 170428060712982) (lf 13690847308) (lf 170428060712982) (lf 170428060712982)) (node (lf 1008925627905638552) (lf 138005219835992) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178765) (lf 9003056033251550101540) (lf 3178765) (lf 3178765))) (node (node (lf 1279072875734794252) (lf 123155503644696) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 1130512367516958732) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179345) (lf 7305739390291907379208) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522881) (lf 8707908156658962727000) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79790579942186610048679940) (lf 1134986279256612880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 6641611587432091074604) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898132620) (lf 13288824902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590572) (lf 9002947938064399990804) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206245908618) (lf 684626313432203280) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189333009) (lf 105565196386356) (lf 26941189333009) (lf 26941189333009)) (node (lf 12617969311018801217558) (lf 138004547862576) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7047159865) (lf 114362497499206) (lf 7047159865) (lf 7047159865))) (node (node (lf 118207768879239) (lf 711652309242986520) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 123159664394326) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 135256306049140) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 972878680487821360) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 783713201815928862) (lf 417827) (lf 417827)) (node (lf 140750441906360) (lf 698140415144149006) (lf 140750441906360) (lf 140750441906360)) (node (lf 106994141370981130044981282) (lf 8707836055084459556872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244369)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15436669062) (lf 1130534357884059662) (lf 15436669062) (lf 15436669062)) (node (lf 1908965) (lf 891789696731316236) (lf 1908965) (lf 1908965))) (node (node (lf 1006739467) (lf 94568939372588) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 918828887084433452) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 137999715532836) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503516619794991923246) (lf 7674674279463350894614) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 936828446616682632) (lf 6641602564839673528336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 918839882334961728) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 1130517868967493702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3129454) (lf 134155988795496) (lf 3129454) (lf 3129454))) (node (node (lf 10330428896601853558792) (lf 8264925054926368129048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 936833943771676680) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 101164197019656) (lf 1024093) (lf 1024093)) (node (lf 3375405) (lf 8781623057767711047736) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 8264925063722461151272) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 1071941933398343700) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 738668407435853838) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 5235081283) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 9298167914032467279916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 1130504672680280102) (lf 14295916691) (lf 14295916691)) (node (lf 8389566579) (lf 16510124068) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556941829) (lf 7084360451406527102992) (lf 3556941829) (lf 3556941829)) (node (lf 134702322458773) (lf 13690830920) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 1071971070926241872) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 9002758795676143108132) (lf 3326211) (lf 3326211))) (node (node (lf 972861642219094152) (lf 8265060162915189489688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 698139315498287116) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 747672308155727880) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 8707908146763358076998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 1134999473396187176) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323595) (lf 1044920335768289302) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249640) (lf 82473304375316) (lf 15638249640) (lf 15638249640))) (node (node (lf 81604190059559036492267526) (lf 14362001475) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 11677581358) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007239381) (lf 140748629696550) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 15972810800) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044108140563) (lf 954842291477528592) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825639465) (lf 123158993305676) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 1130534363923857512) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 140748628820006) (lf 3162383) (lf 3162383))) (node (node (lf 157236471259158) (lf 6420223629252828135454) (lf 157236471259158) (lf 157236471259158)) (node (lf 1581121) (lf 1044920335097200652) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 7674737322161552801800) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293511) (lf 1108016364713263192) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869320014209030) (lf 963853888912908312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 8264925065921484406828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806735) (lf 14496784472) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 10066722838) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 6198817656675055681552) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 1135006070465953844) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415315) (lf 16510050352) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056435) (lf 134153707094086) (lf 2056435) (lf 2056435))) (node (node (lf 7895918115861830975622) (lf 7084306412609045069848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703145) (lf 1130480481410842632) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 6124949611188743929864) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 972886377069330480) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 8264952079822667284510) (lf 1466531) (lf 1466531)) (node (lf 15369674957) (lf 738675560569667598) (lf 15369674957) (lf 15369674957)) (node (lf 1876131) (lf 9003056017858387312648) (lf 1876131) (lf 1876131)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p33176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a60908098a24f09ac32480590469449613882b892cf0b14353494992ce2524362894492cf1b1c3658966a2471354887512180f61e263c4884d0e991ebe42087aea23f195c114911da05220a23d5c84b0f55446e88387f48fb70fe4209807b0fb6212c3a5485d90ba217c3fc5119802a00640795117886a109c5ce5115851a0b8a889c47d12a5444626688550ffb21243fe510f8062102235ac60d0dfe1ad42c450198c461c34343847520321a22886c63d0cb5442e004878710961cd2884c36f1de5211e42a86f90e831d04423510790961f6a882d105220e3b2411e8eb8a20f09541248eaca20b3abc76d82431d85440e00280b8a20307c410450ff80ae024a87ec2e30d4943ee31e8658a1f307ec324860c8d631bfc35850f78222256287ac9590caa2462879c75b0f15406639583cf0d4e41f480c9071051a1b7419e82b88d631ac42c450f186461854014820aa1df0a3405480f0a1db43b408781011c6143b670281091c1943ae36b8716a1d304a40aa40d3887e163c22940cf819e003406950dda1ba173a873c16103bd439606e81e0a1c71b4c367860ca1c30f2433a8708a1bf174486ec3e708b7206c40e87d483d707240f5445588aa158c22d50db89ea1c66846877e87ef173c26581d282b716ac38c415782ae003c0ad43f583f200bc315833d04e2087a04dc3f707320fd204cc09b0016026239dc03b08091ce6004873b0e71428603290a0a1b3174486bc72321ab401c40b476d90921db2850c5172141434e30f8402a1a307ec13682369fa3011c0858fd11da9433e30a82089fa3042c022803f21623b0a272c4d909ca16227e6c643046d3e6e7cd8fd10dee3f32866c1f9007a006a865c4bb0b11432614682b88ecf21343b34837909620da60ecc1f183a1622863c62d007a101a862c84d0f11430e284841ca183190420f50bf8a121082056c1cd015942f632390bb8c9e0b9285cc20f00351d1e3c285d10e8e207a853c019030d1dee853877aa16f1a4c17450b5891240863a187808fe740843f950b38cca1a82858c64f083d42be3268236a15b07ec11c50ab825e05f2854c12902f9429e42f8816a14b051c0a6801aa1470a3417450a18c96108a84fc64f084542760fd864f047120ee33782ae8eb721043ad476990761da241ac8411069426e35786daa1332dec3428abca12f1bf438c50958c9e08da401c85f1005424e3b888188e871d0c3f947a190a61e82848c8511031423e401885f109d202640e8808a11b1d044035023901220743e047a9879e41a23a4c7b710921dca387c1c9039a03ca1c9c4a9091e408c3878959168a2b5c06d85bd0d3a1c8c42e88650e921d0c3e7884f0f521fcc2458563211a2c7417c82d907260f9a846c72716a6422c57e900314ba0bdc11282daa1171b1c1e28706a1130d6c1f750878f6e212442a508590ba217c3d95083851a0b92840c63f0cb11a0e146868304220aea83fc5f90dcd3bc62a28b4a8cc3198437886f31dd5198677686f51e21197e32f85f90cc11d167788f170dee3c7a387c70f0e4e408c25485e30bb6168c3a2507d8c06181c350507b8bf217ec35050799fee2162830c76f109e41260ea8709015e19bc83448c58c8a1b9a3a2c959168a2d4c2de874520c2409450547458796167c0e481eb03da03b482488c510b21d143bb81d5015e02cc55383cf08d641a2462c3cb118a40c435e86c51696100400d8131025213aa83bc72120eb401c427507390a24152838c3cf07dd41561e19054a0df0f3c82dc38507dd40061c090008e1f2c7425483bd0e1e416c8318b4514ba16f48268afd20db0dcc835c3e520cf1f3c832c74910ba1c8282ed06507c91c3e2d185e30952408c395905d1dc21c3c386895920ce02bc0598aa720d30a3415f506788da3822832cffb0e45417635e905920c641743788ed8a0c7256417f8aa6a0bb417476d506192b22d1406c8a0aa0bf11142c4505d8d7a1bf476c86f51da63b8c31f865f0cb209b42fd861b0d421c6c1ce82e4a0b70c044ac50598dfa0f5c342871aa0af1d243dd8354a0ab167c3638706a0a740dc1f250518fa21dc64298770a09f40dc1f1504d87a60a34106904b08de0aea825c20d07a60ae2824c0ef03d91ed642987b4a08f0c3419750458a5612dc2685043896e13d2820c401003540fe198903aa07b074c38381350d7a13aa81dc28d07a60eda81cc59f03a540de42887d0a06b254c06e8904a0670c341aa50318b3e1c1a817c14f038d40b630e8658a05718a4204502990961e42811c4a912b2408c81483dd168a2b5c1b482f90d5316f43908ffb07d11a9e35386010d5140a65a28a0b204f03642df902583c21e0e3c1874510ce1c82811cb1d168a0f6c1ec8a0b01ee2b5c34e80d91c6a38e407cc6450d5103de07b801301f1208643483e30faf1d1c3eb47378e6e20842fb5021907e219280fc72305b2219480ec83f0f51406e2e08722a0330f6439547a590be1e9280bc129003540560e481eca02712ec275485190a62142808c7cf201f217c3bd500d83c2402e4339009903a1e0a803c85f10b9401642e88650e921d0c42787f30e12158c245500386fe40061e683ee9fff0f4c15d4ffd87ce3fee42e885f0f9d3fe61de82f107ce02cc3ea81d51fef1d143bb4ff58b6217427f9c593077a074a2eac5b503bd174e2ea855f0ba53fc633683b10b11) (ReplayFast.packedGroup 6 0x391675b84251d65217e90d863b05921e6a429d07b21f521362e29014909718f4859484988fa11ec722484181c245fc114481d903a3d342138f528f371f843cd8228907f192411a482788261f743fb8825894e17242ad40098ed2002240ec431084a3d3a40dc64108450fde2c983f6902b073489f48138c6a447a408c66520311d163808ff08cc319843a2480d808a4672405c1f1219d1f6637e90ea81a7124c069420783e2081a102c1f10409082e0f8820a882b0fe420a422983e608a2208c3f90821105e1fc84168f0b1f643c247798fb21de23e2c81d0f891f3640e881a85171f34145473f8f9a1cfa3a9c7cd0ea51f7e40a87de8ebb20543ae40a1907e02823f6c83f0fd91d9641f87648fcb21243f247b790921eda3cec8530f391cf6429873c8fd3214c3f447c790be1f1a3ddc85f0f751fde42087f68eb321343ac473590961cd22fbc8270bed1f2641285f68ad7204c2b547c7901615aa3e2c8110ad51e76406856a872f1f241cb47558f8e0e5a39ec7c5072d0a2e3ce828a81431d5405040098e7a002239ac73500111cfe39f8008a43718ec029847d08254866323841aa38301348e051758a9e45d28bcc1bb22f108e60fd8238a2c707e48b1512783f6449a104c61704113f860298fe082b71bf40ad50e58b7e4392878c25921e141c61ec9070a18701948614133839604ca35dc6ff0d750a5e0fe8296846b07ec11a423383f608ca110c1f90441087e0fc821e843707e410d421d83f20872118c1fb046119b6380866c8e2f1bf438b47158dfa1c52389c6fd0e250c660ff8318843307e410c41e9839207a20f7c1c903dd079e0e481e68e371bf438d5031879640c290bc063215d434603190d0a42b019c84e50598b564162909c46d080d484617086a6a41f12ec28c520d82de006a161c0e300350af615e839d0585482e09a81c0a413192c20f511f8492447a903c05b240b191c20f44218a0e10828d7c625235d1dde3bb8397103a1f22901c26b2403016411bc1fb0c9208da8ffc05904d642ba3cdc7cd0f35447e0f982cb223d447688e8656a3fb00c48c150d98b6643628fdc09123f3003407a51f7a322195a8fac1fb0c9a08ca857c1fb215d45c632591708ff7214c3fd51f38636050a8f8d05107c1203e1fc880ea3df019484f51ed80ce427a8b0c12d0b11139e2739160a3d703fc03d51e980c6452a8d1c6232345479e01d801aa3cb00840cc807c901f13bc20a452183e61482403c4f10ad6201c424880ea3c7042c03d51e18cce16228efc03b21d120c63a988310cad47764188752a39706d48e551dba25e01da286c5130a191d463a88305102a1ec285fc065217d47662d384eaa3af19048eac05b083d20ce42688328ebf212c3af51d38f220c128e8c0fb058a0c128e7c01901f50c1e0f98306a39b06dc8e5c02d012d472630f84e3233d1f0e42f87c3072d471e320916ea38b18fc32e85fd0dcd46760f982472339470e30d8080a38318dc2428412a37f00b404951bd8d5e1b9a84ac1fb212946ee0d580969f9b07ec7e651b988261d8e07087630fb91eae31f865a860f08a418387918f561e4219cc64304de469a199c33906660eda8dbc6630cf142fe32090bea36b181400d51b3858a03d28d8c61b235f00dc23a8406a35b11cc23285888a1b14342c44823909a208c2fb51ab83f608da8d4c641234f187c32e483d8fbe1a7c40a883c81031994345407f80fe000404051a58c7a1a928d1c6af0e1a1b6a8d0c7710ef9467e01d8408a1a3190c868519d859208a28cdc2c501f5466627686e8a32f002c31484e1081146562718154a327191437786070d55140628285010b11464688388288a430b2c114451f8a3e15dc290518f80ce42c28c6c551231712ec28e51898d5e18a430651878c5213848874e1b8046007c70d513f80660064052913f076d461640a8750a30706c402b80968843192c02d8420a30300ac08a80cc8c3b187432e50f183e243c28bfc7950ec721043b1517d801e002c0be517b801605fa8bcc27701310d2e030841e868f0d2c1cd8346a2ef402c0ef51758b42170c2f3509580ce42528b9c1750b8e14728b8c507083545be30f8658830b061473381991dd506160cb819d1cd506060c28015030145b68b6916f1d72095c776516f84b6098c758516d9b4e367c12c8d98a2d73cc476083291ce545a62da90dca2cf0df41bc89a48dc71b8c7358eeb031a3a12371c6e31cce065472f46e38336063c74046df8252054a348c6e30bfa1b7a346c6910bf61a323d1c83f0f45459639585eca2c718b4110516189b616228afc6650d45457605180c8a2b71abc36e51598d5e455e31486dc83db0e7c1cc85c503d945562d2872a84730f7411c51538bf217ec35148318f9a20c2104c1f1004e0aac10451518d5e23128a7c0a301e1033605180cc8ddb1bf439646e98dd2180c376514d8d0a1ca28a5c1fb0c9a08e22f7c3d9214517b62f7856d0bd91f2e43483970fb21f2a8a4c35510c61efe42487bea28f0aec161828f019545162e285e6a287028c0655141814603ca89fc33302a544f60fe828f00351f6e02387daa277400c1c28152a27318f4350513787b20fba7f0c63b08270fe42094fa79f4e1bcc3788fa09f4f3e9c37b8fe0a26b191c350513387f2014c20a5131873e0ec415c512fa0521d2a896c1310a021312895c39f0b11)) (q (ReplayFast.packedGroup 6 0x188c36e92b18c0e1a1a957c69d1f3d4ab605b8456a5572cfc32a8a62a55328d432a8aa6a54f1a7454052a596de037457752a38c42086a950caaf016e2d5a94fc0dd14814a7632a8b44a537195456b529980ca10726c8c65f168a272c6c88a669d33197c56b89a11482364603a86551c0123a63b287808eab1d54474805300a23642474c7551b86013c6c94755808601140238e98888323dc47680dd11d10a8e017821c82d701040828076814307c41fc874d0e964314883910108261054151829b06a205ac3aa87390882028280bc05d202d4a5e31d8228a497492c0859120a52b028c068529382560c628e7c05d239e061a948c0230216448493c4fd180fa3f4403f528f8c2a195a946c06124094a2e3169212907f017c41f528986460812937c62d24dd4a1e1298619065201dc942c7890415498601c9260a507171c80a52818016087a93fc063235549f64e5849313ad49ee01b8404a4f3185492552778c5a00f420552758c6610bc011861524d949ce30a86312466492a8f5c01f008247aa938c2652129427e284909ea4df00f4204526d906201ea935c50309fa1622934c45d0b111e363c6820aa4cf11b48a1526589c61cea8fbc63108f647da931c61f24253fc601d8ff0a42700dc9094fcd84d23f32290c6390a414986139862124bf0cec10f525d80ce430292dc637003e043423d87da8cdb110c33647978c820d2a3c6c78d02851da63b48796a4b318e4022810705a6495e03d9255a25e08a2929c23b0cbd4946321865ca49f016404b51f9823247e4049524d884e195a87fc1b121fd47de8fb84129d7b015408a80a31d79492e01382a522014926191820aa48f14247a752458c56087a921c56d0a3949061e99068a47f053c809523d82e204ca91dc057035e025a91cc3d9200548ce8629232894f11f425352378aee179a91ac0530c761482919c82b0cad48be316821e82bf057c39a522d92ae23cc0b18904a4530bc44755227879e0fbc912c3a5057d4876316821ca3cb015c0d78090a36700bc10c518980b602523c6c7690f1945fe0188094a23f18d41278228a1d7011412791e48f3718ec02982cb08f61e6a75ec63b00a640a48d982289d2b18cc21392269d230b84747c649215920fe170883e901f01444074297856a19a414b4763809a470416687629d1b13a42054e7d8c021a1a14bc0a5052d38a61ed83f29c2f152c29889d495f318f432d49b59d721bdc758465b8c36196a42fc5a50e25209e025885e904b19948c4481b9c52206c02c8af91d7a3ad44138af91c2e206c4128059213e26d47594e41829204ca412c059104a00c404b48259d2a016484f8e910c66013423e84130fba1fdc1358e8f1d1a0424412481b9c52206c57c88271c2e39f44daceb508fa43ac4da481b9c82206c75950eb82ca2d0a720ce411c513a2e0b284149c833ad44138e171e9e3a2c57c8e41220a43aa720cf4f1c2e3ad4720823b223d3a2e748847d1d1544a64c08a5902c6278a875c98102ca29627a4c2c904513af61378097005644a270bce170cbe3d22722c0311c87187c2034e179e9209dc7588f4f1e9248747224af99c523af40dd81b71e9e390c70b802b104e3ad48759225011e3acc23e917f0c8618741a38af8a2ff3ad423e8eb11d5a45fc88f5225837648a491250eb837600ac75a8eb308fa48b4917808f1d6229548758eb8a463079c1ee8230a45f01640268eb508fa025411d8eb91d5e18cc0849226a45b06ec9124e9387b6079a747ce931d1e1bdc74a50eb84be3aba75ece291e9e390c4138ebc9d173a2c0258e911d2a3a3412490ea9d7b3af475a522b814e032a56dc16d15b548a613780590129489673e8eb1069e3ab2722cf4f1c89488e2bc85e69d7b39f47598eb71cc711f42778b429c2f385c71447858f0a15aa57ccaf91d62398c1938ebca443101c202862909d5385e7a78e16a22717140f44e179d6a385c7218121222544fe0938025013e1ce2889d1131d653fc6274902a9e9f016c20e481b80b6206a721cf49104e3d3c04380591fe206ec8d3863f1c853fc67a7805b1c8b391475a4f4f9e920ce47a4861f104e3d3c0dd90811c873ac47218eac9e9f3d2475a881b1c893d2675a913f00b63fc279cc44501593a5e6518ca50b11390e1a78e96904f00c44134e4188fa3aca70bce290212040c70b482780ae209c7208e4304ee3ac2720c057104e3904721d223012d390602b8eb5104e10749109223012604849128e4304d6390423e8f489c8708ec20e8eb51c8611f47144e439e9e390c79c8f410c6a446c81488290cae18448d78f50a44b015c20e9223012603f411d922504d639047a58f49009a18cc913c4130fba441c3fb8829094a195c225860f080d489611d841d223d488e0d78eb0a443015c89fd13f1d69487e3198412a237012c1648635045140663238422894f18cc209911b094d209e02b8eb5083a209c80c921d86b63ad47148eb308fa461c8e483471d7a398c1938b0ca033406475a519d8c36196280cc82700ae10747148e451d6611f475f901914aa485c756917f848a3aba80cc23b04de447a413c057083a45fc80c81b1012603f47148eb308fa209a8bfc057227f10747f8511f9c523acc7568eaf009a43ae31d82c90f371e6c7f050cf8c4a101a413ce291d723acc0268633104d406675b86f71d713fc675c84271d65) (ReplayFast.packedGroup 6 0x40c43628b109cb70b0c15083cf0952123c9698e291cb539ee2df816d081e42d40f14e5b8136421c73d870b1cb6282c50b89fb143a103c21f88078b7a1a74243c807090d39ee38185c325aa17a434885531352274c0ab86c7028239ea72dc6a70e1640841c286e90cbe3aac72d816d169e2ba4537869d0caa3f9272dc65f1d56396c520929b1fd13aae32f8a67253a3fa272dc69d01ba3aac8e78e5aa04317044e589a113aa10fc34e80dd02da40842455087a10e026a953c13b03a5421e1ad859f210e1e0e2e0878321cd421e500830d078a1b1c845813b210e0cba46ac86110a2422a161c2a1079e0b0c969809b0d4e0dfc46a8fa1a5be3cb246ac2a1079e4b4c32f86a71e5a3c8c32a845594ce1a7452042c388aa0a8424784a90bb60f3c3818fa111aa4a9c2dc85c116d2285c1ed81eb02f20b0c10a80c125760af2953c3cb0b361c84430877110a23d548188709089a1af433781d7026a431c832c34907560aea161c3db03d6213402e82c29f4310fc2cd85bd0a531c8443087e90a5219bc2284f5590a21fa42cd83cb0e1219bc294d0c708a602bc15e4455854212a459f8b570b3e0f2c22a85290b7a1c8443088630ee2214484690310e123e8435e866f09d6431c09a82bd015e075a382c2a1079e12a424792d31c524b54385452985420f3c254848f0bc6153c9698e290e1511562548b5716b61b142de872120ea40c2150c4a9091e0a8429485e30e4e1784382845516ae2aa41e485bd0e4221844288f5516b63fae2cb86c50e0d3d562de872110c6423443088510ee20f2459f859f20621c2435e8fa109d6431c01d8135029e101c0eb89c10bfa17e4155854d0dce3d527d0c4b509762d74789c40f0a6a13c222ac59b08aa3c4c33a90e1109e215c80387ed1f424a842b3c7210ace115a7d0c6750b3610fc9564f138b362a9c557843f079616f4390886110c621443ce87410e0e12d435e84eb0076053c20389970bfa17e42a6836f0dce1bec7d0837f255111567898aaf16ca4a8433a83c908a93c4e789884f1e4b401c9724f138b36438455b8e998d8a40c2382cb6f16c22b0421f85bd0e4221843f4859d25e114a615083cd0952123c96985290b421f6496a8e290d4e1c2c3828b6f1c4f288c973843f0b7a4a946c8c48b100f1fcc392470b967e2d5c56c8b5d141e16f434e840f01ba1c943f9848c8e0b12a429485a105420f343ec868d25aa4b4c385811b01360e041bf86e9100e19d438248079e4a364434e8e988e171a3437487050cea3fac71392e925411c1655792a71fd914a625482a10a5217742d2809b07020dfc778865f1e2514a615083cd25a612a49758529167e2d5c56c8b5b16ba16dc34e870510121c92294c48f09520a8483292eb25e6166c34685290cea1ba47934529954e2abc55d8ab70a5210fc2db840f096e201a22ac59b0d8a115438552f396de2d4c5608b7516f210fc29485950b6e103c25b84f125e62012975c48f09520a841e692d320ca170c2f485250aa64bac5ab8aa916c22b645ad85bd07921a742cb86c50e4a4bbe83a8706a5d74bac9778b6f15822dd497385bd087e1654392886125e71fa4978c0b708a54bbe33a8aaf132e2adc2de92a706de1b1439286f925db1d0443152eb8d1a1a9c7f592e70b364ba45578b6513964384362836f108d4ba62cd85bd254e41dc87052e796de1a745775065879a1c5c36a84028c0f1ff426642a185421c9c1e884a90b4a1c5c84b86230d16181c37082a10e4e169496a82a107a21c9c2d28717212e188c254868b0c024b4c20d906515d22aec5b48b1325c71a7414285bd07824b8618692e2a0cb0a841e887270b4a1c5c84b862309521a2c30086070dce4b4c33286670d7a1bf42dc92e10f664b9c8328afd154e2b5c96f83c1061a0a14971c7cb0e4941969719064a5cf2abc58683c1061a0d8c197832d0406299c09d809b070a272a971c69d081e3f0a970c5b905420f4439385a50e2e425c31184a90d16180430386e725a6199c37e90070e4a4b7c9709065a0ca2b7a970c5b9200e1c9434e8aaf161a0a141e092e2a5bf2d1434e8ad6a5a70f641f95065881e34c483285d70a6a3eea832c5e909af135c2c447ef881e13e2150c4a925a61fbc5ab8b0516c216f415047058b7a103c29484b709e10a861e0830d06c61b1c39088610f6a2144196870505421cf23f7d2d325c210fc8328b190b7a123c2ce80b725be2dd422985a107820c3425487e70fde403c3e387c30ef212d414281d715de04d409d89db0aaa13ac3149213080e022408e81bf01aa03ac0ae81e314454196970843f25a6123c2cd86750b7a02dc22b90650fcd4b962de8720a5c70c343e152e1a5a62dbc254848f0cea166c95090e108ab215c3f68454a5ab170c96a52df8b2a02dc96e92c7a58e114a96ec3c10b2a02dc0a081d6a5b703ac42652d98aaa16842f452d7870a026a96ac54f0bd14b4e2548aa9155e2b04547859b0b7a4b4683b908aa59f03ac17452cd84460b92810d02103c54b2e3218232a5931d0442a52c78fda1dd2962c02f012d4b0e047811c9013202443352c18c964752955c3c5211604ec42c8ff703a53c4e34692c11e224aa495586751e254b065a98a750caa3c4295fc4490b114af63b8876aa577431c31292b985720a4434352b789d64ad601d90ce9de33bc44dd854113a53bc62a68ef0a567))) (q (q (ReplayFast.packedGroup 6 0x2f2c02285208d5b198c5e38617003a094c88090c510561e1c9bc8bdf0c8609b45e98bc703e200441cf83ad0076187c5df83410c1a0c8c356889914ee1a6c39b53798c62195c217921517a932b61cf83b1057e07340e48cad14494dd60188cf4a6df0b340808304a6db07340e590cc99eb072c0e690cd19e932b616680fb17792f8e656936d17c533d667a9375073e0ec415f81cb074e073400d81fb05ca4dec9bf936f195a4de45f14cad854a0aa4656537fa6fe0b341648cd2a6ff161c2be85750b06300c9bec2cb18394dee0e681c901f533d69ba839f07620afc0e583a7039a072467a8bcf19f23274155801b03f60b9465d936f05a603ec603537997962ef45e382c9054e4dba9bbc1cb039a4dda92bc1cd039203ec38782c501fa495a9bbc1f900354dd60e581cd0036181430486a0a6e74dcc11e8253171d4dce64c824717154dc69b88255049232629b8cca9047a33329b7c1cb039a224c00d536d854e2f1a9b5c0fd0e1d4da60e681c900fe05ac07e80f317791f662d483d50fb14d9e05b81d48cd71c043358588a6cb07f40fd82e2a6c7164c953536182f205ec00d535f8b66164c3ce535d85260ba29adc6d10daa18329acc5b326af4bfc86a85cea69b0a1406d934ca6ab180c2fc86e0a6a7164c99e53518b8e05d40f4534f8b8e05d40f5534d85e6407e34e901ea697164c99e90930b9d4d2624d85b1268f164c99e9345a12617429a1c0d9093607843bd85d2a683078499fc77b0b9d4cf61e380b303a94cee1ed8730a6730214091529d873a0e64115929ca66f023c09242eb8ad2133a173c2eb074a0b9a99ac5bb0e414cce1c984ac9cb71c8497683731cb52016402933190a23a62997c69d05b14cb62e185530bcd2d3636386cb16994c7e2d2931e9f4b1a747d2532b898604ca994c3d920b54c9e1e8872707e5402e2e0900aa64b017c11853238e52026a714c1351c514c861ec9000a63f1c9c84b531d861a1f2c390531b85360caa98cc06321514a4e35b9292a62f0f349695315908e40c2989c6f925da1c82805c16d0e4a402c0f150b781aa42da96ac5a125a91a8e32286a2a623086c31586270e354c3e1c0809aa1c3166c8704457887e115a27ac4b70a5613d2986c5c30bd54c2e0448124a61316e439053078d7a40c2982c85b1d314c0e40484f4a603401c97fc5b30e41217625b852b09a2217439050778b7641dc74c520b82ba482a97ec4a90b46179a97cc0c125f14bee3218658a5f302ec00d52f7841a09e297ac4a9018a1a143e052f38c4a1022827d04f0e0d4bc680392eb8b821c82964c5970df24b2438352e9a0ce0f8a973c3e3206e1c2296dc57f08ed4b4621f845090ab0c3442a52c584460d4a42ac3c510a94aee3148406a55b192411952a980be0ba2952c4bf02653d761208f5ca53b03a4171529b90a21c1a911c84f2115421e15c8627043d215619787b710aa1c1a811c385010e0712810c20d1de23d5638682ba9de308341a14eab879e4b4a73dc4bb0a35396e36586f89c531af41a24e27844a0d4a444c30d044a0d4c3df88630e411fc605885ec8fcf170c2a985e88f83488c23b470b87961c22382c05f00350ad615a83b7063217f495846cd895a17b2358c6c50d8e2bea163c2c706a514a609081250572015413892c4890f031415f42d18b2e422a161c3d125a50a861ee92da8517192c20d40b1816212a4150828b0e4e16745b0428b89520a2c15082c30b3a1c12161c59d0b322d6a150c2a1079e02c4254848f058614a49698e2905a22d945ad8ae5143610fc2de80dd0d990b4615083cf095202c414582c30a52123c9698e290d62026c1ad87d90e0a4b542438a1715be2c345b485c107860c340b683550f7a1f043df873d2012218c0f182d10e49121e21f870b141627ec50e85bd0d3a103c243470b8b7e1c2c06e8ad715922ba4186816d081e14d41aa902309f11c2e2df86cd15ae39ec57446cd8d3a3642358cb6f16c22d4c5ba8aef144610fc96a80dd1cf62de2294c48f0a510b0e15083cf016212a424782c307e614a63938b6f16c216f421f852885870f6c1ec80b10952123c161872716de389c5b044b98b7a10fc6c842c387b60f6415083cf051602c4254848f0d620b0c5118a0f142e425c21f85bd0cde12e422846b1879e4b9c84b8681098e100a161c2a1079e131c14580b109520b0c5b790970d02100a161c2a101360f3c1ec83db074e0e94263828b016212a424782c30182101225cc7e7200e1c92161c5c1098e0ae415f86270586364421e843f16c21c2c38b85c3067a1ac437042c381aa4a9408e83f50e2d0a2e05882a1079e12a4247858b0bc2169471492d307e62dbc5b08a2325ce0e942de843f254a122c3f887e908a21b3422940b185420f3c254848f0516162c2ee85e10b4238a405882c30b8212e2366c0af0cde0afa25cc72110c221448458eaa85870a2c2f0809b0b42177416140b18136285c05882c387023bc478d40b1941e16f450d888911160a64500830d01610a2e15084a9091e0b0c72d85db0516167c25c85bd161a285c186908b06c60f6c0f5884f02ba415a339c69d0e450a2e2cf85c1051512e62cf828b89720a2c9688b0c89734b44582428b887e3d52058c3c5087e1b34818884f10ae401c3e187c70fda1c8c25c845108a61a5434e86990ce602c414585f69eab1c847aa88609d57) (ReplayFast.packedGroup 6 0x21b4225860d08061a3c36786ba82bf0e7c1d881cd0396108c86682b90c1e31c40e4843704c210d421791a31a6a2f6470d8eb51a3a07c41529279251a40643c3878f023e303c284918510de240404f804118ae057c0b5460f83960734866860f084631c40e681c9112a2df45d68b8b173e0a9412a9279021e1e2c3d7936f060a2e04162812501e122560e581cd086e098421a842f234634d45ec8e1b1a7e3ad468e82a524f21e2c3c787af230a0c141658cc503f6427c00d8c570076224667a8c3a8c1f108c638801107620e7c9b682b9176210dc217860f17ba2f1c5ea80230c4a11ac95a84030c3a2efc2708d6d177a2fac02092870312062c93a460f97c6322c30e82610c1e329c4488c128c1f1874130839f075a18949c7846b0076100c27083490c1e30b45fa8891854a49e49c3936e8c1f0ec41d3861d05d2042c00f826111220a945ff809f00820b3405b8ac3112a04ec3074895816e04e445488ab0e71224600f8261196a43146138bff013e01041668891112a29dc09c8738996b042c00f874d0f5a33d49b7830517ee427c9bf4be38216007c13085870afa15d42c18e971a560a9493c938f00761e2c3c78c370f5e46141828cf5058a0b2c6298d3123d233025d8c39f07624db415c842318e200441d68b7d175a2e2c152825524f21e2c3d7936f170218745cd842b174618949c7846b0076100c5c284e117620d241948a8e8c3b0ec41d381cd039203ec85d834a8c1f1d3403b4423839607348668422810318940404423884631c45c3826117c6194c008861d003e042c3078d5114ba42c413e460f8c66011c820807b194e461441786570c1e184c65a8d7188d62fce27084028c3b31c41308bdd178e1854011861d213a03f43878d6c8c3b31c4130920517ce35c431880fd0cae47749b4442398e22e1c1308be3234618745ee91b926da2f1c30a802326d2461441786570c5e108c5f9461d839a072c8668c71170e468c5f192731aa231a47e8861ca4e7007c13081cd039218cc02387db25223ad492d847d19622ffc92b80fb05c232626a8c2610b0e15f42ba85831d2e4a449398045008234ac6608e9118151876130929124e601140208d51199218746094fd1803e0984152927925221e2c3c7804100861ebc8c283051fa20b140c4939726f62fda9b4d36900f606240219275a72e2f028dcc1cb039a433484e51a38222042c5ec509d978e2f54820c04724e935c63878c7107620e9c1748d6d126242749bf4d6d820a042c5de4cdf824a1c3a66bc05310251d8e04f8101090a1d8a65cc04d2371108e2838422984f095493c4be398e200441d881cb073e07345f18b7d0c4a433415c8b8b04aa49cc5d686650de22ec45dc870d0d111b7e01d86de810311ac0404be398e2098400883b103960e7c0e686f1219a0ae45f98be317d632d49489273008a01046b68cd71d2230825f9c26117de32dc9489273008a01046b88cdb0c3a308a5f1c1cd039643341308be323462fcc65c929124e6011466f4be3839a072c866826109d241045f98cb9184e007c5f19278a0831c348204c27839607240c48193033205f4613539d80fe3f440888bd8a08318940e581cd0d121a3430490409aeb00e40ac4cdf8c461abc8d18d7519be4e6e33290f8a733090c64e539783960724284817ea72b085415c5393808e0114672909519754e4611d826304b6338492f8c9ca71f18949c6c46b080d4e2e0238257033a01f28dac1cb039a46d29c4c3b1074e07340e4863d0c864e1617280faa6eb187c928536b8f1201da008cc710022321a67ac043031601da09bc61704aa18cc21581368d5b027c08080b8826f48cc104401199ea00440188b8680232f0c0088cf5003a042c356936b008e04dc4188c1726f60b141708ccd048e18ec1148793218a082401e8ca89063011c3088261085e18cc9364137808e0fe4085801d013e20c401e803b195230f40f8825304121e1c3c78735230a04dc03b48318c2209842178633106247aa9b5d20502160aa4692826126d61e4c3d68305058a4dec605911b1d1e33029b5c587039615f42ba8583039a431410490cd1d2d32b621a928d1a492f8e3c791851fa11d163a28d1d086634823a2c429085a34d2356c853002118760e681c905c203ea008c5750b0e33d42be85830e8a0ec41d386ad05ca2f8c11d8cad04a6098400883ad0b0600f430e8ca8995b2f8c11d83b1074e1ab417285750afa161c2c1874519ea00441d69375195a09545d3861d8c86187c857860d0c3a1aea5f1c3b1074e1ab417482c519ea07340e48be3270a4dac0188b7ca70f43143d6536b85520c143d690c5041232b601e803117152f8e1d883a70d5a0b9417482c519ea00749b68be3195a185c880878b0f5e0c141d883a726d60ba29c2c0fd01e54de6327834a995b00742c3857d0aea160c5f18bc7021632b418287b1230a00ec616938300ee011c9bc5383839607240c4818b02fa311a356d36d0d5a31a29a0c5b526814e0601d8c2ca6f30d2c74b4cad8c5e193c3218ca31952011c308842f24d922665c5823b26e6098411a864319511ab69ba936d0d5a08ec9b9825304aa08d43218ba68d5b1ab49b68c8b17c608243c587af26de07340e480fb17f51ab69ba839f07620afc67a936d19162f8c2ba857d0b0e160c3a2801d178e2df430b825322021e1c8148cad0d5a)) (q (ReplayFast.packedGroup 6 0x496a551c2cb23a61482004c0090285057e323915e802300146388bc30202042c5fd8055170d00160088005122a057a491c3ef158517fe2ff801a922b1894018938c915b309c30a923282bf00140af81fb10911fd60179376846b31a41288c7482bf1fd40af87f5046a4a3463b489f8b0e15f42ba858317aa0a9474b489398da0b2c64547f5846a0ec49b6800518e200441d382e30fea224c9bf8897113e009c15288a9184e1e2c3ad86250062101c22586ad0c12302a454cc170592333244fcc9905922ffa44bc6652349224e63887f5074e0ec41718235073e4db415c88970c0a224c152841f1945225e002884983960734018801a8feb08d40028bd50c1300c48da841e846b4db463d800518e20ec40e583a7039a08d4171860917962ef45e3823d021211f41648a3b115a24d4045801a8c130ec411a839f26da0ae463d800518e20e9c1d882e30396073401891b500361824352937f112622b415288488ea311f41648a7c846b0e7c1d8936d057231ec0028c7100222f0c11a87508f63245405b890a8ea3072c0e6803100361d4444d82a518d11d461cf83ad084e10949798ca91a96138427182a51ac230f41a48329112d08d6008861b271219620afc3b1074e2e8a002cc7107620e9c0e681c9115235440028b9f1a3a468c3fa8d3f02be0b9466280fb0596047c60784851269057e4548005173e354468e804716fa31c48d18bd902be35b40e581cd03f61d4411a8eb5054a1ec413691e71a1230ec65a886da6d64a223d8d0af1a891eb61928a26846b31c4454815f1aa235b432187f507620e9c134823519be0ba23a8c1cb039a094c8668eb48923091c31d87da800b001444f8b7d1546124463888a92346112c0af8d511ada00442c383b103960e7c2be83a70aea160c0e681c9219a0ae48e189230ea23a5c6958253054a21b423f87ad0f62302c862918501f608149ce82e503f6006c09d803b186d1d462c3857d0aea160c0e681c9008e11ec23e8cb1183a094c15280fb00f60b143a8492392462f525bec1cb039a43342114aa3913e35445518bd5085231c445491a30022057c6b68b7d0c5e18dc8598be696fb011c3ed8413048e094c12e87e117962f1c5e9875324c2434403c8bbf03162f02551c00508960ec40e5839f039a433415c92a0913f00142258c7102be22a46a88d6d00220ec40e5839f039a2df45cd90cd05722e2c8e182a5175a11ec557400583960734002889f219a2e2a44fcc71000a080444f823b26e642bc5da489f873e0ec410082b9000a2df463882a50022057c4548d511ada186c5518b8521f62e6c0e581cd175a11ec44f91e695470e7c1d8820105722df463882a5021e35445cd815f115235b41d381cd039204d43fa8bad08f628bc4928b97270a047a3facc710022057c4548d51109635b2002c01118e2057c4548d511ada186c2c381cb0afa15d42c181cd23461fd4214874517aa47248668c371d2e094c152800510da43ec695486d839a07249b783052336302a002c01f0f5a1ec43ac90c5230a02e41028005027601da3facc711152468c008815f1aa235b430d87f517aa21b411d824724a22f2a491c47b17cd21b60e581cd10da43345e3486d808e004430d802300f61d3c3fb889921f62f9a3fac7f51a0a0e7c1d8820105722a7c1cf83b104020ae463888a92346072c0e68923003604944364923873e0ec410082b918e2094c00f88a92346354401d840112462a8c08f8c31186e04f40a0807f0f120812618c253003e011c92d924b00f617c43a690c5040a495c0a08c311d2230fa682c01f18e222a48d1815f1aa235b40088587039615f42ba8583039a4db474b80471a1e09749b98d0503f61f843a9807927064e0400d4d0f8c36496c687489988f612923fac01f18e222a40af8d511ada072c0e682a50fea1d2c8838899219a34162c3857d0aea160c74b8ca11a0a09b48578cb69a0b011c9b98d04913331c415288a90022057c6a88d6d0c36097444c925b26da343e87d8cb09a0b326490d863b24ae2ffa44cc2a5039607348668ca28feb31c415288a92346057c6a88d6d0fea011c02280431982328c629937721a200e46828c3704ba065c03f47f598e20a9400f88a92346057c6a88d6d00f601e4123825d0fea33046518d0521a24984629818b186d1fd6638825d048e0a9445491a302be35446b680110396073444c84a50fea441c2098637219a32646588d0f194122666388247054a072c0e6847b08fa433464c8cb111320b845ff4d6d97be2e9c69c8d252346011c214801f039607340e490cd1952094c152807b24961d3c2f887af0fb611f48e88c169aa3057c8608c829a1f09b457c4b97970a0e7c1d6826d172e0d041918a8e996b30ec0cb8d08994f01148ed85209153057c4548c82985b072c01c833b0372054a5fac25d1a1d22a600883b1073e186c45482b90cb246d4107865e97632f2c6698cc10ec6300a5d1c2e526f522a6454801097030e7c1d383ee958724ec4a8890185e224a2455c6370fb522a630d846b0d1618048b74895a1e602e2307c26d0cbd108e011801f178d057e00883b103960e7c0e6860f02be433415c808082bf00443078665084631c41d881cb073e0eb42c181cd0c4a433415c815f16fa2e2c5cf82a5004e095493c84270862043c3c58b9b17461d6c323928d20322e0408f85070d5a) (q (ReplayFast.packedGroup 6 0x35dc1a784e11a320cf49aa401780ce001401f8011046a321c00b81671a4a33946058bd5013e1d8c8f5874b20521d7c88d8cc10b0e038416282cd1a561f86324915e8b0f302c672823517aa321c3b191eb0e9640a488d8cc1000a002c3f085868ec710d45fa8d1c8b0f302c62d8b9b1a39059e643801700ce001401f800b002208d40b3842f0c66161c3b1801f00f61f6c3a59185220e20bc412880d271e2f9a406cc230c66321c31382350cca203487c8c2124992096002847d101b18cc01f841509da2e8c3748d448ec718cc2178235190e2ef4619874b220e104c23e87628b0f10bc002800b046a321c2c3801f179e2ef45e588270ec74e3c5ec4587874e0ec41718005085e00fc0088235190e161c2be85750b0601ec3a590290ec6301c6018521183a308c322915e8ec710bc002803f002208d403d874b220e40a41d383b105c6321c8e0876319f219943518cfe8ec708d4217911b0d4e2ec20b3c005007e002c0088235190e33c45ef8c17003e30f403d874b2052059c62f8063199a1ce631d880c82cf33c460b8bdf000a019c035815d02ce01a20b4c2c522bd059e643800b187a1d8c6ae864901bf42cc643401780ce001401f8011046a321c1d883a7039244c42118be300f61d343a590c5220e059c1fc8017058a0b8c031822b01be33c46548bdf182e317c0f8924b054a027c39c85f113ba05a420a40df8022001401f8235084601ec3a5875f220e18cc20a882517fe2f1c623809f02da037a412c011046a41020b3cd2519ca227c4058ca2802f00140b3806b04fa08bc008803f046a108c643806717c601ec3a59107002e20948208c2c904b457c6434017800a01ac13e822f007e08d42118c8700ce2f8c00b8cf119522f7c60b924b0ec618646ae8d63104a35825f1d131000a002c6828be3085e30f69c784291a712f8e6928bd5086a34740408be2985b2ffc8e08cb082cf08d4008806b023a2462033c011000a01ac11a806700c2059c13e8c2d023e2462616c0051747002c5cdd38f190d18e631c852104520b4c6034167990e2fd4035800500ce2e6c13f83a700c20ec41718065007e002c008811f174632740b38c17086a303a0b3c235190e30b421a843718ae2f6466292f31a6a007c04f82c909c6059c61d874b19e930b65ef8c5f199a22a469c801f013e10cc0b38d4b0e9630b467a8c3c993b01840328067007e08d464e8bdf18be305c66688a921e532760338061193a4dfc49850bb981e315c5ec8cc51866007c04f82c92175327600b8c870cca189c323860d00c2019c01f8235193a300c5de8635003e01ec8c2882f0cae308c610c6130d5e308264ec067046a30cc3a59029223631b2619d1eb17852e8e1d3800500c20ec403382e3046a321c65d8c0719e22f3c674801f086a49640af8cf897370014030801100d608d4619811f17462e6a619cc8717eb11ac8634ba3874e001403083b100ce0b8c0af8c868ec3191c35246bb998a0b246074235990e08ec9298235173e1d84294800500ce01e611d9253046a1d842948005173e017c03c8261182e2fd435d8ba31ac52fd669284850fc2357203cd253046a2e7c11d87610a52001402f806319ca301c03c848519f21f8632490b28ec31d84678825b19391d861308253195108d611a8b868d771994929823b075a160c5cf864917ea49fc03c826104a6349460b8ca9008e04143138529000a2f7c005801f013e43e410f821d067a0a6435d91f5058a03843b087590d5a1d4e22590c680f3494c11d8d05189e3394678939304b618cc64e84130c4e14a43f0800500222f3c3a9800b003e01e49c8818b18652fd65fa826304c233825facbf519e142be5d88cba8a5300d42944ba387620e9c8fa92a9215d2e2e01d8ba28feb2e2c3fa8ba699331cc438b4b8b971633341208ca89717093c12d8c988feb2e3c1218b8a8a53189c15b821c846b468c63680590a5231c43fa8234a34714a463a824518e114a611d91a30a5242bc6485121822a0012294d1a30a5208ec5d69121011246d432d5121a24202528d1c529035e06ec11d805500b2016c5d6857d0b06146c1d883a70c362be43d582ed18ca31b46988c8b0392308c8cdc2d3090a2b6e56d89f68a5314a48cac00b224300ac00245ff839607342ff45298a5208ec8ca80590cbe44828cac23b012d44869b88cf1273232ea294d1210476189c10e82b704760ec41cf852901314486890811b000a016411d865f1759448611d80988f1b1864194878ca1e7007c8f5809f2177059c3a54bf38c522fca858c3b1073e073406580cf006a0aea84fc0330191427608d802b01293f460e581cd03f6019c00d4e97a2424402420c24100f51cd619d84ea8beb0b4c31c847f1081059e0f9875f205208a406f85f502ce1cd2748c5c103c132b62148cac9c37002c07d4d6d8c22093c32b4d5180be03ea687cce91a7e1484662470b8b3e1c2a684d01107c93416678842f19c9337e52a8a3901ba278a65acbe718b711fc23e8d2a987f1f441f04c318b3e1c225f3c5870afa15d42c18c0f183a11ec6054bc18a6e058c62d4bb588fa28ea253c427094d2eb66388c83049231b25d1c1cb23292e7e5cf8cbb04c233325cfc247049e33c25cdc1c911fe161c1d8857d074e15d42c182e9122e243406e8c07181e30749bf847b00ce302a5cbcc27170b4e1c1824b7d8852) (ReplayFast.packedGroup 6 0x41449b34bc78b260f0c2a585cf21264d8a5e1d0c7235e0ae25e0c3cb0b3e1dc442881d31c5240c25dfc597027a0f2c0e94bbd87aa053c36b8344976b0eec17f83e09737166499e43978b3a0e5a51ec5b30b9d27de2d789578b26173a49cd0db03bd248e1d28399057522a604f80250011229e2dd816303bd227e86a87209123149c821484b887e16542b5476387560e6c10682ba8e0b0b9417480a30e091d7e1df8fea8e9f167c0ea415b8d0a056a1cbc0b503a90d36178828507c20e5c1a682d48e8b00d415b822088e3118c23885888d77188c9cd4659808a447a31cc03b1d19182602b81290356060a2fac5f50c1209841278e468c13393c1238e4a8beb361c6c482491b15108e6c3823d1b09105e71f8e47048236221d3cbc301fe2fea0b3c3290415047e3128d7081bf4474114406780ba03ea00bc017170e019c06f80e180aa448206fc3a70762321c06f806701c20164171808500b608d408f8d2119da304c664891505922ed469a411f990e019c0b380e100b2021402b805b01fa24542be858301be146c1d383b105c608d464391af082e347408f8c5709de28f220bc03f046a321c212843118162f546608d25013e212c2fa8d2a82cf019c8ca80df046a072c0e68167003631c45fd83a703f64d9445382c918d9059e1d8857d074e160c0e4805b00b2015c042808305c6146c51c91290846313a033c0df046a321c1d8857d074e160c3af80050022016c02c805500ae0b8c28d806702ce18246788ce5189e33b420b84ef12ad182611a80df0ebe001400883a700b20ec402a82e302ce019c02d857d0b06015c28d8c87039222a420b84231226021c916442398960b245fb4417922a047c21384311a41059e02d857d0b06015c28d81c91262243449c8903010e2f0447640678ebe001402d857d0b06037c02b851b074e01641d8805505c6004411a8c871096019c9bf816704ea2432033c3a700b20ec402a82e300b6339465d8bef00cd059e002805b00aa0e9c02c83b105c600449bf8423126224e449a840f113d037e0b380df00b6182219fc093012a06ec13d40df802e2e1c64380e1067e465406f8235190e0e7c1d6805900aa105c31c8cc11a3a302c88d82c902121e543d783050c4a461c88791af0532227c271821d044209c41a2463980aa2fec11a80df067e105c1d38059076201541718057007e321c0e486590c7246bc008465987f208d46438427198a315c312910f235e07cc88d84e317b21e4c89f8c3a8c73337c042861ba06a24c220bc3a700b20ec402a82e3039233946748c07084e11f466f8ad51412021406b8952867f245464340df81be320a08fc6bb19d1037e643861b25f6321c30d90fb190e186c00b823507620e9c17280df023e059c02a937f0ebe105c19f842380220ec41cf891d121a09d415c441780220e7c1d382990cbe021413b8922867f021432f4167802e2e1a08fcc8701c346bc00240df87620e9c1728b9319ca32ec5f78067000a00ac8da865880cf33940298cf90392015402b8c070c72313c24282d30f3227dc51d87df010e105c0b1899c802f321c00b8bcb190e005c4258c87177a037c070833f00ce31c40b382cb023d019e660842900cd0cfe9c78744823f321c5de80df01c2059c1d883a705ca31c400b806b046a0cfc8d791c9000a004401f8423023e01743b18799230a1d3c00f8021177d1d8e2908d0f085233023a7c74f085230dc67a8c528e9f224462b4423839203dc49a8cb517ce121468e433f990e2ef49c741679a5610a49c78d3e81c3321c5cd801681bf321c5de938f01be005c8d88c8681bf037c6388bbd190e005c30d8235000a00440b380e1080d059e01f8d1d1fa2019403090ba81c3112c00b91c7000a00fc00880df18e2005c11a8c8717aa212c00f807b0e961d3c81487f7007e34ac29084a51982017c65a40df977a005c0e580df003e00840708423177e47249308bdd17a61d8c0ac833f02cd1d8e00b80e101be007c0108bbf23922f74211926117a613a40b3c6f517d5038606f802318d2321c5de81cd02cd037e5de8c87271e037c5f18047081a31c45de8017046a321c5e38bdf17fe1d8c03d874b220e03845f38cb5238234fa070c047046a01ec64381cd179e0a640704bff83f6072c0e6870497bf09a42944bc7808e0ec41d381c905ca2f1c07b80fd00f61d2c8148bde978f2fbc20687630fb62f9c65a8bc719891d8e088876281bf005c31e80de97df18dc31d8cd297c7321c00b884b008e08d4008807b0e9640a4638861b17c64bec20690af26fe4a5a5f1c047002201ec3a59029000a017c5efcc8b0a4231b25e7c74d0e96431488384130be218dc8808cb0915711ec4554bcb8c8646725e3c0450446041403d874b2052441c2908d0f243634aa5dec00b176300dc0024ba3828204f44774b9b8c8246724eec1f9006a006a412c47d0fb52036082807a8ec704146074017802e1d7e8d78c868e1f00dc068458780161c3a0b3c475056e0342070c47501a1019e9c78cc4802f005c033800507620e9c02f82e5001601ac64381c901ee4e3c0924067800a2e8c033801702ce161c643866522be1a8c6988005002e017402f803f002203822c3c00501d200444ac4167995a34e42178d1c81c308d45f7801f1ac618bc217904100f61d2c8c29107105e195c3098c650c5e203c65b8cdb1aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x47ec8ca4dbfa7264a42198c3d3066249326d8cdb1048636fa9c9d37707d644c47725391881649dc01b82b8a6ef41c49bb538d851a190c9c68d44a52f0f4c10a9296a71b0f4c8868af9042e0aea9bbca7122620db4769524b816a0742898c2f715d5347689893771a3a0f641ee8f49940a3d246104e8180de05841b58e812496367a895c76f201e44aa9c5c3cb072d34768988d1d16714e2606d8b2aa70f0f2c81c4d1da6ee0f6c991838106fe26149c282f7270e4c9468e5387a6460e041bf937707b6261469a938593f21e0c4cf5377a2624ddc59c512b99922caa6dece0104aa36f2894cd9d1712369c81d82550662366272ec3d326e239727cac3cb225139769ca809093cf39747ca81051c0526164f3878313090d461e5912a85bb0d4416e524d85660eda8cad38506fe0e04926805d23294e161c0837f270a49365758d3526ce261492689e6a70b03f40be801901e246565758d3526ce4654716538383d6017480a5381909e4dfe8039308a6f73b0c71682d31dbd4dde1e993738e520fca9b8c02b01212e669b58b9904be2ea29b5cb9519c6098c6795369a1de453c15f536785ee29c29b2c2230466337c32182631db54d3601580929a0b47ec8f28057001a003c6828182a68701bc1b58d9ea633015498c8090a67318fc3735305879640e43bc9304a63f015404a9319801a03c297ac4c50b1145de2dd930902da45da964d2c9049a092c6d352c99d92098c6cd52a98d3a2daa682c5c71a0947ee0f3805523f5492e1e980570122085492552a780ae060a950c36f13614a5e01582b8a5230f4c1f9528987b60fba900c2e924020b8a943c059235549fe5108c2101b22db293cc28104f601648a54e8f80b23a3a93ac37b1da544c61ef9130a08745f48f2452d8a5a410a939c16106a9439e2e090e6a4b7166c2278708a4b347d490a823100c6147a898d11d1aee32b465a8b7b051a412c33783bf2261495e1b383e4a49b058473f524b805a0d02919c3bd07cd48b61d58348a43b0efc383521b93de348453f50bba176331490650bba41a42ec6bb8cad196a0a343378685077a412c5af80af072e16743ba87ed08af115c5b5520d8e623b92167c2cf0e3d47de8af81d495bb16f456e51f182ea07028f5c14f068d479e10682bca17742ec1de836907ca1f3c80387210b7a2db28edc49516d5076e06b81daa3a7391c5cd51d187aa40828e1ce47072d47060598e08a3731cc477a51b5957a2e6c5b951b196da1f3c8078cc8a34b0ef41cb51a38b32075285dc70321760e0c3968cad1dc919ce2de8672a33b4b945325195947e035c4f3516380aa01740df515f8abe1c8289fccc9155915a63b882ff0ad13576100834683ff07fc6ae50b7a03642dc748512b8b3e44aa898c59f015e44ae38490790e9d44a642887710b3e1d3c38480af224319bc920511f87460d0288ec72f1dc9076e80787a503b61f0a88dcc2d142943ce97589ee9a43170469050eda5e2213a875c1732419436e02a8094a1771c0c39683691de915a63e883e689f740fc207856909f542be63489eea08331a453f503f8932103c2444e4f8f761e9411283651c9d40d60e381c100ae02521cac30b0f850b3e1ca82cf06a5409642887089fa3072c189903a9f3b167c1e58ef103a50d6616a839506b135b60778d6c9edb08540a583469d4f3db4753834f1f393d7e362854525913d2606c8b2a9de341e48184e8d8f461dd2727ce27072a0b52725d01501463412723d05107cd38fe1bd8e299a12229a6c5cbe7068d36261bc837b130936169b081ea9aef0be45754d7187560e741a14d6d81da006a6b1c145003535861b389949abb0c4c00d41db85aa0d440ed4d558fa21dc46344d4585ca35141744d4b85f20bfc53f4d4580be46aa69fd05107d1322e17f8c8a9a732b4452782f71c5a293c56893251a6b089417b8ec29a6343b47048ed7020638b2695c10d1c11349618a83b69a43035c0f04b59872e2d62375c5fd0bf21baa160c2c1069132ee1e98cba9a3b38b468ccd1915ba03644fc4a61872e298268cc0d701b62852687cd0921cd34160f5901500ba03d267fc037081533e618082f9147d33d62578f0e99d308947af4ce5844a337e6ce8ec319b701641184cd3851a0f4c00b903f057133361ca82d6999303642df81e0998b0bfc55e4cc1842a0af265dc2bb196f0cc41db4cb587a60be46568aeb196308346324cad860229c2654c37b1de9115e24a8456994f1f5c1f24ca38ee20e5a64ec36907c9322e1df90e110b61f5c1f34c8782da16ec0ef476387a608343b1834898d3167c99e42c187560b02632c28d0575317e129924a98b700a49434bdd8b562f7262bc247194d129e08484a698a718d46b642eb8ac60baa627c5b12685312e216938a988f09549484c3d8b4a4bd261dc42723ed30de319924c912316bc44841678c32059a480c2f9120130ce0749338985b16f49a64c23804233d2610c5c1204930761e192a6982f0f4c7784c13886e43aa607c25b2081302e0258f4897ab0f1c5ea474f87961d3a603c05b2139300e029929697ff06b498c4bf78492446a5f7c3db10992fae2428637059a198c34f47458c4e1d1231cc6290c712f9e01e921c97c70f4498f4bdf807a458a5eec6fd08d61174895909697b30f6c9a74bd58b3a4d9a5e9c59d23e24d9a5e7c5c50aaa17a25e5c59d07ca) (ReplayFast.packedGroup 6 0x403680d85c120191e7e1a0879f043941064ca878313dd40ee66f806305c53a36349935c9c8f46746bbd0af18d1358625d81829a4b1bfc6924d39806600d41a34d059a3229ca672ca7105fa2af266fc2e9046e0b8a5acc0fd0f4637047044ae38b4e432a4cfcda71b36090c6cc434d801603d20edc34d0e620cc40ed8ae31dc90d3619881db15c603f41c0837f069a0fac4cf806b19be341453882252709267e538929123c90d360ed837f07020d341ea83310fb20d6c4cf83f307b646d21a6c33103b62b8c1a683cd22390d3619881db15c60d3488e4395872a27623d1d3710056004c0644765932a01bc519434d869a0f6c9b9434d8662076c571834d16b233943d1876499cb2b4416c8a0496b3076c85d83831a710d3619881db15c60e041bf938514e20d340378ce495c732d41bf82d4933f29fc4cf8a3f15c601bc09e8b9b257a2d626aec6af20fe1b6a6a5c80909e133e626185889953358454c48e987760f9a45cc77f03471db40d147a59de62f6437447a387760f9c3e7900f0f4635dc88d47a393f2439c4cf479f868218ac1a242d59a960b54568476595322afc1df83e72022486a39bc8670e490e560378a72869b25e416cc0d71841044e474811285ab0be41798a9883b70b541ea81db06622bac77891e7078e02cc16c431190ce402445342d583b60cc41ca8dc10622352c1a68331157e0a1416a87a5252e2db21cac59f06220d347fc8311069a0cc46a583bd07ce33e43e7434d8662352c1de8aed1c8e4102188c33106360c4459d8ad115320f2c059834d18d10c460ed8331079a2bac7788311157e37041e382d9850a0b641ca82d486232bac1e681db0622479a34dc05d02f90b561e3876f0f3e073c16a82ac85b30f1c1a18345040204d416c469786fa01bc0d442cfa00e1eec16787c286230a1405983c706623bc4634876f0eea1e8c1568201072a0d0a16cce8d039d0b5609a8d5c8417171c0f741db85aa1b5c0ed833106360b6418886970e6e1a6c05983c713622cc41058d888e6f0b6406d8b2b0d3702cc1b4903a8d2f02cc1e386d7063642ec5988b9b069b4e24105431186622a6455a90bb077a352c4ca83e720a2362216ccad114fe2b8c1de8d4b23a50b560ed93050d7a0cc49979147245a02cc1e3831b041631a44ec8b3b05631cb4654420b850a0bcc3b787750ee23fdc3d287c30eca1e8c3e882d905aa07dc08982b1055a1a6c34b82410c2e008c105878706220d3445c8736a45b0cc435e81db228e4cbc06d922ca65f2a6455f83bd1a960f9c983d03720614c1619890bb16762a64634876f0f4a2a6456882f3050a4b26595929781b64cba269c599027a1514269524d827a4c12916cd1916d947ee32586e699f3401c3398aac83b70f3494481db19f21b5c19891b5943e35dc3b791b499f3479c36b8ae317361dbc8078cf913f1479e1988abca1e7193437341db879a4a240ed50af9fee219a778c2f3157934667788c6883b7479c35e83311a3243cc8fd90af07920a1417981db109e4c1a8fdcc2114413a3674682aca1e7486c804886721e5479e35e8331228d46561ed9000a28f2bb47789040a15f3bc48574dc181662afa6d7cdc11b5e09646e44ec5816627ba740c76f1aef403c6904d1da592367c762824f1dd933e668c8e90996b32d417982f7146532d651f82fd14fd2d664cf8ae30a8a06a23b1c67316d513462b287fb09a1115e261851a8663347419891291a3a35dc3b1866f19f20f4c146820d057202bc8a38cb520b23a045ac87750fda2d7c2ce84569aef34741989129228e34746bb83bd196a41647409194a2531cc43ec476381fa33e465a8d1d20b208341e987632252479a65acd1d196a1a1436b83311d022ce41b491faa0770ef41f287cf0fa2401c3b891f6996b34741e9903b196947ee1de8b59234741441f24cb5a28e32d468e86d71d020ef48cace4716b1451e1988b38a25300cc8a3503b82b60cc43984939896e16ec49c4f5d8e62425a7a2d2bd035136262cc8d889e6b0ef48d14b59877a40ec2cc8b58995b32b459c4cf99d0233e4198838c9a732b449c48d389b6336c47a28f5d1ba536c66d8824f04b63cd26c8c5bd1b2140ee1de8b5903a60e5c09e89be9cbb16641de8d89827a074a69ac673165533e607e8cf91a6a3a0472e8331207636246568ed2a077293c9a189b09cbb0a3472e902180aa01641714e81866242ec59c4d3599f20e8c1ee8d351d023624769830113093a0619880fd149e26c47408a049a6b33e41ee83a3066234741e990bb177a293c5988a050b3234d482c8345164604d405a81d11b7f4bc43b74d358da20db47698ef30dce18fc3268eed04923b1219ac3ab066a0aea67cc33119f23b4c69a90bb1b1134d667c8a4f15a24d9469a4cf999f2293c17b8ad086630f4c68e833106fe0fbc1bf83d307460e94810809a866329c468e93771b7e0f641468cbb0cf61a0433786fd046a40ec19883152252443487c9104a25334749bb8dbf07b20a3465d866f046a1bf4669838101fa0b942f7938d00be4dc4926912899771bf41e98cbb057615d419e871a9b7f29c49bb8381252244c49bb8dbf18e24e4c1c08d1d0dfa0f4c8f291fb232a1c34198802d245a4a5a948d1310446337c926c06f13ad47ee9bb913127260e048f29195042a00ac15e51e59b3a34d4037899ea32b4ddc1c080fd23ca)) (q (ReplayFast.packedGroup 6 0x19cc428905516d926c60ed8af516760f0c82a859f1aaa213c42c8b31200e3fdc98483972072307459a8b23026a26c425d85510b4e13ac8ac91729aab3c9483c82d0864f0f2c1934ca786e2468c60e432790c221a41938ca6955b1a9c7c947a58f4a2c523a0ca7103b61d0458a448b887e12542454741855a0f3c6168aad06c61d0407e86a7130a12bc6628f0a8e830ab482c86bd07862bac4eb8b6b0e8219ca3a4c1410e91341610780c7057933169548aea996b055c09e8e66955b1ca45564c2d87b6416a5dac165027d2afe2cf92ab13912ae609d9038955b0ab4552c3db079e0fca54cc59f255528fe9bf87ce855b2af41568731147d29fe3548b0a94cb0e248dc4a3f855a33147724a3386e628123d2cb3906e2275a18fc363061a17049758c21263a218c06a82830f7e4b1417142ad94e20c7c15681db162a0f4499480b3078e1e944eb813b06ee073c3b787730f6e0c3455c47a587b202cc1e883ef07a21bf407e83851c121e94732813b13ad1e9e37486508d830e5c0e7813b137d0ab655e82ad1de22baa156c1db162a0ab457543958d821b242fb42d58c821832156c28505aa0ab43be8d21143d0b560ed839505aa1e9c5468a7f15320f0c55689ef185a0f824f7c7cf13a3401c33947a7872a1e9c56881db158e0dcc5da87cf0fa2401c3b8915f26791e9e3d381db13a11e9e1ca82d50f4e0a1415687d1078e27ba3d3c39505aa0a1415687a7259127be1b983e0855b02cc1564395872a2af239fc5a90dc10e560ed80b3072a292451f8cb5050a0ab43d38a64872b0c7c57580b303b61cfc1c28b15050a0f1c1ca473f87a24a221cac9d702760c3455242ad878e1dc43d082ad0e790c7e1ca873f24fd0ab60e7831f05591cfe39f839513de076c54690730efa44fa39fc39518d2404482043958e7e28cc1ca8abe8347068c3b94a338e7e076c1e58a3315ea2a3417f8d54985b0dcc54c4a3387963b144ecd0730fa220561b983e48f4b205484f432787960c9a39fca3303b60f6c39f8dc1162e0f0c18683630f4a0e144ec813b039e1dbc80387bb059e1f0c38f835315da0a0c34992cc8f4b2c5c1b187a5162e0c341e18abf13b230b409d81cf0ede1dcc3e187b7263530b658b89d906c23b4a55cc32b05361f0a552c777039d27466168b0a932b00cc8ae473f93a2076c54686c706c626545ec8ab9262a14d4552413fa2924c2209cc139027e1cfa4e8c1db1c8e2744585499583b62a344ca83c31cfe04ec18686c70e9128ce6828a3294cb4a5c53250b78c4e42da88dc28d20d20aec865c0352177188410f50b7805e087a830d05513fd41263a791a11d21410e1468e8d10c21df485b504183b62a344ff8c690ede403c6648b0aa04f4e0482a50118ef2216c82a43278ee2214481c8327206139fe2cf8e7e9a0b29cc0ed8a490d8e3412792c3c30b3205040e94ec59c8e2a62746c3cb0b3e1dc442890488e830c3443088630f6a1efc3a0832f06aa063c37c4e7f983a31a44ca4e478d8e3462705c5f90db935de1e5859f20c123562cf88d525d534e68a182b8965704bc18c4a698ee2074a3f2c03d245d1d263a4832e8f470afc15d8331806a4912158d367226228fa0edc2b103b60cc4982837f19ca38240598abc83b7076c158c331198a48320edc1db01fa0cc4982837f19ca1e8a0edc1db05621f941ee83d506624d3c1c093290dd22cac7798a6915792cae36b814f165610ea534cd3910c21dc45cd836d14d134e61b6919c9953041c6ce4b59a5e21f3a3d1c7a3245a367250ad2eb14292d2600581548fcb1f9450f4b2b8a520d1a4dcc2e905ca017c8a04985a3b62d7a3f2d02716d51d962e081de88770f5436b85a90e350ac6198843b157e0ac41cac9b916750ac621d82b106620e041bf911b072a2d646ce443b8eca10ec3968ee505fe2d223b2c43b06620ac41ad91e688771d9421d82b106fe0e0419880fd1c8e1f9403789848fcb35dc90d476588760ac41bf90ca88770ac41bf8381066203f43b2843b0132367221dc33105622ab497288630fca21843b8837f07021d9451989950e9e043c55286550a9a10ea158c2b1260a2cec85d89d906622afc17f927485634c1473f833119524c14895930503b60ac41ee833101fa3b4c17f8b2b0b7a02cc6348d191c161dbc35e8d39200e03248ae8e8d0e4532a665491e69cff4c1419890bb15322d2659589d198d23c943b742b18562274459d90bb13b228841988abf05fe0eec1bd91b107c11e7e3cf802f068127461588a2106624c141c0837f13b229cc88d8e7e93730bfc88e4985930a36724bcc9790a9a15145a4497993a215044dc42b1856225e41989041223a474c17f8783140935566aa83e692f342ec8088a04856325e415849858f4647024bcc38106fe26141989147208203f499789791d8a01bc70487a31b3939fe07e816100de39fc8218d9ca2570da49505011866244ac54c42b1a57a4c148088a05056225e2808d2bd260a0cc4808932fa5e21dbc6345011953232a44ca83bf07ca4044873530583b644de1e69136a57b0cc495e900103b60cc41ec92bda1762a64502912ba25631a2948c67516bd48b64eb806f14e1486e97289c8998b331459c51e795322ab41df91e58b7a41aa8e9c9b105fe26528dac69301aa0b9a8a3c98505fa410288dcabf05fa29ca865c2fd1c8d07f60fe81fb05c9) (q (ReplayFast.packedGroup 6 0x98c1268dae849736cc1278f36847f092c695823f04ae36ba695cf6304823772125cf4b1e7a092c6dc49818a96151c4c04ce58c521b6a666c3d3006e00ec1604cad995a38340858da2995b043c0888d7c98630eac1ce834898270e0c60b4a379dae34ac6ce4a298c061312488c313028a04ca485c90b1221255602d8122925f0b341648eca924314f42a38954922324bc4908911145124be53c8a3705fa24ba585c2cd05923dc2485cb0b12152db61698f8c96cf180c2fc86da96ab1d7c1df9052967716d42e8877b03c127861b689e0966b3ddc7b082cb1f3d244617782f312212c5e3e685d29217242c48e82fb12192c2e17f82f90602289257ac53f12a9242e17882f51215248617b82ef12412bb600a800b02b1238e5ea905111d10b5e177828505ad19f61e5877110a21d3c61880af0cf91ae636586b88f7b0c3447187bc95bb14e40b188b9114d2afe2ce8c1c94ff0c3447141a786de069a539c659225e304a315c62b0db91e2603e8789220129861bf83189443288434d4a4f9c12367407f8e2c869b00341a64a49835e07aa519c00d001603ca510c019002a03c250ac319076d1ade09786b70631122e2de80db09152816112836d199a389a1e2c3c524451d8e1f187630f9d208641093088df74bb437d49c982da04fa444c17700aa07123d2c35f11111cfe2e38d8481df076c0778b1485630f3c1ec904281df2724077815b01fa1e92077c0ef056232b459c873f16f50ac64e480ef1dca3aac158431f87860c7a3b1d0070ec5279e1218dec93b329c41018abc939303bc6728ee4937f080c75740ef847603ba384c3bf0e110f161e28ad0930b37446e9842b1b991ad632586b48f77439c3bf87bf0f75238e14283c10e791eee186836124e5122e34e848a86230c4498443218d4e1942157c7a10e7a0c8415747b996f64a4455e415b87ae056a3dbc2650571159e10785668f4b12bc4c28f0e8e930f5c1db473fa0e61f441b983e88d730f0c3a48f248d07006400a80f48cfb19bc15e4567818e0ae216cce8d0fa10ab635c84c3063103be16c80ef0ace076c52483c3055a0a343368a610ede401c8ce466d87ae1a143d190588acf03bc53981db14920f0c2b389d9149d159e15689b105b103be16c82ad03b6159c077866d0cfa3d2434189ff0d830ef4359468387720f943e787d10ee2401c80783970d06332450a468387ae0a34506868520b2319436082be8cdb159c07781db0cda19f43418b1715ea0f2c359468383b619f4336868307721ace5ac83e48d07235459d467d86c60da457a466d93fe28145198a2107860f9481b9060842312c478740ef8ace0b6415680ef07ae1cbc1ee81db042219b41c4421185b2159c15680ef07ae1cbc1ee81db042219b679982b5a69e1ba2108c7a51de903be15682d9051a03bc83483dd0392159c39882b50dfa1a1433d83b70f6e0a3415c820f03f20f740e480fd1ada12bc4c2873f025e3e24712821102163a9c1388df2856b0ab416c828d01de41a41ee87b9055a0b642b38731051a03bc15c820f03f20f740e48d6d0e7e08443dd9082842308440fc80fd04ce19b425789851f1238940858df281df072416c83dd055a0a3407786fd076e159c0ed873102b61acc33d87b701fa00dc8a140ef8ace0b641ee82ad051a03bc63287b918ca076c0e483dd0e5a238c14682b50d06031c33e8d6d0e7e19b430690830c8a3cca077c2ad05b2159c39683dd051a03bc85182e304ce41f446289e681df0ab410782d901fa07241ee88e3051a03bc6b690830e7e1eee46285670e5a3cca3dbd0a30f6e0b8a3dcd0a305c619943dbc22d0d4103be07780ed07ba07241468211041e032c00d873f0cd91ece7728e3b020a36b215ac3dd039203f48a184af130a003c1078d49056a3192336c28d045a0b84306867d0cd91cfe37f8317076d1c7e00c800f0195159e16c82ad0ace0f3c96983d903b61ca458a83c30e7e0c7c1e18a0d061a0d8c1cb876f200e1eec38f83530d26088c841473f8d0a41648348c650d831af4057820107860c341b1832d0f661ee48038ff723ed159e0ed8b1503b60ab416c8a7f079e07241ec828d0dfa0edc55f830b26520f0c1b18567072e1b044df80af0276307415c855f04021c84842832a8acf076c15682d914fe0f3c0e483d9051a1bf41db8abf06161dcc3db87750fda1dbc80383cf26520d8c1e1898525ca2d544e480b50276159c195866f040231922b3cb550b3a159a359cc650e2a425c10886b30e7d2afe1e781c907b20a3437e83b706161a1482c906918ca1af40578201162a0f3c99483c3157e1ecc3dc90071fee073c09d921a957f0f0c1ec908906592ae62dc85bd16cd29fe0ed8a7f162e0f3c6bb900725ca2c2a53fc3cf265229fc1e18b7b1572275a53fc3cf26521dbc80392e5157e2db24d8c7291d551d061dc881485b32bac16c8741143d1f2e2dc87248e831d0415689b103b61f2c56e8ac705f229fa56ec3b915da0d741f287cf200e2b743904aed87720be41f387cf07720dcc568c30d059d1f2e1eb81db15a22bd41e1830d06c60b3c3b787b3072e2c8c34290590d7a0cb410082bb05061f2c69a49b18e82076c4d88b3515da2b1a59ac74113620be40ed8b3514ff0da453f4b358e822cd44d84e4785f23b926e0c2f9077a470a576caed077a276259ac2f9077a0f9c3e887cf200e) (ReplayFast.packedGroup 6 0x19bc3514c638de633641a78c62a4471bcc69751938a3a3d3a304c609218618248508d570c1209c4850924b0a2d18261338271082a145c11d860918cf488c63c4609805e182493790ff0a16138c91e4609805e319c304919321fe48f601783b307420ebc3168407230e0d1411080c5057e245469984271a8d464e63c842b1aad319e6339193244710ac64051939a0e1bdc6914c6798f21bfc21386e5005e43fc07e81b107420ebc2fc86450ab6156463391932502331c6a0918709c62a8c1a282990441464e01790ff0952431a633cceb0952101a351d213057d145e13a8c84882b09d420a86a30a2e349a351c41504ea08ec911902904ce333c679910700a6300c8998521058a324c27691931abd145e13a923d082b488c883902904e2099c11d870124ea1054944863517ee1a8c28b86ff0af616045fc8c671a2a315428d80530dde14843228c609a2b192c1a546a38d46319c2108c5500a6300c8998521058a13b48c98c608d4718d43808517809e0d3c11485211a2a346c16286a2882b10543179272882b099c138922324ea1bfc92392891926105432585170ddd1056883823b2052148411482c50dd21c04276841525214a261338c6ea48f491c8509288a5231a8c696528984ce4a22923c267248e33740298d32a51331e40298c6ea503331c0298d1ea48f09c4923527f8e0244d2923cd1b248e1bdc6ab5275997a338c1a78c511a021bdc677850b0dd1488e1388275244633cc67186f319fa1bdc8c38ceea44709d4133823b04e220a49118c84a4e71c0437f81f90c5a183291ec7010b0a0ed42bd857303f218b435a8d64a4471c042c283b50af615cc0fc92230c5a1ad491e5223a4461c0437f81f90c5a1834322923da47a492e37b8d1aa47b346c3798d57230e35e2911c3b307520b949118d070de61bdc69791871a45488e9118d150de635bc8c386f71aa5488e31986570c26488c1658ad69a27344c48a8d0aa45b353c48a8d36a44732fc66c86f7230e332a89fc3d1227d486e02c826b01294836124805301bd47de1539100a3cf012c12482c901bd478e02c802f04ce02528f0c6292025037e31a80de9d5b267c12d824f1d591cde2e090e50d3a402439b41a3827a068c6c451db8b224d628ddc53d0b1a28f21fbc3f72061440e2e283db03d51e2615382530f110cc619e8330805b015c01691ba8a27144c14546ad98161ab43ad879480ef440c03b4a27854e289a3c8c7910605474e02a8092a387007c12391e29083008c42051c1808a091c03d51338c7644ca833c52713ed3d862dc90671ec146e61b28367130d27664ec8b14a363170c73d51a1a2be46764ac849d12b9457e25184a1167d14ee4e989d70a7626ea44fc5b3113d2d2600a8b48a293452452e515d818a0af28a4c98700e224622e6d0930b991cfe1ed873ea28f05844e7513f8e4e1c5a809c5a10a9e404a160c3d3041a0b02898c6250d0e1c048f0511da342077a873c30d1769435e1c09322908f211c90e50af8b921cc284fc641083542262e9845b10291b4e33f86d30e3542162e490798e62056a821c5af0a62173a7adc3c303a508ce11982310bf24a0279bc2190436002c2fc91aa9d8b167492544a7809a129a30ed28d0c39312e0118c4a953b0ef454e4ab98b662ae25e7c5a1179d059e01481669caf0f0c9b147058762005c337839f057d028602980a083fb07f4382485d8b722172726c3bd208539267628f3696db16cc86b85ce96172c2c7248e5705963932585cb0b16da3d6a839c3c90e0d41961e381d4a0c342bc7f94a9d878e2a72812c3bf2049416e009800b01a1410e8d181d49c1b051470650418c52102a81cc4e106893d2e06b93409c0b41e487040c98026002c0644d839a56174265bc64f0c19293e5278cb71b06042c7024cff88ea33fa57acf4b15e932a690b851889bf32a426f8d83022238c27b5c25b04823daa7a1cf071dae09846d14ccd999a10126e3cf431bea09246e3503787aa1c6a44fc89f0ba140461d1839906853f1e2d990de9f5304b40aa4f9f85ea20827c9cdb1049633cc5ca824f19792e665cc936a815302a41db4a9d87962a727c4c5471f11389625f8e249f1b12fc0c34f898a9623ca7bbcd9d1db6093c7614bcb878e2f2a57acaf511e52e665cc825d04c234427b8c6e70a453dbe0578f63877a07527b0c3bf07cd3d2e2a4853b11f138362618e0c9e93431c201873b0c520d1a7a1c24704c23dba79ec61f08113cee1bf872c999b00f4666433587a60cd25e9c3c705f62f4a656c3d526b61c6a51bccad146d3cde7a18f5b04823742778c313075e0c5497a4ec59d8a371c11e8db69d8b094c1238f3a9d4f13ac36c84069cff0ef41f24e6782ba273a3a3c5b50e8e077258dc54716353906061801a9c4b0c4c7204e0d862648f26eec1810265137e65481050212368a078c00d001603c226bc4df09ad358e0198d629b671dc45ea4daf9f523f1c2178dea9b0b0f4c8324d7d8c4a100a67fc62519fd35de1d18399069135260168d63012d27861b489e0996f04140808d7c820700142c440ff996e040c07f8e0c866f152c19b40ff81fe368a081c103020e35f269ac05b005e0252695c77b03bd32de7188e05021a360a654ce2d19523b5a4e7c5b5267e077a19bc5310a7a273a131c02f21b5092e19b8cb6847f08fc131824b0486096c6d74263847e)))) (q (q (ReplayFast.packedGroup 6 0x2b6e2bd83a907660b8c35381ef0b022b6c6798c09197a33ec31f852323352b6e3538adb198e301466a847d059a2b7a56dc57b0d4e0ea40f78adb1822307c62ec2cb08f62b7a56dc6a70af616041648c551abe350431f847d0a462b6a62ac2c9090a2b7a025c42719d63044663804b1a81242e04083b30742242c04c811b19fa2f9a485cc070e021bfc0fc890b0d46349c310860d188b18fc69946a39776015c6038c5500b2330c1a78d0703761a8a485cbbb00ae0164485842b18c20d6c691834f07420ebc6228c5c9a470e841d78c45199531861d083af0d4606ec622c1b70e6b461c1a246a3980e15cc2c086a324de0fd439a490b97760ea402a857b00ae016460383b30b020b8c4858c850c7e18f42918c44984b309466e919b1ae531161d4857b03de31bc5fe8c8d23363112485c3a907662eec02a805905c6020c04087010dfe07e43068621042e33cc800890a977702040178095012e0ecc2c283a1075e348c6a48c6117761f926a4d09d023202b2691c081005e025c1d983a1075e16040fc801b1af2318484e8f3b1a9204cc0d7879f19fb245415f4c61810200bc04a8c070b0a15cc5f390c7018a11dc32f866f18c2336468f842b1a75336621884251a4d31866918d4d084e48b2603ccfd18c20204017805b012e34d41d9858503f233646038119015a006c79d8e0d1e9d3cee04083b30742086410f8627057d35e68c191cd0265336667e8c610e8a0204017805b012e0b5420687010b0a0ed41d0857b075215cc1d7858103f22f9c31687e524e6443c36d86b50c8e053c8418bbb09d60fd47cd843119de33646658d791af70b2c5204bbba30e2eea6bcc24d049233ac6718431037633ba67eccfd1a370b540fc862d0db6333c0408be719e6091c6bd4cfd886a15ec0fc85730e0216141da862d0d6a32de0408be71a06351a630c1f90c5a15ec2b987010b0a0ed4629c6b5176d31060408d0317cd012e124804b15452eee8e681bb06892e0e1668a808e8b321416ac1f90c420b52372c64d1a651b6e38086ff196d18ae324870108fa1aac1708b82882b49bc271903881031054040826924e618263268d64882b0204939864d082a1bcc37b8d570db635e220ac08124e619341328d1a83e71bfc0f9433b8af607e431685730e0216141da86b519b902060408c6e84271bfc8fd4081842620a481484150c1202045ca923d047631045d986f1176e2e9437f9171118a2e7491a8bae842710543048081247a18d411d87010b0a0ed42bd85730dfa07e43168c411766184c3788657176e2e945dd86b5222e2e842f18f3b244507ce32585070dc9020691e81f3008a182411d92731882020419d8cfc8103182491e82130f324614814882903e610bc62087df226613b402291c318a648f411d862b24e6103491e860904e608ec10692890dd2184c3288c371e4e02046a3462ba44618ac61b861317da1d146b5462b9a7a1d145ed41f3842640a4414923d0c6a182411d86ff0dfa07cc630862b21fb18b43808585076a15ec2b981f90642184c69786b51af1318637f86fd0c562fd431683b3074215cc2c0926f242613ac15f924683e7084c81488290f3246143c9923d0c6a18241ad823b03f21494620803d0c5a49cc6308321271e4a4494081f321fa191469941f38c6a07cc1d983a90dfa0b9494b82cb0cc622c457788230d7e4c52940c7010b0a0ed42bd85731a521ad47934c61808a18443098c6119fa35ac21a91c3235e2fb2190c321086a195a190c7010b0a0ed42bd85731a3e1ad46a34213808a48f411d8321086a10bc9408213254135be6758bf70a4235ba950c0450dfe07e49488521252e43f44628d32a52f1c042c283b50af615cc69686b51ae54a463808585076a15ec2b98ce70d6a3402940d281244633aa940cbf70a4235bc911cd0317bd35be6a08d1f251a3042681c03d07660e849114c618c22184c6b58bf51a85310637f86fd0c550c861908c7286771bf430986f11a0233bc3228d0319f61ca461d85e319d50c86022923d0c6a182411d852106424a046a0811118c20cf419d8d6f1882184c01091dd8cae47748e04c61808a14845fb8c1f0c5a1c042c283b50af615cc0fc8d730d6a34b48cc91c300fe2fa43a28d6918a620a4883913302ca318402e9290a3331d2c883919922654a460228745014635a48668c53025220bc6209185004201ea944c62d0e021bf419e820d1ad62fb423a868ea5034a0491e52759c9628da315c33d0c550c8611d923d008a1484190882f230a470c93a928192ce196293ac62d24262fa2190c23b008a1484939803d247a18241398c53064219149c78d688643314c022852124e649d43238320a4eb2fd46b44321a4e619641628320a48f0cec5ef50fd8e020ecc1d48647251a43f291ec60904e63212911d28b271e0afa6bdc29924e618b40228cf30c8e357c6bd8be1242634ec0888aa29af749cc3238d5f05320114679810b1545354e37f86e685ab1c0437f82d48db718b437f86fd0db5344e3228bae9a1b138493746db89c21b6a66ccd231aa6191c9394609882a09fc2108d7b07420ea428bc6fd07de1caa210c6ff267110561338271082a145c3048c93258210842bd858118c7146c37446a39a1a10ac6834421805e0e841d784210c5a49bc8c384e3068a088435192231a0d1a8e8c383b30742109c6318d131a16) (ReplayFast.packedGroup 6 0x443c00f410d8492097c65f40918e8a49cc040804b012204346228d26821b197c6888cf3021a1824667410d848a1e6c6b286451abd024693790c7003e1d14040862d007a0ecc1d4858107ea2eec8ec81bb012e015402c82e318c2197c6678cf31a4e306462a8d5e803f0244316808104c6007c5dd82d5021a346c939862f009602046948d27187214a431e864300422f5c6738d2d213a330a086c2d5010218b400f8bbb0fca0cf41318091091e49cc3178be70532012c38086ff03f20bb46948d2f187214a4309802117ae04346738261222e0c84661882d21f21ebc696830526de0b149928c0c85db07e431686db067649cc04087e505aa07e431686db0ca63e4c086857b0ae61c042c283b50d6a007c19e82630122123c317804b008a0bb403d9185105e43f216ac0810fca007c19e8263173a2ecc16a8ba51751007e131862d0e0216141da857b0ae607e400f8c531739007e1319273003e193c372401f821a098c0408be7053249cc00f8d1b1a4e339c6838cc30c7a09740228aa31a59007e0868263012249cc317804b0102194c5cc84130a5212945eb8ce71986007c6b582cb1a66191469644a5821a49cc0408be7053218b43808585076a15ec2b981f90d6a191c66e80451a022a8c6b9441381022f9c14c92731a5233dc6688647008a2a8c6b44263a4e6098c32687010dfe18b487c864308262e646b9808108f6299a209c0810fca0cf413192730c9a190c6428d01082649cc131864d0e021bfc31690f904c235cc023809116fa30ec3098bec8827123c38086ff0c5a098c87c809101022eac5ca8baf0a5211ec5bf810f024a2582131d2730096098c41e810d082633cc65e863d19f611ec7f087dd0fee1d4c2524413a4e6098c41e84130c7a19146b24413821a011c939862f009624c466a847b08261f743fb8753113124c6939804b048e1e6c6af863f1ae520f61d983a9172a2e445d4863d05ca194662e8bae84c7012c1318651172a2e445d782490f351946329840d24e6194404880810fca012c0238f93107a4664086807b003e24c42948c2519ed043604880810222043467b852917a124c65e8879b17d120f6048808119a233542948b7d1799098e939864504c6337404087e50ca63e4c939864501220bb4639804b022220f48e042ed81020bb42948f26907b1d2c814896718050bb600f8bf084c724c49394091a4e618b404081f91856098c048883d05da2e7241ecb9517520ecc1d486db0c8e2e445d782e5049235ea176c04b24e630ac048862f081a0bb441e89318c8a2eda176cc2b012249cc3268bb6812302045f3866f07660e8415f82ed01223182176c08117ce19bc1d983a1057e0bb40488c1f18b1024604087e5007a0ebc2c081f901210bb60408be70cde0ecc1d082bf12620bb4696493181022f9c69a80c5218d0bb6337808117ce0ecc1d082ed057d024602a81150146450404890cd21d6358c09942ed81022f9c86380c51a6a0bb2131c08117ce19bc1d983a1057e30ac939862f007a012c2bd83a905aa18f431f8643107a391493780c5012a02641318057231a07bc5a18931183f11f423d8c1e96872d0c8bb8a08907b2e745ca8baf1722198c23d82cb107a3f82615cc2b00d619bc247808117ce0a64939919b0c7a18fc3218d7319ba340402281112385473602291c3848e2a8a8cdc62d009602042c285730b02431c9378a5d08ee2e6419891339776476287bcbbb09d53e4e03583b3076a0ea45cc82611f2530ae035866f091e02043f2862d17ce012c1d98585076a0e841d48573075e07e4863926f08ee138c27080c5068a30ac16a86db21ee3e4c52e4c2b81021614337848f218e2f9c2b98477018a012c61590f719ce33ec23d8b44985749bc2719273009618f43248c8518de30ac63986110042445e12786350222477284ec2cb1ad540e60dd80969f372ecc5d2c6f1176e07cc5d249319a5a0bb60178693009602041d9857b0752478c86d809519863034176805705a62b5449881ef01b227d279dc2cb0cb135ae123810b008a49548e04d49849231ba691c04b0102297267ec7012271318638083b307521a84353864905c531660258b4498a3013423e921e989b294c52d849314a92fb60408d6b0a522fb2612c79b1ad1120624087c6982b011c010819700f930263d58c96980f1bfc8794bf9801e002c0c14bbb8072497a5c4c2cb1471012e02580810cbd242e2148c7c8f57178c39ac6fd0e51012e6428c07009631e42178b888d47445c5d0842f1a3d012e04087e512162eec603808107420ebc5f3927324de012c04c814f0d461eac675842519de06ec39a47ab977601644858081180e2f9c3169273009602643518bf924de015402b8c090f552fe66638425199606ec69147ab81320ea41d982e30af607bc5fc8c11084a109c60a8c850f56154431e8c2498131a8c0408c071776242c5f39273009602641d483b300aa0164171805705922b6c62c8c09090a350431e8c85069e3182604c93514760c041228acd0702342a56dc47d021224d2351c081180e2eec4858be724e6012c04c83a90766015402c82e31a3e303466186a319ce0b246938109126a18f423f8d2c80970a641d483b300aa0164171805701fa1a9c0258d1f181a330c6738d2d08fe3022025c3a907660b8c353804b15b631346288c5917f211f4604c2c915bd)) (q (ReplayFast.packedGroup 6 0x3ad45d08bdb04aa309c307c7872052183c0228d6e997b2f5c38086fd0d1318943444bd7803e0ecc1d082b9235e2f5a659c01f18d529560498a49229d183e6a38c07198d1086307842094730aa45e449e393c628e439b8a548843471c2104b69808a19461538aa28843325c21086510cbd2b1611e82531721242e00f8cbd193e09045ca465184ee1eac63c83b3075233f41728ac512162e845c8865117292b161d983a905ca4b7c64644218e0244e464b842118f2197c37e857b076635cc1d482e50b0214641ad872b25be2da41bf838515892da65b4869d15d12b16680840f158a0b2c66e4ac5933a439c5624a31803e32cc1538d68945f28bc515840f1461350e1658a80969b046c9a64aff82022e5a358cb4d0d622bfa69bc49b1fe9074609e81d09a5f0afc15d80a3217107e615381f89a5b0eac1ce8340997300f45f39241245d2e5e12a82a5172d290e05e8e4092fb290c4bf837312f9290e1bb837b14851f6e313939a800732e400187da9a47003c8bd4d1b893a124c5a24d119eee34446d382471d91344613082491b35342e1c883e49a0f0dcc62e4d038772422267dc2ff11d133de1de8c9c99d71ff43f544818b7212dc2c685cb102e401c401871d090213c261ccf0b18723bda673c5931479338e2a5837b18bb164c62e4cbf87ba4b3a65bd34122d20b345b64c618b8e1b9262eca3d18b3207c3eb8e7e925f03544974c5587b2420a629c53d26b124be497937a92cf16cc4b34c4d92624bfa622c3c71b1131060dd81af0a3d30e62428e3098571a7406d8d90984b007c75a82a719d52f5e1d98bd6983f094c11e82551b91300e1bd8e4c97e3164c5b64bed879e30b2372c0eb0dc92f5e00f82ba97a31fdc9019070979b04f47624bb3878e0aa40ea4ba5803e0ecc1d082ba9733362409e8f4496fb116c1f24b479b6620625a1c4930ba10fc688f83f08cbb09d432e4a5b8b321b2c8224a59a346074a51fc373077e414c8454815877228fc40a4a538e6203ba4e4c30d06c62722513c3bf209d26d61df925692cf12842e84931a1aa172a425c779109522661bc8f9e874f0e9c5c3483d8b86146a416c3db2505207637e872a90373e0c7a082ab1c3d1fde1ec91148fbb185c8fb478987ba4d3a3a9c5b51b051d163948f0e8dcb0f7480a46b59c0a2f52304c4ef271517360fa81f70e7914a61ee81ea89df02d496344cb826a4e1a252c7730ffa133a20ac3cd07e5104e1e5877110a2496c3a7433b8c2e1e22190c5f90c021a2a176c05923950a6e0208107086a01ea12cd1071d1508de02380231d2d07e630b8833218a19dc103870306361b720f8c5c50bd106de15e8aa680a30bb47888f05084e3be2004c115035e06ec004811b231e01648e591ff0056147c028926f1036029452c8b47036e095473684cb20563c7a0dbce65099640ac77040a59e0213bc743405183f249bc75b4009822a046c028918f001207e418e8eb68013046c0048051014a47fc0d7918f022a3c3428f8f011d0e398c71c40a580a206dc02c81150056046c0e09217014a07c478640a583f643ac052823107ba337a0f8c051036e070490b800900b207ec015811b03e2278c11b80bd003605c48bb8a58846f31342d085e70aee086695d84ea83e33c8477981b184be3b8a04ecf111db2097c7754051801201640fd81150056046c2928555036206ec2a88237246202f405d8051189a096440d829b0bf24a1a028cf071dae3ba412f8a2b14a6296c4f18bd50b2616d42e64009836e0454015811b0432002419081b10376154411b91ed013a3bdc78383f903e239a47418ee9005243c409380512215002610c81150056046c00491830641002610c81f1036e131c0c4811500560cec20981bb0aa208dc8f6809d01763bec1fc841500a23bb473683230052049c004441584023a6c7308ea104a20c8c8c391af068e289c75444138432045408d83208677045410c811b0676461c190433b836e0cea11bc05903f6006c25f8d79046e0e8c1d582e904610cee2188427067607048ff918f1f750cee0dd855123da109c77386f31dfd086608a811b0432046c18e8eb48433086418ed0c7018a2f9a14dc21d043e389497c42199036154419d41b780b207ec01581b7036a42940a780bb04320a6c18e433ba31e207218ec9b51d6d0a6e0fd8059214a02ec05e814f036a06dc12c833b148a28ac5298bd50ede0f0c14d8ed91db61bdc769429b854e0a6c3e1831d235e3bba19dc11b036e0454190d18f03f20bb61768f0708563bda176c431084a3bea16ac5a10bcd098e04d83ef07a21ca212cc2631db60964769426384aa094477641f99df238cc782840d1e2207e4213919118a107e67888ef91db2043630a8255186d0206538865516a1012e2d2913e803f012c00f8c411a6e49cc04087e503f2342c19e8d430de204320fcc6f7021b351c31f8d3a81230e4c2f4404b81021f941d083af082a007c939804b0c9a32da025c04b003e32da025c0810fca0cf493986450c7e192c00f808117ce012c6818ceb1a3e350c6638d3b1a82184c66b401f81021f945f3803d07420ebc247801f03f202448c384e3218e0d140dd809701320154062812081230244939826305aa19340868d22849b0f2c829870a821b043465e824d19c50b5604882632496355a131c1f9003e18b404085730b020fd487b41f98c5a) (q (ReplayFast.packedGroup 6 0x218438e4569877a02cc2b490648fb70a3417190690fb60ae245cc3bd14b11b7e36f84ea91531a7425c489da01e175244dc5c5109a405c0f548419172077a412c77110a240f2406c08f038d1eae1ea87168ec30ef41bd8701a346362237fc2470a411bbe15480b88d9f028c01990168d7746bc21d468f85fe34fc99e46658d761994367868e8083010440646ed80c2107236dcbf7225e05aa355c58d0b9d1a8e9c388a90e9d1a262e1920e8c8b168c25485ea819b045c066462b8c521c6a307c6670a2f029c22443f1879a0fc2227c41f0c021122210c11921b5041e0838824875f048404943a180621012109d2c10a3507ce2bd85810426318a0dbc6ff0dfa455a026cb19151e19d458240098752325c00483a10a2d00260048421190900260048421192e007c63981b703e601ac13e83af009a1c043508645192501366a483b307520b9402643af8f5610dc6404309808a21020f9c1f3084231cc0db927f06120ecc1d482e51a92007c5c8827d1af62eba184c009036e31cc2bd858125820c240d781bb23250c261d983a924fe0b94184805b169a007c6378bc518d62ff43768afe8613016c8fc41f383e6325c00487ab18cd07ce63981b70012007c0f98b91171a2edc5ce86151aa6335c68941f3803e324c63781f30c2a184448a8cae83e731e46a98cd70c8a32320dbcc071925037e00f8c9e801331cc38086fd17ae1a24004404d98de2e246464009836e00c421085850ae607cc30780df009a09ac90d82ed012e06ec00484770d45037e018857b07522924049901500622f5c38085850dfe15ec1d4857301d604540718477147207ac203889b14f62a842fc93610d3a1aac3778d72809b07cc2108cb317ae0ecc1d4804d058a0b94171869301aa4a3406f82a71ab634a466886152419037e80689ec809b10840db8cb3075e183c0f9803117ae113c06f83090c560134164882714f60a9c694404d8212333c661804d08fa3a52315c41f0c8e1b6c96f8cd481bf30143b080de889f16142b9862b08ee28e454f8c8918fa113c5e240df875e30646028c1b181a1854153805301be27b439b8aa08c1f07cc21081b719660ecc2bd83a900b2015c02a81ef05c60ebc4f1808517fa0c24084861a875f095411e8cce861334ec663861523cd07ce21081b719662f5c1d9857b075207cc02c805b00ae015452a81ef05c60c241d782c9113a183c1538adb1a51227653e891d01b227aa1d7cb8318310c26659805b00b2295411e83b307520154171857b00ae2f5c2c08085061228ac28d8a25145e0b2460643098106021465983b300b20ea402a82e300622f5c00f870107420ebc8cb83090d5617e420484e30ea30d241c541f3884206dc659803117ae007c1d983a903e622741358a31067e2954184898b1a76356c69382a716fe0b8c3a88c18931710845eb81b7196607cc44e826b146200c400f833f14aa0c248c381bb0e020ecc1d083a90dfa0ebc5bf82e30d5617e420484e306922e0c164898b0c1e0a9c2138d2893172a0c53b8a9913152e0e608842718192dfe01887010b0a15cc08a8477080e17e4350430987660ea417286db022a0c2252acccf1986109c6634a3183e60142515c60f054e33646a7489d8062025c0dd80508d4715cc2c0922083e732cc0188bd707661bfc2bd83a90b0207cc91d80970376321444e8a2b0d460b8c36d9019118a1472515ccc70862332a44ec57b0b0247fc28e91ec83e732cc5eb83b3075209ac0f98d5b199e0a9c44e928d1abe0b946a1489d9ab60a9c66783b30752306417182c9150107ce135889d198e10c466581f319b92276659826b00622f5c1d983a90d460b8c3b0d2050db71b6c3768a8115be28c4153847f18351bb62c2857b0ae61604164937c8db7183c6a08b8318211a8e1d983a9251a0b94184862b8af60ea408a8a54861316142b9847714722aa454082cb1ad235042278be8836f2f5c210801f036e1b6c65e862b1d6a32ac1848b8c8c57007c37686a304aa1854515827d0ec220ac41490c5220e202c000802317422e7461d921f0c562eba3b0c2550ec2347c447c633251d1d860868c071a651bb669d8d5b1752349c088861704a608de21482368db72f5c38086fd0d12007c30786ed02221b6c6578d5b181e34a236dc6ed022228e401b801f054e32ac652843504c2184461b8633008e20c4414882f18763a540109185146211f4617807f1802028c36d827d111e096480b8c488db71c0432482e10d5506de2108c97003e32f40db86ed0db632ac1538d5a8ddb007c5c682a717551b6e64b8421197a06dc307843504c2007c8c7827d14b9183e6128d3c836f103400f81b70db63ad45d082550046183c40546db836e007c5eb8309171a095451a918f04f90c2621a8aa6836f06dc65e801f0e0232ac69d8d5b1752185c0888253004644043c5878f106a1ebc8c28309060a0f7c16286db089646dc3b08d5e8db700dc5eb84050db64a5460c46db803e32ac011825302220104164807b199e10cc8f68d4d0a9e1bb20dbccbd17ae16142b98477147206dc69d8d5b17c2113c55441b7997a28e42b9858508ee2f5c00f8bdb179209540db8bab16fe113c5f28a2d113a18a436d827c836f10d40db4be59472007c0db84351f352f2600f8caf171a2f242278435153d28e600f8be5147232ba5f2c2a7054a2f925edc40d003e) (ReplayFast.packedGroup 6 0x81c191820109c2100c204844b006e384c15282050f161e3c3ad918500ed08067388ef3064636ac1008f2f068e316c4778047037a42fc78042599ce207e476782371dc609646d5826f22fd0966292806b04a604442198199122623cc13681c6846f03f42478ee3067236ac0928253235e49747938f010c2e0a9c11b4207833a065c78c91c91ce107e60038ee282d305a4779418d9e32461c0b4c6f31e5d02862a886ec800f001c78080a11b56475c790818d1c724a3479582cb02d203f408a8b971c2505a60508dab000e3c040c68e39251a3cac0b48f0d23ae3c84018805b0402088c19f8cd708623c620c6c0a11b56001c78091d71e4205a4786823d05922fdc57f81090f2a384c3d791af060a0a9c7934169814236ac0038f0123ae3c8430a823d240e24547958f2705960a9c33181691c722fdc3c98795106643143d791b70cee081c181859b147d05a60508dab000e3c049038f2b122a3c9c33191d70062016c11e82010446108408c834b04f60cfc0498f4f0c0617e40da81af221e101c74384bb18e647640fc879282bf0b140af8f2a814301140038f01047a028479081690a422fdc795928d1c7105a60118793218a309c3ee80b99c2646bc79340a1800e471c780402790a63caa003c23d00a602840b480071b5610a478692631c260a94085885315463caa003c169014218ec11e80311c8a187c204844b098e063407e80271e1a109478c918723923cbc738802902ce1e1c3c590290eb6302c71c811500aa384c15280b9000e1e340c4809704ee44220c6c0a10c3e05a40188409098e08f412c8f0d084a3c6487f9179230e47247438ef31e5e39c40148127031a1e3212cc0a10c3e014c11e891524c63c9c70982090f0e40a42908229a1f63caa0b4c0a1040205a46d588271e1a24549318f27057a2e0c5534169814218ec029802302d23c3412c8e1318be042c6b586170dfe0b1479388971e5505a601180a10c76014c11e879b02223cac184863d0e9a1d2c86290290fba08a40b48f2684b3498c050c0531e42185439c82591b56008c88b8c5f01423c3212ccf210e7218ec4138f0d115a096239ccf210c7608f41008223085e109c2158dab1e1a3c64013825900620cfc61380550f0e38e48148c0a84b33c8410082231c260284217842b1b563c64013802b08da292419f40a19c26185431d8053047a30dc6d58023105240a439c86591c720b1408b80a301ea01747438259014201f2414c615105130de30a863b047a30dc414c8290cad30de8148ebd17ee38e2413c63b047a209c71c8cd91e42185461b88ad10523af47094cd9847a209c71c805519b2384c75e81150f0e46bc8bf8f2704ee185c3ee82a71de600a41038e71064a33767f88f2e99b308f43cd8f2b0c7622b44298f20804f18ec11e811b0232384c71c82a5004e302c356879308964314722880b1e41335e02d82010446475c790809501261854409827b035e013c74346ff861244bc37f4cd58c6207ec0888435115649b432b8f01008620bc74391850d9e01fc738819919a347bc2848f18999f1bcc7794ccd8dee3c62665c6f71de5331e2cd843f0ad5330e203840908d311a422e84d50b1132f619e9244996700bc9274caf87ea09c489948ad84aa22b2655c3bd21b9329e1ae88b8939f164c2da854b0b9e273c40c8771194e2df61de8b7c994f06347f94b7f8aa22dfa0e8c59903a1296e0a08a5a98a30d848734c018b42300237fc0450dfd1a262a786889317171c4c542ed84d60bb2369c42718a118762d586d283c717040f1460f80c21872233c4670c1d326e00f8c9a971b007c5c640a1847a0282157c3c1055d13ee2db84fa994b0bd47274c9f8b724b82646cd7d199932261d68ef08d530da43544c858b6e40fa62fc02718bd092e00f824a9903151c6814c798936299a627c54b189d2df65be85ce890f0f5c34284868e931bf43a44c6f8d3a3cb244ac027112a4402497c92f18dd31ce02785211e5515a62c9856898df38ac71a82cb1c592f4e1e1839686f30de45e94c6b89aa44b2633c55323e1318e0d781bb0a3931261de859d03a530fe1e5836507c930ee67b8c2fa6021f3a5f2c6bd17c930961de8c108f8312a43e04c1b847a09547b948478b2e1b14295884697231dc472b4b899712383c5c1cb831722381a60cc5912439304698383e4981b152c9ac493982da24e2380c3bd0e01301e74891b52035301629e86aa9803170c2a785e497fb16442e74be5826a404a5f0c5b30e452f6e05981ce8a7f14fc3554bc98d3a037480547778eee4b725e2c4d523592ede2e0828526392ebe7ab82491e7d1f062d187c097573ab44cf8ec904823ae25d4c15d027d2e8639e8c3e973b0f0c6534b91854e382222dc45b07d12e265c18ebb054a3b725c1c2ab05523aba5bfc6d7247d2d364ac8adb8946125c4b04aa189362aba54fc8fb0936272a541c5c924fa270253dc2e927360b8a52cca4919bd295624d8a169493004c00580ca94730f6c9934a3182da0d8c81949398a5624e2517cd0903bd28ae133928693c7004c00589e293ef053c80949ed8b3a02d472648e385e2238a4f5c3dd109912362db8499081e12320f3c3dd01d6079a42ec6cb10b9278e2e290eb01ce07a23bdccc90ef634da4c5c4c302f2147248ec53313ed116e22d85ce8e3b0dec9848ffb1cfd11e623c847b0f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc4797803b00fe027c271873b08124bcc52b85f90bf615742d186c50d96297c6568a44813f000c7f880771e5d01fe0dc80778de23c62022c00305da00a60fc8ece804f000c11d81b11de6009475f825b048636ac1768ece804b18b45dd400380063b8a010c47d1689000e0228f01004200a475f803d000638e40138f2100ee461c797807f1e1a109c012407f80fe1082012c0271e4200a475f803d0042000c71c805500ee027c8c38f2f0c2601147808633004a195a04fc23b04be0812012c0291d7e18b40108077221e131c0018e3900aa00f4738882b0ece027c10f8097012a47f418d8189022a3a1c7098127004a050a04fc0271e42008403b91871e5e00a475f807f84e2333a03dc0f503ca02a203bc0271e42008478c80291d7e01ec1fa807680f7041c79040778de23cba022c02100523afc31680031c72009c790910f218e01147a78f19097632bc66540458c5a47543278ecf221e015401e80a10dda025c28482711d0e01061a78ef2804300a475f80031c72009c7908e711922324c6d58021008201fc7808045086a10dc93790c71e1a3c6426e845d24d61bb2022cecf1b563c84022834b00ee191c79540459b563b3c0228f2104c23c3488b81110c2201ec793874b20523cec0af865880ff36ac0208ecf004e3c841308e71004210bc03f8f0d0f36445c79586130c223cbc79388111e6501fe0138f211ce200840148ebf17ea3c9c418810b00fd01de31a8045007a0b2c4098d6b0c22384c7938475056e0332020c0271e4239c401080291d7e010479380771e0220c4088810b1e1a01fe9458e1280ef000c9bc8e388083000c71c80411e560b843f04041804e3c841308e71004200a475f8631008246144178bf51e1a10d408888ab0cae3c0430990951e5e099477986f71a1a3c62020c0271e4200a475f8e7100822fd4786404184c2008421a8111115601fc780819724e23bca014c0031c72009c7908e710052001c30a82551d9e01046d5809f1e4e189403b882b218a309c40581671c260a64797803708ea33fc06686651e1a335479540779b563c8412a810100ee3c02080c00726f23b3a04fcdab000e3b3c790825500521f74862882b00ee4de47804077885e223a020c0071d9e3c8412a80310082431441593791e0204340808f0d1de609ac210404184aa309c40587dd1c260a6479384752301000e0018ebf000e3b3c0138f2104aa39c40148077058a0b34795809f1e4e1f74862882b031a36ac0828040831b009c79091271de605a4080c633251e10ac0c64041804e3c840018ebf04aa39c401487dd0f1e46140038ecf0082308c60784371d0e3344780409f80063afc0038ecf004e3c84738802900ee0b347958649058a095430a8625235e384c080809f054a22542258407001642b203bc0771b5604141008f27235e2bfc709420184aa05ae3ee82a7170901de0038ecf15fe384c03b8169a31e3c0203bc031000e3b3c12a91af1e4e1f7415387870f16441c3d786d3060a3c3407e9213243618a40b4400381aa009c7908e710c5a000c01280211c2636ac0b58ecf05922fdc3cc87df00ee3c0436992131e1905ae06a8200800703540018dab02d608061338059212a46ac78086491e561214166826723c60c74090891519722b7a0b5c0031b5618b406a80271e423b3c1648bf70f261e643ac87df00ee3c043698f0d122a431c9098f270896384c080809f0ddd01de0138f211d9e09248ea864705ce01dc779816b218633320b5cef31d9e0d3c743407784e22902001c62d007a009c7908e711922324c082826100ee065c0c581991de63a1c78c80031d9e2fdc3cc918505364704786842f19863c042819298800709949388063046246ac78082c50c5e19242178003090a3caa083cccb1e3101de130816b0e96441c36d8ecf020a431c8c78f0110621b4c793846b1e19009e73880271c723b8c03b8f0123ae36ac010810524ba3b3c00382471d7e00f4860926f00ca131c743818b024e0d3c6118ef30e9a09cc3b391f3217501de77180271c7239c403b8f0d24c6384c01281071d9e081c86382011d7d081e0838ecf24c6384c04f81010c3e112c2358f270dde1d5c3ae88370f1e2fac795910d047609a41048ebe820f498c709809f0202187c31d80071d7e2fd48638f2708960aa437786ad0eae08ec41b910d17d63caa03bcee30c3e041c31e807706723b3c003865d1d7d01de7388ee3004e38e4084847d020e18f42478dab0246008421484911d9e08dc779825d040e305403b88f30e9a17c40de90c5045108de13691a68453018c8688fcd1de63afc1289248820f009c2478ee31c72042423e81070c3e08a41379250845338e423e8ee30212123c6d581230852254a083ce391dc63cac1668ecf05ce001c49a8ebf0246048413a831c80ef10a408340279ce2009c02e805500be3a1c6d58ecf03f23afc7718021024e062c01f800b048e49bc263834f1de609cc8d390bb0c7a0c6c79581430ed21482013c61f1ce201dc75f8fcd1d9e3b8c32f827504e636ac7798021040e009c786811118ae08a2013c20724c6384c0858c57004d081681c8ef280ef39c40fc8ecf1dc601dc78692630f2e384c7808201854a00a419c8dab04a6042c023937504da3bcc103886c80ef39c40fc8ecf1dc600a430f823704b23c6419c8dab04a604449ba826d1de6) (ReplayFast.packedGroup 6 0x153c13387270a4214941fe83fb09e612143fc87c70b7a2362191c3050aa6153c29284a5092a0c8c22988cd10f610e43f187fb09dd114e1918495060a154c2a78525099a21f421c87e30fd20fec05a859d08a5133618285250b2a13343ff84ef8a061212266c49507f61fb42774323892a129418285530a9e149445e88791182114419188c888a3165413383050a4a0ff41fd8be3009619bc35e8450892b1294266849511791336252849f0932232a252c3050a9e236c182852509e6121447388010ef2099c18285530e4e056c4408c45114912162cc8267060a154c29283fd099e133409e86bd0096220a23fd01b08fe3a42182c30504cf099c45d4305894a121422585c3060a11f42b0887511ce0fec3044561894a121443a849f092b125445f44858b86233c46385a30bce235c24784a910ea15844408bd9090a222a2b0c3f90312153430544a581621fc48ba872711b6239c30984f288fb169439385e8860b162c2f48267060a1c9c2ce88b6860b167c2ce88d084cf0c14133861711bd0c962de87c684cf170c13385a3060a0c9423e85e70ad621d446b856111150c962e1832508fb14942a785530c210c9613385a3060a179c2b5887511ae0c9423e888084cf099c467430584ce22f418288850b8a024429286150be2181c25243058c6e149418288790aa617c4461463784ce22f404885c30be502462d180910bcd18d64288771270e2f9481840478b86011a319c401003518be36b90588c334094430456b84ce12a4467456189321212252c4a511811246004858888fb231c24c83fb185622c41ee89eb269e035446f8c850fe64c2223ac59f0ac10c960c486188613106c20e85f90016101a133c2670612231c30b8324861311d4184849088eb222c2e0847d07be11d42b588808923231c24888748c33153430c46178a6a17c22b5c59d07f60ff42b587790f8a1f5473f833918920d6c905460d9a2a146a184c48f07f20fec15088b1100e235a133c60d0c2e11f41fd862f061216948a2848f0be2237c9a8934f01aa0f74458826711ad0c2630b83088c5f185c308461981fa0fe4305c0711b4a182c77c44a5894a21e2306c60d0c2f236c309c541118d183622583fd07f6236c44585950b821f1c3b787f9099a1af47928bd5116a3234452448581b21212248c49f092110e61fc8071087118162e087c688fb149430a86130a9e183430283fd07f611f43e7859d0f8e16f446946158aa617ca309c5250c210c2646d830911cd184644084a511b518362f8887e8c1700c402d809288a3114467584cc860b149425283051182181e2a788c2860b16ec1828719114d137609a84dc8c0b14e42f844a587fa166409e84a51cb917ce37480028be30ff41fc93090b72352a2b1c36916a910463ce84108ac30efc45c8be5182114862cf859911b90c8e2cf83fd0645140e2cf83fd0d8a1332191c6c506462efa279c59f07fa3a64362911089df02d422944dd8dae404a248c3fb234a1674277448587f20fec2df90b503c111f6211887e88eb17041fe83fb0b3a1f1c3e788bb08470dec73f433987fa0fec19c441190c24c2219fc37b145d0cee1df83e486731e140ef4325a2ea237a191c6070ee50c261fe86c50b2e44443af430587fa0fe40b184f28607171c73d42cb8596036c06b8a1685972b7c06c89fa856f04340f7429b850a0eec5d042098412158c615426d8ac2157c2784269877204ec8d181ce84cf1a746c8425d86d20dbc1b189a484b30efc829921c84af169438d423788d635f2114c3bf23b616441f286f525de4bfa104c49b040f1a7486c42058b1e259a100c7331e1d07ee0fd813b028226da0fdc9a7027a2bea0fcc11526e107961338cb280ef01dc36741b180ee278a0cbc0771135063603b8d2e82d301dc521416780ee1cfa0afc0771959050e03b90ea821b01dc6b6410780ee2122080c07726c1033603b90a4817301dc97c40a980ee438a052c0770c19006e03b801a814300f465e409f8846091c1298e3c80ff0f54370407d8b1e1d4a03dc49b21bd01de302860b0dce000a023c4bb0a9e1472022c3dd0e91010e0ca81911b49010684a8ca8805b16ac38d4029a61214e437d402784fe00bc13d4023806a450a003c05d00f62882001c0231b56009c790800306723b3a001cee30006009c79080231b5600a40168e87000e3afc93080408053009c79080231b5609d402140238006009c79091c900463afc9308f191de63fc437a8f2e8047009c79080231e024974014402380ee000c0138f2123923c642168047081a01fc01181f91d9e011474380a5032601f43a6874b218a441c40784110c6e3cac04f8e3908fa3c341038ee2813f0b8477188970fba3c9a022c1f91d9e000c0138f2123923c648688ef3008a337203fc003004e3c8401d8e4280ef094c77140458c32008c625832504ae4a12021c1f91d7d009e0018ff11e5e1bcc0018ff11e5e009c75f926f09c601da013cef3004e000c7f88f2f0c2600ec022807f03f23b3c1358ee31b56008c02184e30e764bcc2258f270fba0a9c3c590c5106a20ac33c85f30cad010e022826b1b56008c771807f00063c6404f8e870086064c623833b0171027e0948bff035a018c0c185c723be136c8c7851880ff0114014826b013e36aa022c0451b5607e4767807f013f10bc0b4407f83f23b3c0fd80270006)) (q (ReplayFast.packedGroup 6 0x433c7f8871a9103015c02d8e7a90ff47a428d4687857e189c343462184fe09e431090fa83f7172425881fb100e03dc41741fb83f608041f585c7105a07ac725834d21fe28da43ec5c90ab921ee71b8ee1020a36a243cd15909d507ee2e484b103f520be1658e3083f708041f5838503f60d3407b85c72706392c0498a3683f707ec25d820107d60e144178d3109be031c13b8093002a015c02d913b0a3e01448ec880722a24b7c78541fb83f614ee2e484b083f708041bf83850b9207ec2a5853a9067152c41940238f52008c15d4877954a080243ac031208121ce4e989db1aaa26a2438c3db0b8e07240f5816701561402437c28d079e421c3d44185830a36346cf819b1b49081610289fa90db20b4100486b8bf239f2424c58305590fde3be900f0ee2214440b83f6906b4ae415e48338b9214ea418d2152296147a417c4df1a6229249a6406f80de267a06dc0d701b625da415cd81049235fa400cdcf1b8a09246f64627857e189c15c42ad8b020ab41db474ba01e1d92102c209142d08061028951215e08142e4874b02b62004100482781ba2cea3a5d0af0b9208143a58cf4901f173c4e88816901716a45bf480189362cb2102c205215e08462e48b4d04211e6625d851900ca462a305c3bd07cd0c0e2a389f4840b0814181860b0c5e202a305c2050606172439887d90f3108a617c830114810816102849b0b2634dc40c822906060f4c1de85c90e623c3c257904d02b63f1c1808e8d14e908a61de8593040a34dc40f87d707ce20643b891a5093617243988ad902b608a43058aee845308a457342058b261724398820502b62d9429e8a3d103221443af8b6e840b0ef42c982051032328c5ab47f98c82147a3e2c5ab02bd1b4e7928771103230121f3c2f907cd182e74c853d0c150c0e2e486d30b260c0c4a5893f129a125c2d885d110321dc47928e57129e23c42a88801101d18462a3895286071b4c5a683030b2616d441185d086071b4c413830319022412181c8270da617242e3861107ae1f140ba87f90b521544181918b0c9646f464c47f99242174c40c881f0ee21f5c79287f88f8b172425887c48c23164c30885b10ba220a640f87d70e8118464b189530c224152413c6d31282151c2e98823903e1f5c67b48138a8e2822408d26f0579203e2588f048da7172425888070da518360ba85c70c1a45ca405c8070b9208062588200808b0a34022480789362b6c5a248018a8e252a3f0c5c90aba1f820fdc1571cd63c1425181fa8fff00c486747c98b921f223fcccf7129d1fce0e58cf88fc700c401d81be8fc3055c57a8e6b174623e409d8944847f431c30f823e8fbf0e2412e8eea8f9312cc8d08f048f8b09741c48ee88f5f02ac224479b8a7a2b3a3ccd15f0e6633d23cac3190c0646aa3c9c73712c51e3e2b792428f1b157478d478b8a7a2b923c2d13d01590ade1ee82b6840b081469b8b568ed3463c94690828ecf006426192be8e2b05dc38a475d82ee146c02d81be8eb7152c29e89c48eb308245964757874a4e0c89e474d8b8e0f7480a81eb02f204323a5c49b09422c7a39fc36d1c4d1ce60bb90228e3303e47bc471582e2006a1fcc3f913951bfe33989ca8df7018400d46ef9a5a3d541a346e7841a412c15e870d1ae11b6e2e087a48227348406b81128aaf0cdc2ab46d38e623c3a367c6810cf6029235ccb5919ed1ab683e83188d330c341b186b88d2b16cc62646578d321a5432b465ba236196c57c864318a907561e181d48d47168c2ed84908cf329248a04677a0fa285216ac55505a9195e32b91b685a341d416846659d024e2a331c5bd20b919761068ffe8cb33e543e84657906a195a133c2670d450e5613383948273099c09c465784ce1f22327c267104517de13385f68c7b064c74446378b3e3072245c69320b90fe61fc848a8413126c104461786ce343a309c54b269508c6992823100c63a4a25cc69d092612e22abc5571e3518462a3860b962e2162304c3bb0ce60bc47fe46079fd6424460242078926081a302c7cf102e213c1f285f197fa1bd460c458b81ee38ea2b5c3bf0ac31c847fd8c9c8a43167c3b7884f17661c2a281c7271d5513ce2ce8dbf1ec513be06a9350899f023c0e144cd87ae056c2018d7d0c521c521fec62908050fee3ed85ee84cf099c1fe83fb26be218497f44a5867a3ffa133c26711c912161de816d0b7628ba229c13b06ee411a19cc3db0b8e0ce441644518b8e04040f74439814606fc8b1802b00350fe63a188650ce50ce603b81ea864b039c071801a86471cbc077426784ce17ca182c4a92289099e1fc83050a9e099c191844b064a440c22985090a162a9419c88a1016e49ec7114339860a0c8c2ce85530a4a0ff421c8451027a133c3fc83fd07f61f1c2de84f311b10c9618285530a4a0c9419c8439027a114219cc3230b3a0c142a9854f06710c96191859d060a154c2a78325067321f444385c102c20ce2192c3230b3a0c1429283fd099e1fe421c832509e62232228c4f3110510e621c83230b861694228848f0bd50c96191859d07fa1212191c32304ce0c142a9854f0a4a0ff4192887110e621ac2cc813d099e20043bc8bbf188a21dc43784958e4e056a192c3050aa6153c29285c307fa0fec2298645119a21ec2cc813d099e1fe419288ca890b0fec3024453860a153c46d8439860a) (ReplayFast.packedGroup 6 0x1e564f8867514451e4607280e900351dde17d8a4a8e3f0e344f08ef48e232f7c13e46e18b1e3032356cfd1197619bc340801719a6349405c80e914f519ee2da8bc685af089416b467989261a5233bc5470b9519b60b0836f108118ee17789be8c63022c13e449d8d4e1ca47964317893a2b642c98b570d3a436418b8a828c4f1a7424b90d88c43038c0b3461b8a9614f44c845ef8d3a285a2c5c5470a9625ca24ec58f0b1612742f790d925be1a742a489ca8bdf152c2a3899a893b12742a589ba8a3321fc28c458b8b1e346c34a457d8b1e227a2b3c9bb228e282a20bc4a111f50dc601d8882841f002c107426986e209a2076c58f1685027e04f8416817f03b407e80be8a47201c5a644538786114a26fc4ed0be512ce00385f283f301540fc44798b7a11e2240c527090112be1de8cb68817164c5be43fb8b62152c40743178a962db2183cb2509262cb2170c5b1142d09fe147829108910636142818c849726841bd8c58840f163c103420181720afa0c6c3c7061a1dda082c69d12621c8a076cad305e62a6a05fc90105fe2a02049c27b04fe00bc04940078402001c05f8eaa819718ec18340bf8196001c10085c901da4c845ec83d9051a0f3c394914d017e1bf433687a9223206344dc810502ee41f42be82e0820b0f6414683cf0f522e9433b89b881db080400380cb26422f641e793290f6e0f641e785ef0fee41ec83e939b0fb642c420540cb8402001c1ec8105079e1724065913706fe03b444a828d0b9212bc8ce8c7b04960ae433c8a588197080400385c90966032c44a9070819712cc100800707b20a3408283cf0b9212bc8ce87290dfa41c463d83b70f2a006400783172232032c1fd44b38402001c076907088170f6414683cf0f522e9438f8a14859b005c446870481db0724100800707b20f3c41780ec80fb190428c4007840201f45ec8007020a0b3407b85c90cbe2d342588e311e0e195430d42cd921a245c39b88fe8423096c7a341138062102a03ec00700fa336c00381051232172432f8b4d09623d0a03ec105000e01f448c40f18a962fc203ec65f01323442003c007020a0842003c07d04020f3c078800700fa002410081050b920e141bf8f890fc2169c1a68b4d01ee12c44388f0481e30fbc1ed80f680fb04142e48b4d09621a9c49d8f0b1c620b3476b4007800e03dc089807d1d1e485408285c90966468461c896080fb03c400381050b9212bc8ce807c855b431c5e182ba80fb38c476b8ee91d8e0b241a7807c822704148ce85c9095e044c90a89591b463bdc2178f070c8645ba089c0f1218e09e2078c00704020f3c07882710226015426f411381e209ac1008385000e04142e484af233a38c476b8ec708820b24481816100f903c600380f701e101f6499807d120503c60788201070a001c08285c91f1212cc8d087c91c62368c2ae81131d0611040c584e31cd1044e71885091dee186c2178e431e0d03c61008385000e03c41bf81050b923e2425991a10ba638c440c87710882395c4a3400784020f6c1e783ef10da08041ed85c7039204141e785c906fe07ac9c18179000e0ab40c68523020212bc8ce8e4b015631f43138589076e1c440894523869a21b2089d2b114c1001e2e3820107b607ac5ec886d07560f3c0e483b3000d041610081131d560412129c26104a63d62082c105022608041e78523154a159c02a931909be4da498790b68acf08040898aa5059638ea291c52301ee044c3d94523822621da082c6a702263cb47728201079e0fcc1ed809b07be0a642c5823b059a04146d6827704d63c8c76886310f22302a1a4c6230691137e877914f05710b8614688c50632148c2c183b68227172410081130cf6137c05f8bd905c2315402f9141229a1ea2170c5c90402044c33d84df017e4c845ec828d05c21ca48a6866d0f520e148a080870c41148e3b48522817f17bc3fb864926420a341e7872920f6453483e90590cda1ea415d86e10ace0e1411580bf1456154406687150385137e1008113111e19ec9908bd907b20a341e785c92652137c519911910de26e4356889689bf0f3c99485ef0fee192494384af09bd19ee33d8201022617248a687a9018e41c43a68895a29a1ea414683d91372031c1e782bb0e5241f483d90591976231410f86e104ca12ec3fb911922821e54030805d0e9215f429147b79466450c437467b8402044c2e4867b20e2223c1ec828d079e1ca42578749112a28cc88c8795049634e23cac3d9051a0f3c1c5831920fa31544dc87b68cf7044c44780ed840220b407685c7051a0f3c2e487290dfa008c33d868109764e42107c00f041e1e52011c28d079e008a33dc7110cf64afa44bc3d9051a1d24394482f851a07243a68567018e20bc1c548958bde2f4426f488f802e0044446c66f216120be12582b88947064475241fb8ade15b428d41138b9212c4100811301ee0f6c2e381fb105e49d2122c3db17b20e2c1f741138b9212c4089423d8bfa41fa089c20103f6223c04c8bd900d634c466d80af047a126c2518c7914122b5417b8112847b34c476b8e311d8e0b244468245047a09247748eb51e0e0e04865488d8b262232447c5c90962137a446ca3b0ef6277a445c5fd0bf23dc2417d31f17b202620fdc201079e07ec1f783db01ee17242588807105d221e01888810125221614780ac9107))) (q (q (ReplayFast.packedGroup 6 0x218c7bc87bf058d0c3e03181c4841f013c1eb82ef00461c14107830e865b140c58a432b943e2bac58a86db14e10c3e1778023061e0c665ec85f2861f287c5b58aeb16be2c542e0843f0d3a03743d28d9114e2123c99b42ef809e41e4187420f851a0f64994886f05721d24007820f063241f462a42d3a6a2383419240c381860492164c5b90a590abe0de808f0f3d0a261e0828506f10a1e1fc841e84d31fcc0b4413982d20aba027c2691672013c09c838126422bac1438a7106da0a2450f8bd916d61a9c3748fa4851309a459c804f02720a1c538932115d62af417785c105124aa4392428994e22bac954887e850f013c09c826916720e04047900307462ef493783428273013c55e82691672275c09c8a7106d60a1c57583d90f06287c40386e518c2079c14185ad16ee0574390813f0a7200a4430886307221ff43d087bf096e0d5c5b98249048620ec21d428794e20bbc5b585bd0d3a220a09cc04f04d22ce41bf900324720f6c575836f143e4bac0b0886310ce1efc804835703c60b4c1648476809f2c5455e8269167219fc3598a7113b20dd418686d515d6013c50f8bd903ce2ea45bb404f861a0dd41e088e10b824bac98e886110c60a2414387b50f7e0cb4195835506a61b24027822702711b5618687bd0e7d1ace1348b390cfe2af458a83c107a24ca46168aeb176e287a33fcb1513ae2af41e0867f15d60a145b585bd263919fe6288b7718c217de3dd8a1e88ef1c647bd43658a6a1fba1a1c3d506860a0413c86d525f50a7e3dd8ac6853b0e4482b42698bee2d7c55e84770cfe287c1ee80eb077609a49a781e716ee05cc0b78169258629c417d8365104109a61ef89d706ce09a458a870122522dca134c9d706ce0c3414f83bb084609a43e7829d0f8519fe1b48abd07761aca1f0c70116e50a7e1dd83e1053e1f42311c373145d11de55e8aeb0c122daa14fc13b061a0a7a197c3d51eb90abe23b82ab8802111400d429f8f6a1dc40e7832b065e0aac14f82ae8c3319fc3e245f787be112c18785f70b3a02dc60145f787be1cc4225830f06f616743808b9d156a1f64546459b8b3a2e721cac60d26a10de634e8c9e861f0de45af4139827217dc1ca830f06590de659c837900461d8c3118b7b143e166c3c487e116ee1ee430c93088fc30a344504763904a188e1bc872f1149122e05d80b90e2a020c0e243799672008c24587630c460de23b1c3bd14e22bac17a876286f329c41bc8abc8ec70da43b1448b8046229c2458623904a1f8450f448b8916287c3c480eb16ee4b0c98480af0c462182245cabd0776122a453c731114b2bac3538c6f16d520961de848b8b8220941b4848a9143079c1ee80eb02de05cc40380b92585226e041801a8fc3079c1ee80eb02de05cc3f04145828a052c00d44858aa2483a0fbc369090907d60fa81f70f850f161b183c481b7036c4ce80d912e1225e0ae88958b7213d48478fea900b16e440284f4911f169439385ea899313240eb488d850a0bc480f4201a70243820f6c84d03da444c1d2817b02f208023fdc7fb14b5220e43f872490974b7425b884a858f0d8c281830d058d21fe432901d10c61efc50248778b4213aa16cc2d9067521a605c82bc904b17041b48c210e420354431886905ce1efc3eb82231a160d4a370cca50f9e0bd437047b387962092384c36513111b861b283e08d1728cc8e944138826106a208c4b708210a6e178835d061a0a6a334cb590e81188e3b887088047008c4eb450387864c72011c0230dc2188c28189a10e4e2a9423ac47512f5188e0258be30c4619bc1e886fd0d1619a44e089970586268414287b3078e1dbc80787c30616005c1db83db139643944bd42c38e4e0b0a384c59d1ec51b8638489a10dc21f3c80386fe8e131c244e089b311f621ce1b489ec8e130a8432ec97b16b21b8219ac3350f4513ce20f834b12a9104e37683f98c8e463c173435192fa0dd48b3432786da25fa011c9d713820c9c01189db0d6a265a1a4c0d91395008e4e0834913b623ec9c580b50ede0d44807866f082625ec5f7802307f1104e47d82b11a4226821a4c9c113b602c41a489a10d4e272c339869d10c2104c785434985420ac44bd4267906a0eac1a44127824e099a1fcc3f9134111d639b89ca864f270419389b311f6276c6e08c8b016a27b44d0899706a246e41ae828d0cde19744d4432788ea26cc4ed89d705421ad44d0899709e627549848f6110c20c9c17a89a90cfa08344c344f393b60a844d089b31396166c2de843f0ce621843b888510c6a1e74624921d0992274a23ac87712f611d44bd917713a911d623a89db0b3626cc4e586b509e61cdc8768997015e2684890870888eb276c4eb89b3135221cc1ae847490ef270c4d689750ad717042b5445b8a960dec22d47fda612059498147c78526006a296c1650a590bae3b7877305d61f1a269c7fd09a502fe05f8ac28aaf17242ab48278926209a436c3ab073a0d12175c7fd05d52106407891c905f0c5c2f9480fa6fe205a403c0eb2076079a3fbc7cf0a4223a2309c3bf0b664c043024317862e15f44e04317862e1fdc2be8c610b66001c4ae861315511fde2be8783141d1f8685180b907ae41f43ed40ed968e03b23e4c4b50f8d1ede2e489b08dc333dc4d9457d8dc22a0c2be470993b61c244d947b397aa265a3d4ca830ba1) (ReplayFast.packedGroup 6 0x283c1038a16846308c4405824b143614f41708242872301ec5034231862e08c43178a0712f61d8450d42318496281c11887d50f9a162c2e982f19416125c50b42af84c23c8a125ca0705e227c2118c8e907d20dec4b74127824e2b220ffc13503fd049e1188127049601ec1578381079a40041d18bc106fb218497543798b92435a181c04903c10abe2c8830326b1049e03d823104960abc2da8591031222bc56983bf0c0a181c80785d503c201243b887790fa2206442d85f106750126024812703a50abe30989f283ff0e041e681df03c2057406a81bd055e020c04483ab1e7207fa125c24b065e2ba2163c5c90629092e577823110161e2c118880b15ca16349ac423180f626844fd81a38a96164c8a340c38b1e0a4203dc07b0186068c564919515a5068e061807b04622b244178ad3079a0f6c2e4937313420f6c80185c9058e092c2a58a8115ca29041be81a2849717cc37e81c9049508c606189a10966152c49d82310ba620643b8935315010d5e3018e0a8187030c586867310ce1f342c9835715f90db69a48af086ab4d2c55040f1a6962aaa061c07b01e20d548ca80c286d714c458d40c38b921cc435380c30dd23fb4169c69d1659030e13282d30a4a02242c98695091e030c18343378b2612dc293833709010d56078807b232a1d644a8433788f213c2197c59305210b5e1b786f881e303c42c9807b065e0d5419b89b30b6219cc43387cd0f520f6c801867310ca407434e85c9058e261c16b8996858f416434282c722b90d56197807b066e0d544d943578b62125c33b435587b60f342e49372866f164c1fd432f9396164c60641a3878e31140d1877102ba20640f585ad0a7d092e2e3833481e3092c104869d01e223ea125c9cb0a96092c2d9934b12c1092e2598aae80f7092c03d8ac884970f7c2e4873100f61a9c6378b0c83370da4423407b80f6066c2c9824b0be60994292935884970f7c2e48731065e1f64572853d04950cbe67186131345092e1258ce6833701ec1ef85c90e62066c30985f307be17241328337065e1544266433d8a6219e219bc2d3269e05d4132814b07460e64157852506b631720cdc3df0b92066c39887d9067a0c5c19b83438b264d6219ec19b07be1724398815b19c6091612289968337184c0cd4335887612ec238419b877a276c5b7869d03350cbe39786a718de2dba132c2d302960b4c0ba8089037d091630489ca8337164c2d98b6d20ba2f840cd906080f701ec122892d185e33ec2598a76848b01ec1228265065e338c476432f8be6164c4058c53126d099603d82450c2624f2122c07b096615a453e849b0b26227a118c49b15bd01ee03d823112861824259891e846301ec259824480f701ec13284b30462164c19785b30486173c178881713a22492197c53d0be6202c1974231896608c2197c95f0c12249a118c3df0b260cd41978ce304610cbe2d9832e866b17248948af4865f437422d83bb11d501ee259807a862b16ac342832e856f12844e0407b84ca0adc177859305f201ec2d9824280f70be429e83bd1ff216cc03d8aaa85df202c2f942b784ca0f7c2e491290b260adc40f87d70c150ade69b875b14790a46407904284cb0994309859312c616c414884b312550a461de82f121ba151c4ad426587be17243968e4684b7172470b855b1e35093e9848809112109162c983bd1ff20f9c3ea87cd1a6e2a1a121c593195508c617c9228845f20ac12382611c3905560aa8dbb1eae093c79f422b801e002c0c3415582aa090c12d8dca82ab3dcc1208dfe81cf39ac72f81931b1902e66f68daf0856377a050c03b080d013e0068e1a808b013c1eb80450d0a416405c915d090e0e94050833d07dd028602780450172121c147829107ae03143429069198a1a9c8ae90590142091491383f5023a039c0aa80a90fca3414139826502ce10743d3420f890e0e941eb83ee82ab06242ae89791e2902e60279079008b013c1eb86fd041e08bc0e48155051a32fc07583dd008a34943ed82e31fa2030405c86490456018c36782b7066a15b481b4155845e083c0508189009e0bbc55281550462331435383151d950cae310882c862b2bac1128a7085930b24189c8090f950bd60608cc085df083c39887d90142062489583e116462cc42ce813d11722ce2117c0a10f06287a0aac3d7041a0dfc37386ef018208bc1898154845f0dfc8e883a5200505560aa843b0dae1b9c60b80b9062a0214367822f25ed0a7e59c8aeb05ea29c2107c04f041e091414681c9197e01140f3907d1655091605082450bee0282107c20f162909163c189fe841f013c10780a107ae0bbc14f83db0b8e20b412281eb2706038c0bc81010172022c2558124853f0d84195829f13f10cae1e18ad10f761dbc55f8a0c85df02846288b7684ff09fc2c4420f967202845af859b16290286177820f0142275a163c33d04c502860278487074a1a1406282bd20b2489c83780a0841f013c1778023041e2a9496b8eab01360e04195420f809e0bbc011820f070240041d183a5177a0b1c93b8ffe858f0f5c3409390841f013c1eb82ef0046083c06091af058e0a341ec93290576087c196c5f920f63512163d1af009e030405d83d7058e0cac99d8bd902862ae40f5856d0e361e8c141832c858f013c1c28bed0d4e287c5b58aeb162a170434e867306c6)) (q (ReplayFast.packedGroup 6 0xf02199c66f002e11c2193c2c705de00820dec1c7037a149473342c783ba0b1c1fc8342858f0b1c19382ed0a8e2d2a193c53d09010b1e18a82c700410c5629e834285db164c2da82df9046173a163d32116650abe490834284ef1af46c5425b89aa11c2103c5c9093507960f3817302de03ac1ee8089011e112a0eec3dd004205269a785f2804320bc10381e50b921ccc010831b049607740a4828d018a412c1c68ef5064e184c384420783ca008418d824b03ba0a342438317040d079601081dd0636092c3db913707b20f4c14686fd0d59077625980208293068c2e4831b0496008441781490e5212cc18d824b06aa0084755828d018a412c38f4149851a0c5482c8685094a44da03cc77b16c90086417807904b60b1c18d824b07ee0d5498b81e51066162c3ec8401097616d42c983ff029209dc04286331c4a0574157802101aa077480787cf0a8e2c745a989b5137500867878c95192e38ec09091ad0a2a3c0c2128020855f123c3a942778cbe260404b80590941052616381e500f220cc3ec859306aa162c2da8ee50636092c1fb8dad04ee0abc7878123186610cc06a86331c4a05240ae8e7303ba0664807898d0a4226f2157c3f7091e0b7c06a80e90e8e18cc0ae8e2484ef197c157898083cb0c6c1258079262e3b9412d82c707ee0d542e48f1b0f1a0bb41998f0f03ca30cc3198e250292142478183351e4609dc13a84e1068d0cd621385930acd0cce176807904b617241aa82c70636092c98b878d192e169c78d8ee5192a0fdc0f280850665079632f8f23066a092412a8ed103ca3b0219ac9e9130e273c52842ed80f2096c2e482c70636092c3c684bb1e36325464b82ed01d20cd409281691c4a14148d643358636092c163807904b63c6c2e4878d05da03a464b85a7192a0fdc199c6331c4a117428042ed82460b7e236811c80f3172439885f30636092c163913724720f6423c85c90e6a0cd44c0865f07fe128484a8729087612ac03c833305da11ac16f812287ef0a4c0728445017a02b219ac31b0496172419a92390e610cd618d824b0b921cd423c82c706aa110439483cd07b244dc21d861d0cde197c00b83351c4a12ac0a883330526006c07483f705da12842d98957102e403c8038c0713d112ae36b843b0d7610045f3846b186204948108096866b10ec337801722fa48ec19a90a901d20fda19ac6d709760cd428291d888f320cc2e487310e52127418d824b24720d542e4855d0cbe3b6423c8f110942098412a8da503ca3ada250d1050546344223cc5b308f21aac40b92f113d112762fc85fb0c3111e64c1878313c90b1e16384790b92110418d824b247212c429180990cbe368c76b8f0704c2452224dc731058d11e61bc834284c70f64131447794d220621c8c4291f65094e2b792da84230bfc51a417b82f6094c6de417b9f2208446ea417981d60f74105817b02f211440b4839088df125c4e5444b8f8e337a220d1290e59105e1e3859303a50ade20b82b711e90fde091846f02390d5618d824b06aa0fd663085f286ab20bc2f985c906aa0f0629d85230e890d560e485c7096614ec1e0837906aa0fd47824093a31e024a1fac1c90b8e21f41e0c6fd06690d5654f85b306aa164c2e788190ee224a4622896487770a341e9939487230a4c79c437995ea186c9a4875a858f172425885231e1d036e06d844084970cbc0ff42078b921cc410341ff83fe17ca103c7d90aad07fe093824b040e07fc225857d07021724991858f104e112c2be880b18a62d92125c20703fe112c2be838100f61724991844b0afa163c4058c531435090e40c91ba841f048c090808302d107fe10383bb07ea049c121837903fe1cdc5ab41ff8702083c4058593058e14f42da93410b9e037455788190ee2205c80783c720ca074c05781fe848701ec09383f507761724121824b0aa21ca407b85230962394c7e780dd01ae1842125c007058e16d412581e10efa0f043b8879326a62b02121c3f50776049c40585930722090a1ddc3f5024e0c5c1dd859107ee149439b875b0976169c2a586ff0f6621821fbc5910b6a173c40b9007228e1bfa1ddc31707ee12041dd862f08ed0fde1fb80dd09020eec292831708f211dc43084bb0dae164c3b891d9026a074c1e38aae8903164c2da935687ef16d40f0900910ce11e41fb43bb8a960eea23cc54b0dfd11de39b875a87ef164c9a042439e96090c9a043f5840e049c03d83f507ed0fee044889a87eb0fd450785c907f61c0c2f7849c87f7288c1c0820f0b260fec409869d21b2125c505445b80ee07121fdc5930b66173c40c877113e20f1c0e981350702202c1e683ef074649bc1a043f5800e0fd21fcc53d14350fd64f883f512110fde093807b12f6152c2c985ef16d90fd62d98a55268d0f8690a851887830f2c1fb43bb8e6e27321d5c1250242015404b424b8596090e06e8960846321843394207824e081c1188b370496151c5a74231824e081c12182310756184c5b743ab877a164c2da90e501ba403c59d84970c0a2d4a1c8c53d058d08c60938b3d04620b862a38b1c846316441184243840e049c121824b139e14f42a382c7101626ea163c73716c9092e2c984ae8487081c09382430a9614f44d9880b1665090e2c98231a6820374596420780f6287403d8207140e184c511420780f6049c1c88231058e) (q (ReplayFast.packedGroup 6 0x1c03c42b780f226649a489cc855f0e2c04d42ab8eca05844d4417f80ae05fa14dcf4f083a0a46030811c8417034c2c981d30416034c18b8e170d290a262f789fa84ef1ae457b41e185a62b4a0eac175037d034e03c81d501a61f840f0932107b2282c18f8afc83c3075461d8b1c81a709dc0ea8ad703c201e42d983cf01a630b43d28a5c84ef07542e487310d4e3e820b9c1730c65092e2958e5a8273169c09c42438b6e0d92118c2b70045082e5418022840f03041dd42038636092a0e9c189105d070e438882c837b072c3b340d38fc201ea03cc07901a62a9a03cc07901a625649a48b4481a7034c2da85930a8e4d5a03cc079011e074c1c280d30b260f1c13b81bd0a4a04d4121407981a601e411881c314ba164c2da8a750d6a298c10585a714de15445338497040d070e11881c30b920a2457e82030e522f7c76042898462172432f87290caa3c8a127c119240108c60e980d300f2070c1e885a90cbe4c44118824f14ba07562c981d4849f080c1ba8eb91d823ac432a83eb0c760c7c56b42318cbe2bf452585470caa3c442a8823081a7034c2c98a0b03ab151c9ac407980f22adc03c810503862a3a03cc0d303aa0c5412782890b2601e2144c1d5055d093e4839349142107fe22d81c683c307fc50541d5862a07540f081d3049e0e142da8a6b0f4a2b941ec831e849f075418a81e1068614940e18277011e093a13bc5930b6a06f40e2813502ba447420b424f94d6080c1af8eb11e6e46cc9518d1c83c307841a142438b6a11dc2e742318b2616d42e78817200e4cd4589420f8cea2cf2103c59321b2174459d88171032120c3e487b283a7074c103420b8a5e4d620e9c1d305c20d0a0ffcb450e6e2b5a0b9c1cd02e5074e0ff81d30a8e2a9a0e9c20b03fe19a42c985b50a4a070c0e985d115fa125c586420b83fe034c2a38a0a83ff0bb406981c31a0e28020f2c76f0ee2403c803881908fe17420f0c1c30a7a2c420e9c3bd0b26070c40b8819103e403c3b887d70baa074c1f288e902ba04d41ad84cf0eee2a3a0eac1d501a607840828a1a83c3070c29e89fc83ab034c0ea80d30b2607842e785b1020a28420f0c8190ee23c9450d41d5838628020c6c159039645820b9c5a7055616220a0c5510976171c0ba851b231a192c0e486fd15c6110c054860d08e2082c1cc802c81a7034c078c5f301db154425d839481d7258434e893a81a703c45ec80eb01a603b42c981c30ad22a2455588291a6d03c607580d30b6605045b1853101e105069a48ab681db2a549a48b2681a703ac069896481d7034c61d85b30da603ac0e18bd9127e0db454240eb838603ac0768a8b26922c22076c5b30386149c9a581e1150d03ae148896881a703ac03d80d301da2f641978ab316c64b8c57040ed80f605040768231159d03b603d835d0b664d3c1d1817526a2164c45c840b026a149499580ed037d050603d814105122b3a0a0c81515660a6c57040eb81a6070c3c481e501d616cc2c9820f0282048c08e848f015e174484981d482832c1c587833d1601034e069807b020b3c943b8824281db022419240d38b1a079407585b301a6083c082818d02463c94247934481a7079c0b781730f1216cc07581e50b1a070c0ff80d30282093c0768f250ee21f443a040ed83862a2c0768b08828316341278b030282329a127c58d20ce20643b88f6f023906365ec81c316062c2429e8678820b04140a0885c820b093c03d40d384ee034c0e182df05d60b1c0828493031a2a4a163c1c305be0bac1838a93152e0b1c53c4307a5ba1dbc8038be1060e06360c68acc860f1a743cd42eb963e2a449718aca820b16cc2e5810510322b2c1938a7881a7070c16f878916422a5c59480b725ba1dd43f680d285bf01ec3c48af284ef093c0e182df028212dc29385af060e09dc58f8a9305d64b7213bc1c304ee0b7a082c5cb020a206458f8a93064f1dc496e4307959629e44258acc849f079c0ae824e85bf16bc0f08af0858f13bc25c42918b5e07844a142778ce61fec4304231964e09dc1184289952a2c9c1448b2e84ef29fc54a420f83ca079c075817302de07fe0b4811c83ef08ac82d90a701a107869848809066d07761fb820f01d205a4985801a8387164c18d81c3052207fa0e1cc3b038600840ee9321140d070e16f81e10636008416384c703120c9c1de81c319ee1f443b8838d03ee2de20e1c2df063600841638327077a070c26381890b262b041aa85d504ee16d4183860485bf0784010932106d507860e1831b00420b1c263818910160b7c1de81e1066a09dc1c6c5910b6a1fdc183889c84ef00840a787710ef21f4442d8e7f18320d6c13b433599ee1f543e685930b6a173c2a38b5283c30ef42da84c70b260d542ea81e11582228c51a804920a230fa16fc31b00420b1c990880b0b2612ec2a885b5029e131c0c48a9b167a0f2416f884f10b2403c7fb81df060f403c0f081f500910b7e83990e10d7a476459241c380420b1c19a9321029e0e0c047830706d616d42c983550baa05740e1852505bd0dae2c985b5071a0dac2e7438d902e403c6438b36860f008419a808f07060b1c0a785510386057418385d506ab403c3e78cf6860f008499082c710160d5425d85510b6a053c2c985d115362cf41e4838d23b20c1a1c6c6bd0e0e1d2c42743558b6a34aa19ac3270b92) (ReplayFast.packedGroup 6 0x90c589854f0406153404889ed1609090e13b82ec8407153c3ef41d387be074a0cdc19b15ee068c0268a0115fa440c0ae820316262c34121908d10c64c220cdc19b1352080c1554139895204e2101c19b13521c0c0268a010346080c57b9103249a000c11e915b1622142c28885a10dbd080e0cd89a903460d9c211870104ba1f420cdc04d1402080c4a383cb05e22bdc0cd8b130f122b241f389ef1619066e178819b15ed0bc60d1804d14020f2c13b8b1117b2440c44b8b12833709dc0cd8b1084ef01340788a008407068c0268a010b8a080c58882f125b1080e2cb827715ee0efc0d1804d14020a8456485f326a2154c06a8b0d040616f434e8b050ce610fc4308d910ee221443ce925b099240c213bc04d1402068c2e28bd9220602c4589815d05aa2014588404d809a09da155c71d1625013602683150be501360d1804d06ea2c62026c703009a2a3c77283070a424dfc589404d809a0aac04d404d86f22c640d1804d128e02c41b680d5024202bc3a7876f200e0c549848b1285570de458c81a3009a251c058836d01aa0484057874f0ede403c09187f103760aaa1bcc1a306eb0b0c586873715910db60d1804d128e3a443be88510ee202c43a780af024a1c2c33e866f244e09c43f24007800e331214fc007053d011600380448047001c0114081800e02021b5c007094d0d96003909886bf001c4704359800e25aa1a1c00716f50cf60038b76866f001c50f4335800e2ce2197c00713ad0cae0038abc8647001c5384317800e2daa181c00715d508960038b5e81af001c5b940b5800e2d42026c007162a0cac4d4804d162602d417885550bda2c34664877d0ee2035c5478eab062d035e0038b1517aa31a45828b1908d62f8a05acb1101ae02d456440d7809a2c4c181832b1352348406b87810efe40743df92d71496089417b816d06b102d6588804d16260c0c2cc8eab151e4cf4191876e809b001c58a832b135203f42e18553062a17a423e85a316322c1405a866515923aac067868d009a383a195cb0d19921df43b887e9065604f4588832f060e001c25d8b150b861c9c5f1866f1802123c5ee8b050b3a4b42197cb0d19921dfc84687810e860364589816309f62bf2195c007162a4e1c7628b19160a1c9c0ad8a8f064f0f1c5ed4323a01e3324586431797922b2218ac007162a1c9c183c00716322c541828b110d22493436289a90aa63c5c2a08afc860b18d41be4303800e2c54393907716310bc62f9800701e2280458a85550b42131c0c488b309760bc457b872716320f2c2cf85c10f664bc43be876f0606077a178c0f10d72280212ec6351621074e0e982771401074e0038af7162a0a8456481d31626153c076825d071226a457e8b0d0d4e153495741d3800e2c5427681d305db1c744d442eb847a4202170cb6720590b7e863827c85a7062c73942d19ce63a240c58dac856f36b431e8f1a85131f4421142458a8a19b2118c0b3016a28b2105c9e9209229d2104c3992449076e00381da840b4a6420e8f4f15da06fa101c5a3060907962cf80b721c219d421f88570fda11620e9c2a10362155457e8b0d083a1a9c5648535081e1a747db41a3800e2c520bccda91e3e3c5c5398ecc824f04347d38fe6821b1af47d38fdb0dea3e8a082c541262503be236927a81a7034c53686c7148d034e36286cb1499030e16892ea8153001c077407b800e0c8a03cd3810e0d00865298007800e01e4010400780f6034c0548007018631844208b1281a7001c50081a30187001c05480d3135102a603c80070152152c4d440a9815212cc2d9800726962a3a054c947000f001c2c980a904160d0c292807b018614cc2a48e5702761dc47ce88190d7a04142d38b4f097613ac01d81790b66174417881e51689041600380c3068602a42c98d551cae04142d9807b18c2286c0f28b64820b14cc6aa8b708187001c2c980a90416034c1a185250186169c08284bb0f66206416985b308de1742082c0d305a614bc4ea40c3800e355405480d313a5001e05480070686152c06989da8153001c1a180790a96151c25980a90d8e3e2468c898c81530adc47e40078686152c00380d30686151c4dd400780f2030c03d83d9068614c425983790a9616cc2598e170976001c2d585930dfa149403d81050392171c2c48a9f088611142e888190ee23d6c09a84eb080202a4228810d0202262c3258e7a820b16cc259859311f6162c3bd8a9f268e263a003c1d3000e08c44b493471325030e03c825d0b92299203dc5b300f6030c03c89a08187030c2d9807b824e2f1c03d40c3818608244e582030187030c03c8105040a16cc37f88670f9a164c093820b0b9e10041958e16840b164c47b869d153e4362082c12700f601e408240c3818608244e5820381fa0baa061c2030c26080c03c80c3048a42144ed420380f226bc2c98627135501e603c80d30965030e1058007018625a2093c12704062804102812705122f845c88860840b049c10280d312f5049e16f81270b6a2f1c16f820501a6268216fc20504060b7c39b867b16190b7e39b80d31395030e0e980c311e9081616f820512120b7e16f82e1096601e44d08c4f15bd0b8616f8d2104120bac807881705c2148c2e942eb896601e2170c54b13950b7e49d873712c10b4e06989ba858f259417f8ab6820b04144e94007862e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad47b589e71b890abe05c828f086210946f1428f886a10cc1c840b9817236bc21b842d1f5509963538264851315bc91b427fa2ea10220ccd18720b1063e9268b3c81cf039c0c7818b03323a120c7cda5031e363a12bc62904ad092e26f8b4e848b0c94889422589d2049a0dec3b104fd066e9798405205600b20cbc78f265902b614780bb015a111c34341518106022408d81190f0a0fea079c0f309be2d72079c151004608940798b6107960dbc7af8b5b0c6a21849728b5681e703cc11285c3030611f459240f3844a153c5ad852503062c940a88023032e2d840de80f2832f060c5928197044a153c2d287270335065e0c18b2502a2008c1128197037b05748818161141d065e0268183164a08940de8727032d06f60268151004608940de8a0f02760f0c3b2877d0ee236245ad92d516ba0ddc56e41bd809a08940c18b251472065e5b081511532008a0c1c19716c208940c1815100460dec21187010f9e2d6c80387210abe2e7445c84dd0099065e0c18151004608949268b5b0c6a0a220c1c19716b905f60be917d037a17ec20341518306089426f8b5d17b20c1c5078b6102a20c145ad418383062d745928197877a16e42b04183844a065c0268b25077a154c35c8a0f0f124d440c18ad901aa0da45ad80030dc2166453188b9047a0e0c12241978636065c1128b2504960c1c5b08bd911aa283a125cb2516ba0c344e48a0f06c608945d49102848b04d408981c683072c940c18197809a0c341b483bd0e821f3c40a8669059e2d74507878915b1060e5ab8b25167e0da41128555077a0f943e787d1200e200c0c18b6110164c245ae4183844a16842cf87b30c6a12d45ae85b71e2505462cf83cb1d321b144278079200e2d749758bd9141d04160228342805304142dc8359048a2424014896d09da28e44a8815112ca16942e28599077a092c295836910424c2438e8411009a4c4c43188fb087a1af48468c8909ea05740f583dd127602fc44c8c13123104161ac802912da0914484810514722542082c969020a060c47d4105848a24243c48104830705441874105848a24241ac802912da16942a9932d26a2123c06a8359048a24242e2802912da24ec1b4815112ca258407585bd111a3644494843f12ba416404886bd020905461ac8245121200a44b68151030625441b4819720d616f44b0419786b20914484802912da05440c183bd12a1060e2e2847c82a30d642aa88fb048a2424014896d0a9e28e40cb8950805305440148951055e25940c1875e855f0d641228909179e4b5447d81978e3a25a20a8c0290e061caa014c029009a1b1c15788fb06ee04ec2cf8854805300a44b2824512120abc47d8359220605742a280f280530d64014815125aa25a20a8c3590796167c014896902a2404c35e87070307213c80392e512c105461ac8245121200a44b49175091e12ec2d083cb17de03541ed85c503920ce40a881970e9a02ac4b080eb0d4e162435185bd25ca36445f4895d089a4012014c2af11f60d64122890906de0f341e5859f22062fbc02e84ed00f22ed401481830d7a0c2c094834506fe43d2157c24512120f6c157900100990abe122890917b2409c4b44245859a09141578969062a0f4417692d31275091618a824506b21c9c19842af855e23ec1ac8315048a0c1c198c8d512d90c56122866912a1080e0b086c704050c3e3b08964855f1eec122c359009a170435c8951055e25b402586d712ca24e44b4830711f604f412243078b86154c23e4203877e0cec51782030fa10bc62d287aa85db2f244b042cd92da0abe1ac82af12ca0c148bb8968855f0f2c155d0ed1fd50a76022872884ef0f6c394841484cb1cbc796425d930a09747bf84371f010976216842f1f15085e2a98216849317b48aa85e6842f0a840d8935102ea09941ca80e31062130c00d83fb03aa071401c83870c621e5c175851e8417105415741fd806e04920fccd7d102103ce1b780f28223154c13240f38d8a0b5c7af829d1085032e0b881472655017e943830f235500fe3ca8a0e802307340e580110192161c00d805f00aa00fc1ec83b105ca48e438288530e2100fe00880c90b0e072c0e6801b1492017c02a8061007e08ec16283df08da31c45c38c7b18da31dc08880ca819309240e581c90f2203a40708005006605a434d80c7004500460e580110f2203a45d840c798522e1c0c58c4280230e7c1ec83ef002e19bc12483b103960e7c06a83d900220b3438282bb018e07e49b681fd00be032410b8331015e443400b866f0aea0e7c38d81c91a22082a064c0170cde0ec41cf87e5057500460e681c901e60ec41ec805f00aa03241728b870022214c5cf8918849309241c2838103920f6432f804d04ba48445d6831f13d109761d883d905ca072c0e6805f1762006a124c3d9073e0fba121cb9f174e2e3c1248b928407157c94d41d38b3e0f120d1d26f22b9066e1ea87170d7a425c33785c30aa6008c2f5848f095a02c45968b33164a165496884d30fd501360d1804d1402066c58c81d314722bda0e9c1a3009a28040e989a903362c642d284df16261e2499693511592123c06a8203128e12a458688a91609080e0268a0103a626a426f8b130f122b2417c86a91619074e1bd81d307be06241c48b11031232d20e9c3df0346013450085c504ee26a41bd81d3128e) (ReplayFast.packedGroup 6 0x1e603c810d8e4e001a03ccb5302da2f645a783cb0b3e001c2e2910302ba409c03c8181154e2bf41c083cd0d7a440c0b783db056a2fbc2e28bd9039200245f68f6d0cbe050c3ab810d01560edc2ef8555191106064028201167e2d2c1c982d482db2d4c125872914164bac182886126622d2a06bc5c301ad00860108b530b3e0efc0038369184a22e45aa91e50d7a04d42f99013168100861de8181004205b44ac88730305008600381b9168a073c5a58761004226ea0e7c62f15fa0dcc8f241b982da418c3548b44836717140e48ae3008e1114200810082db05b40c0c6b9141505b61258b4502da26ec0bec367077a47920b6c00707be085a0abc36f05ae4c4c422855f09a1054e7f78fe90de23f8a09fd2d5049504ee27f8558820b039c01140dd8af217a206bc54f012100862e28021049502d620391e1080902a614480068103076c014407b879e196a016c247009900862a98090800f01ec19780070f060cda003c08100f60cbc18b8007060619cc43087710f6a29fc229832b0d7a020403d832f0c6e30741a1859d0041001e040807b065e314419e83170b7a001c1e1813b18c200a439088610ee21ed431b8bd3039e114c1a180f301661af41e883650059008682c80f2800f020403d832f000e0c0c010802901523144630833c81530084014810501020cd403d832f06c2080c19b400781020cd41dc807b065e0d841628317000e198a040c04d0102076c0148045015209dc19b40a980f61e0c1974081809a076c0148105066a01ec19789b50f9e401c972831680f70204014807b03b6013203dc0810052008403d833d01020f0c1868029015203741ad838507d60c8c2dc9309027e054c3d2931d10c621940ae8e9306060a0c3df874301aa0d4c18b822305ca1a4c24680b480f701ec5ec833701ba0e141918381009a020401480a907d617043d2831f060501ee040802901ba0d6c19a807b03b601341dc83e50f9e1f444f6900f0ee203cc79280d7062e0504664833680f701ec040c081009a0c340b6830301020604026408182fa011406e835b07060e043998323036602046748302810303741c08335020a0f2c022835b02fa055c1c181b307c61f3c803859f25ce289c36186bf06461ccc1af82c503720cac33880810cbe3f947ba82270c9e20e4972869e837303741c08335020a0f2c1ad8383036619641f141b3866a0c8c082829f05f60cac1e982d882af1a9c0ab85f282db03741ad8157067a04fc0ae816d03ce0cda0bec5f3008a055c0be872f060603740c0804d070647d495680071fd906060e9810482fb011406e8381070a1ca41918cdb04664b2c0bd4157820a03743c4833702ae0e0446a804c82af0cd408287890ad60cda0a9d177066d03762f980dd0606054c19a87890d720cda0a9c0dd04c60c0a06ec15301aa4d4419b80dd062d054e162800702ae054c02282c5201a0cdc5ec826482a700a417c833517b20cdc0a9900c82af054c0ab8bd9066e0b1480d886510ce407480482db03c61a9c1a78f7882af054c1628315008a00a40ed8335009a0ee41ae905d0b7a0c5a0a9c2c5000d01ee03d802882670ddc026412f9b861bb46c3412b81a21014018835881d312a415640d18be602c48ba40198032034205cc0b9055e0a3c1678de08033168400c83b10266176c1d98295052612a42248589019312ec2f940198b4204cc1ec93270542006406884a90bc6176c00480c9004603a491c812b01ce0464171826b0dc504ae2d08181202605f41ab91bd0f3103a6011824f01ce060481d80e902f9032609980090bb6178c15083d9264204ac12781bf038e40ec1f680c901d20edc1b1812f05ea061a095c3851019006600c84a901a345d42f9401987b2006406880e920420472068c3d901a20cb405040d180320f6406882a1215204cc095808b024a178c2ed83631cf617ca095c5a100320f64068815301ca00140998791025a04ac09285db0012162422485fb014104ae2d0801907b203440a98791025648e40028133023200248ba83b70dd20fb40ab82e504de138c1124157a42241ec87d822104f5054e002813307b20b8c1748cdf0242047411692390bb6022c3508153025a19aa068c147029a1e449618cde80330f6499382a10066416c068801901ca4d7466f923902a60e142aa808f038a41ec83e81f70dba0ce2099c0b101360f641f9839b02ae04cc2f68555037649ec0924133895219140ee85ed0aee06cc0dc813286c742f420f415787b20fcc105929d02ae0e6c150836306da0fdc2d184a90c8a006c98685771bb90db61b183d902ae0fcc1ce839b0542101c20292d503024a943c8907b05d10d8e1ec820b011600dc1acc0b10249055e1ec820b07e60e7404d815705c60ba41358123023a12a401982b7a0f6101a0abc3d9082a055c96a82a103020d642f684a902320adc011435987b210542718156818727a453580c314e9091e363835881bf326c06f824717190d663658b74868b1694022433b81e628d433a8a748673101c01d9012866304ec026431b880635f4315419386fe0d020c8c1931d463e5c0c88de083270c6c74e81931bad0c6e0ca819d1b250bd62a786890d6e39ea133c3d304ce0af210ac3d305ea0854133c26705710c563978aac861f3a7c6ec81931f310c2e23a89a085db299c94f89e8859f0abc2138df4859b)) (q (ReplayFast.packedGroup 6 0x1c1ec932720020b140cd838500da042c1e7828d00f617cc2e18849028e1a4400881bf0082344406981791cdd00461e7828d07b221241c281ad15da147466f929303e600440ed414782160f3c00383d920020e142f9806d033603f48ba8219035a0a7c0a34219851a06fc81d87e504320ae2085c00707b24c9c80080fd055e042c14a81b706ae46f42f985c322ea05cc2564295a02617ca085c2af070a01b400383d9264e40043488295033602fc07e8da910f6042c8b191411c210abe1c2806d000e0f64993900101fa06b414f81470d2236a443d810b132a38420a3c1ad070a01b400383d9264e40040cd8147029a17cc2e18047047a07cc8ad8c8f01ae21ea14fc38500da001c1ec819b052a17cc2e19175008e39ec11e864b24260d2c5274295800e4c9c800802c8453029c14f4219806e499a0cdc615000d063613f816f1ded05261eb819a81eb0e0c03640bf800e052407e8319017e08a42f985c50392154c9a7817526a20d343418399074a0ea407a838301ae05640df84392249035e2d084bb1cf6035c2c440f5a69e0ea41d2935102ea154c2e2888918ce071400d80f50156412c10c80ed031908a607e822905290aa61548a8105fa2902154c2f305ee28d2108c21106020bf454d4211842229420a4c3dd02910a86599830114d50a7e2308448853b0a746e782631ef90a7612582711b9903d605191410e9a03d2147c5c315c50a2614e84b083773d3c3768122836b175c26b416982ba440a061c799083d01b60d7800702d217cc18383812206013403689e911aa29d2036c1bb035e001c0b483810be6030c2e1806d044a05a40dd81af000e0e042f980c3212a0c1c32f8289097602c4348802d1a6a0a3c7c740c3809a0c1c2e1865f220639ec348802d0186089478f41698be6197c00385c3035e06ec0da819704321f9c018829f122a05a4236917f243622043ae840924de13042fc82a905421caa154cb89220a28d2152d10514490a8636782bc853f00c405a429784d605bc77c42198ade1e3c960883c8427168410c41978b860a24109819681bb15c406e4169800e06ec0418089035e06d497e85770952459414b816912220e1a14bc4a90bda4bf42bb85a30f821c3427592f2852b2944045c08b00510a4e2dc906a851f306c5d7406da582318a010c06d004101ce03980208507127c010427f8932008213bc541004109c6219802084df14dc010426b8a6a0082132c42f0041098e216802084bb10ac010425788520082127c4270041092e2128020848f10dc0104233886a0082113c4310041089632a802082e715440b941f986d247920dec3b30379065e2a9819683270f340c9415fa4f607e2056c0ad02bd088e30f910e81030bc4040420385860112100c0ad206d01261e580488183030424541ff8042434c12e4195832a0c3a0f3c543004101fe84b807f0e2505ce25d8799231605c40b941e38046155486941db851a0f3c1ec83b680e301c401041d388c22b8a0dcd0c71e9247ac36c8407030b00c48174113a28a001a03bc0770309022e18082f715a502160458085003503a6022811301d20f5c25480310371067e3c882e68333071c0c2802281d3011408984a9068a0f5c074831a826304b4098810481d30d141eb80e90e36011408984a90d020ce42f940e9808a044c254834507ae06642e285db212e03a41468297056604740ed81b883330664022811309520d141eb86fd033d0666022811309521bf42bb857f0b0613941fe4105837e04120b1c6a703c23f7a099c467089202ac08e405180a20082089c16303a604cc43a813302c6074c1a283d70e361a04089413382c604cc0b181d3008a0f5c04481b882c7074c0228199187904ce02281d3068a0f5c37e802301e6078c39381330e361a040b185d92246067e0de82ac82c70d141eb804503a6008c07981e30e4e04cc38d8289256d04ce02291750b3a01ac1a286d7009a0cc40999187228a3d6c3b9876d033e166c0b141e3808a074c1a283d70e2e461c2f6419da6aa107a0cac195033a128a0edc0c103b507760ff812483a7074c09241dba192013a0e9c1d307ae03041a280450e361a0413f85f283a718a409280c50182101a0b1ca0702c62cda0e7ceed1dce38bc774836b1da506566f581951b2906e68678257080d02060228080815b0d142d28080812700bc02d92c11e9e475c2e181b901260f4c1068095012e048497e8e0d0036054489e80ad0afe0afc631870d024d06e62f18553075d024e8ea85f9005e087c1388f4f0b86016c96087050126007c2f340938ae217843c7888502421c54049401f803e431c937845d15c505be207802082db206c0b68e19054e38820b6c2a505523d42049d0c1012501d603a8020817302e4010413f89f2159427b40d781561bea048c54d004101e62e184bb17ba3002010c021163a001c03c824b01ae05bc8ba4079827e073c03c8bbf169501e6003816d2206171403c8023037202420e7c00702da28e45a941818e4e2f8c33786fd0b86300422f801715c504fe003813f1b7e28e4505413f827e05b6505878302d904fe09f800702da092c8ba8b53249a2d2a09fc00701624ccc0038181027e001c8818079037315640c1c50b0005060600385c5012205be05884ac82db01e44dd4143a5aa001a03cc079261e092c003830700f24b5434886b11e61) (q (ReplayFast.packedGroup 6 0x176400342178bae001a107c54f000d07b62aa800683cb168400341e18b8a001a0ebc4a9000d06e62f68006836317a400341a58bce001a0bfc5e5000d03762f08006813b1774003408f8bb6001a044c5a5000d020e2d18006805f001c97e808f00da022401780831dce05fc7754083800e4bf4047806d0106069408d89151c8a431c5c4809d057a28d2041c007005e4bf404780830236037476a89151c8a431c77d816d057a097c51a40dd82360224047806d01ba097448a8e45218e101c75c8b89057a18a40dc82510f5a3c7a041c1a5000d00be8eb800725fa02240478083005e069616a80de805f001c210811b240e463c8ea828702c600bc4978b89057a0a920bfc25d1c863bb20b7c1c1037e023c036416982d23bdc1138efa82d3092c12e8f0682cb001c0c486e3033205fc69184bf0425039e00384a9036e4ad48d7800f01ce1a6c08e4163864203a443541338cce04ca076c25b25e5032e2fc8408816f001c1fa8ad30b8a02dc2d080cb01da07948ba854f0976006459e84a9041e0f84048836f0d4e0e2459a40cb816e2cdc135816300320fd40654163800e0fd42aa86e902c502de00380b7003206c41fa8165166e1074374816882cb001c05b8217003102de0038165166e2cb42de83f503c206245998ad303ce07b459e80e915360f1c142836f0b3204f4392886110c621943b8873d0eda40740eb80af016e03cc2548125024201ac06a82dd034905961fa84ed02dd032e0b28b2d03c20c4c06541ed803207949268b3283cb001c1fa87030b8a07242d0917525aa12ec24784a904422cb40f080f3226210f46c881e501aa07b454d42b5800e15ec1da85850b0215cc60482210bd10ace00385c30a9e035a158c6470523107c02d8290855f015c08e4101853a374412b8f7e81c7171c07183250202115a155cf3d03fb00c40fe42a3848e3e02141c28300510a7e12382271b9d0a5e6e98f8704e23e2a108c21100510a562a98006851b1cec203813f09cd069e48788d5123505860b08091034d095603a8d991b4e09546ce41f3851a1da41714043832207cc0ca82570086376a134c3091efd05461fa8a4081bb098c12e8d9d1c8a3b6a049c47304d100be8ea85f91e9e046c02d802f0546087c04b80931c1a154c06e815085070a0c07940db8122036a144c2a72399011642f8045096109ee2f1828884df1434145426d8bf213ca110c5e10921011602285e310bd086605084e70bf204fc009841e841f10ec36b92b683f337e47e5823304ae3f648e38fb683b7076c6fb41f39d463a9412b8d9683b7095c7da41d3a53206fa0dbd0cf030106ce11b818d8e1a4ada0c0c181031a09741328df6831b37941238fb48083170c84a8041107906066fe8fd704c63efa0bcc0f316de19d4557416f83c22ccc1648b3682d31a9c0f08b2d02de3f0a0b3c36925d1055e1328da2827f17ec1ff8448826b2a6c10780f2822b369412e8da081f33f741198fce81bf49ec1d0812480ef045403b40cb82de09bc09f40798a8a055a023c0df158a242a00cc9cb0032032c4d94019800e01e400c85e302cd006602389d500f2001c39389db01f200644e940f9800e0f2c83b889502d225ea00cc04713aa001c4e5801912f62fbc37682968033001c03c872713b60764610830b01f20ac400c4079808e2754003807912f604d43f889cb0052051c66489970efa1dfc05987710f7e1d3c5cd89db13a6012c36b8a31009904d600381350bae059e4e5804713aa001c2ac800322e206340688028826b01e44bd8007004619140148147132e272c0598525008e2754664877d0efe1dc4846906502de09b203cc04713aa001c01185a30b8a440c2f489cb218605bc7814047800e170c01181790c8a01e40238029028e25ec09a899702ce0c9a0bcc0070b86008c2d1817912f6072488180090006142c28892690bcd05e6003872713b60f2c18282ab13a5011e02389d3000e16642e180230c8a00a403c897b028e265c99e81678ede403c07c8e9080f3001c2e180230b46440c0c185e8808f01e4003854f0046170c2d185e913661cac00390130dae01341dc804680f3008c00384010302001c01189db00120c144bd81c9051e11140b340479396001c809854f036e008c2e1804d0b7a05e40d980470d121e644bd815d083e0d5c03c87270c4626ca0bcc023000e0ffc809804d22b601e4393906d1365051e0a38eab0cb9051e07b80db1c7503e64bd83490051034e1bd86c081970ef40fc402b9bf6380412e8de8804f01b40159034803f40041e683a320220d040a782e08023001c00880d30336007c00182eb070a1ba439c914b047a2e0407e9279004e102406589f70441007e00380d3070a2e0404d872700061ba46ae86af237a170c8ba90f30c7e007c13d40d3800600448fa8007033603f415486e9047a03e48e2830701a6032c84d81470cc20e041f5802d1e61051e15483cf017e03f480083ef005a01b407b887a81971ba418385c30b424b548ba84bb019616145d286a32261034e4498bad1481032e37484bb22ea4b542d083070b86162406983a3074a0fac065814703a6117c1044147879e44c491382bb014e29244ee40d38dd212ec2e185a10b1245d4183823d2002456c22e8338802300440cd80d30cc2042e175800281a7001c1ec932720020d5c8de800280f7404c7c688768023) (ReplayFast.packedGroup 6 0x75c0b1811b004205b408c90c704fa0af45d58b89146905b600c82e715be02c40be8ad282bf02445854135813a085c0814133842e0274006800b0892001401b41038c0217e4201840709aa003400580090892040a08dd16f03ae18fc32085f908060b6c2f9411784720a9201bc0070b1230240d8402183ae484c93d90c7006e46bc2fd81e50452008410b84d5018630242c440c3873e0ec409985fe8043075c09a811b01de046c01b81d724c604d40db927b242617e42fd8229018604c400c90c7022e369c0a98075004239547a98fb30fba1e1c41b8beb20f63f620a9c2631df504d690985fb045217e48d790c724f6107c184825b028612ec003839f076204ce15d905a818707940618cf319e2374c7c5826302663e02061c1e501862e546e88b9304ba3734099c41f0612019412d850d2315030e0f2824704ca33b467782691efe096c28680c28263075c0f6801c824f0b740dd8f0f1e06093c0858f22822b3c74784824f1df9038e25f855881bb433c06e80e3022a35f41078bf8822b07b46be40e381c60a0c08a80dd04f63a0c3ff8ef71b4609949328f071cd2062c0f140e381ba09ec0714115861203741078d7c81bf00b41988e7681bb19bc8638d7d256a433c31291af0ffe0454082800f001604cc093813101be058c00b841f01ba00746b04133821a0fb441a868c826312b4093412b9f1637441328f7e824f35f40f2826b0152063208ad2b50ffe066206ec0dd04f6023c0d9913081e3348c08240ef822a091c1328ef881c707f486740df82c645ba05dc25b110d0236036840d052a021c018830505b60024034402f84b60a5401780bb037101a612d87150a2201a2043c29500621024815822300da103411e8c41024d01b60368087020e023412d8295005e03341d092f301060b0c077881104b60a54017806d011a021c08380cd07424bcc20485f923aa020c16180ef24de05b455b82771df1033612f8143097612b4064c45d05d10306165802881770bdc04184ac80db096c14a802f00da22048bf406d8176096c14a802f015601b477340bb8446096c14a802f01563bec37b822304b60a5401780ab00623ecc81586f31f7102ae0189188814f02cc54d408985c61f4203ec27f005101a604181cd20bd017e12d916f05d601f201fc1a711fd00e68b782eb0ff100d6161829501060224346862504be33fc93b8035079e20d201ac25b049100ce01f8035052a007412d802f083e18040b1803302e205d4287805f10d2050c01c8069023a1c3c11481cd000d01a630780670156001a01cc28701ca183c2278006806b0a5400e825b005e463c20f85f902c6018c10f821b006a00e408e820903aa01a202fc175003a4284032830b01be017c8c7841f0bf2058c031821f043600d408e820900d307cc027405f833a463c13e80b1070e049a019c0a7003a018c185816f038a01a420f864b00be00cc0958386814f05dc0b7806915d901ee882833a80d30c2c031816f038a01a40a780b1070d01a600e830b0246049403080a3019a037a031c30b003a463c16f405f840a056412d81310a3900fe12f80de803b0c2c863803f0502007439d81ad060a17ca00ec30b0172431c01f827d0012017c0b78063003a0fd485685f901e2100a00ed0c704fa018c11d8069016a003401b811d1aa20b14116801c80d308ac0c384050262084a00ec0630302431c07e80b5003a01a40ff816b1d663adc1318d9880d301ec8de82da80bf0c2c33790cf02c608dc95a8133002e003c00587e3215a0fd403d818704b6139201fc30b007e03a402f82fd04060afc17c81f7256a05ba02fc03f061602e402f81b7030200ec11b81c705de0e1a02fc30b007e02e4337805f038e0e1c21d83fd0401017e04486fd0e763fc41b8803b09b60c1c1cf808f051a162405580a7023900fe18590c7007e066405092b50bf20604034833b00be08fa034c30b038a066409482bd018217ca01fc30b017200fc0af81e500d2023c07180bb002e060406491308177057c0f28bd7218e19bc15e9213017618a409f813502de136c27381bd073e0ab209ac66f035a36141c340e3861602c405c4069807e01a4185815f05c215dc0f281b70302053401b92b7042a4aca034c30b007e057c1708577218e02e433782bd1246045c9098037017618a483d8213061a428c0d6806923ea054a01fc30b01720d6c2f980b106161a340c080e3007e0cec8638a9d026a03cc0bc910507ca16fc02087d7179612d46638ac081c74d4407181750fc507de8e781f702390c3e8158126861b0334109430b805e088612d85f2800f088400340418082001a183c85f000d06d60da8006860b46c400341118222001a109c213000d0a3e147800681af035c003407b80f6001a181c495000d078e0f18006832f065c003430190ee001a05ac0b5000d04ae095800681a3034400342fd9472001a17dd30d000d0be61838006848b091400341398272001a124c249000d0bde3f3800685ab0b5400342f5860a001a179d2fd000d0bc6447800685d31a8c00342e588fa001a171c635000d0b8696c800685bb300400341f183e2001a16dc689000d0b66322800685af404c00342cfa206001a025c04b000d0b265f7800685874cb400342bf97c6001a152c84d000d0a16366800684d7459400340b18162001a12fd175000d096e2e1800684a3)))) (q (q (ReplayFast.packedGroup 6 0x402402481de816f01cc1128df4816300040e38031206902b612d851b24121472052c29503a9028611887b080ab015405040a39f8a3f5412b8e0280ab015412b82331df5028677b81571e0d018e5c58062811307a40f583dd069901ee2218445014a106400d40459aee0e2a019c559002f00cc13d81ed002e026403d8023050601146d1407b802e07b403d802900e2006203dc0170cbe07b404c8da70066094400b800904f607b404c80290802083c5c38da300ba093c07f86ed1b41017626a81e50b122f149154033802e07b401940559b4e093c6d040338032026401480711b59007602a801d0066095c70040559fa63ec41328df28067093c00e4017800a005c03d8021024200245e28005002e04840f6807b018a0eb41cf8be709c613843a88032802f01ec0f680550396005c070866f09c604e402e80c70031015603d8005001207b404481fd00a902260108bc48103083c0dd407b800a049c06e81ed03fa0154863800903ca008426a84070bf6030c28b858880670084068840109c6135427081ed0012015418e91ad018a0d1c00b8351186a338468b8ca100660ca41538a8480ab00141d54021800a0082019c3df03da0e3c002865f03fa07b4107800500f6025c0198055039d01ee002812704a2002409284d518ea46b203bc00503fa1022031cc09013a085c932803b09c6117466180370bfa018c09682950989019e0cd801880c700ec7d4404f8a26014c325828b009e107c00580b480a7020c22e826e809f086439d404580e200a2021c0cb0695003604e821708ba003401b84fd083a106c00a8a28806700140dd402184a2049a00ecfc1046637a2000c001003a3d3c085800502d2000400e8f4f0216001477c8f11049e3c1200ec00104b6007417983a0803b001412f4001800a00040914013802600746f4824b1be5007613882631f61004e7e78dfb04ae3ef2000c005024a00740d2825b002602e408991af0146035407e885322de197c321823b004209cc0228067058a013c14e80330002010c138824b1b6a05ac6f24043800a0a7475a804304c6014c6e2404f800a049400e80130172197c11d916f0c86214c8d780fd03f2013c7c28deb1f923da45b48eb4809f001409281fd003a004c05c8e43018a46bc07e810103b6018c153816b0002013a022c005024a007400980b90cbe08ec8b7864310a607f472180c5034a096c8d780fd0eaa00cc0fc80450202076c02782a700c736dc12b8f4c809f2abc551847b1ecd01160028f048067001407e829d00663ad402182631be237143288dee8087001407e8fad1bbe3ebc1448f64806709c4125812f1bce36d43288de480430014092801d0026077400c8077032206541258042803b0794041927a802700140d2825b0375001e003812a801f12ec02f400d83ca085c26a8036800b00140eb800d00620ada006c1d7000a0084006809d042e09ec081800f22a61a9420184d5192a19aa007c021023a00140eb90c70236003413d800f107e004c5f98045057a03f4162807b1dba383c75d8b971e390036010811d0236075c8638005001a003e908827c801b00140eb800d20f6100a006c021023a001441f811b001e004c0c0801d03ae431c15e80b1001a06645d5838f08760cea006c00503ae0032009c00503ae058c859400f80420ac2006d07b0141001e00382630545001e6e6825d1ba5001608d80070066007400c81d7218e008400280310076013c006800f009a004c5c48b8301ba1a34073811f0101004e0588a9b155e27c41de85bf0c2d003e010801d0032075c86380b101e6003c5c4859b1535003e00e801903ae431c031400d804200c408e800d002603ec01d800f003a00640eb90c7040e21a402680638cde0374073811f22d5013e01080050076046c0038033003a00640eb90c70062095400980b101e60fd405b804f02a2238c2cd8a35009a03a4133404fa15a09f2002c0210236001c0198013000a075c8638407080a433c2fd81e5057a2e2402789f103c20fd454080630f5e0c9425f803680c7045c497404f83ae431c01090cf057a2e2420385fb080a046c0038033003a00640588a9b03ae03cc1de859b009a02b41bd8e3f158239fc0448aba8027007400c81d7218e02c4010800b080a433c15e804f002612ec26d806302ca2e241ad8a9b157627c41de8e2880c7002c00a8245064a0aba009c04f03ae002c20281e50026101c314802109d6433c863800900c6023c1468c8318fe097463b40639e363c0c7918ee51c2a3b0409b8f28809f075c005840503ca004c203813f042e09ec26a8c95006d007601081d7003a04c414a8403080a17f42fd800f098a04ca019c0210521001e0eb8021026a001c326918f03ae17e408d801d0066100c050840705b600c40784033800e046c0eb864d0bf2100c8c781d7003a0b6c01980a101ca101a019c1e103ae04640f492a7001e101a003c11b000e0b140198019009e04640af404f800e0b140eb85f90042047403181c9009d018e0eb8601004204743d7811b000e0b1401985f908060284203806301cb2fe4082406384b6079425d80368067075c2fc8021003a0c2c14d8419023a00cc088804f809e101a003c1d7023605b41858063000e3444520400783ae1804010830b023a1ebc00e829b08320014019825b0bf203940a281050a1e001c0a1840282db) (ReplayFast.packedGroup 6 0xe9c014401d8336156200bd0070b7a1c8c0fa8656801b00041a6868301ae010a002c00101ed000e014800180020034932800503fa02d40018406801b00ac000805f001a13542ac80210afe002400281fd0b0603b4129809300b2034405e808501aa31ac1228007002e067c4f482ed08aa403200bc00d000200ac83d9122801b00740048021003e00140fe802b0002461c199801724de01dc016805f0032068c0068115235a2e0c55b8761153500b6000805f0ab20084041800503860bc4445805f003200040028057230643a48558193002a00b406f8e79049e39d2015c005003e007402a40218002017c12d80210189007e0008005010200141368076803b00141558017802e0002009c1e10111002e009801d000a002c12d82dd05b20e82005c05f00150076009801f002600ac00e808305f617ca00ec01d050a020c11081b0803b004c0cd801d0057032c2f9401d80123ccc64a845d013a085c0cd8469027600da00bc20f0be5004e009819b002e018c1688018802f004c00b8653003a00ac01c8653003a066c01985590a0e380a01cc23322e23f52019c2dd083500ae00b8653003a192c01582331fa900ae329801d0c96380a00bc0171c0200ac00b916f1c0100ae320863f0145005e00b801303360064744801323920b4a00bc01d0026005c1458fe8802f00742838fe88027005c009802b006600e47e982711c0100e612382271be500ce009802b01f237ea015d09f04b60b740bf808321a5005e00b8033002e00e401e802b048e098c7e0403d807a0024027403d9772091c6b34039802e380c1238fe8806700040048d591bf63f741328fbd095a014c7f14025801e006200bc0390be500461ad809a801b31dc641824f18f5002e06180c4800f494c0038019001a002c03a8225012237d2005d2530476005c00680070106002c235827b24de00448b680cf071e127403f40118476005c005926f04f6001c031846b057e339404d80450415002e929800d00160152006c23b000e00440068032802308ec32f80110476005c937802500620252012c0592209004612d823b000e0094008403380020262013c3cb077a2cf2012c0050131001e003823b0fca006e00d926e800f08ec32f819b0016001c012846d01710096003805f033608ec0348026800f002c003806900da066c11d80b0800f066c05c846b00be003c11d8007057a084200ac331003100360cd8032801708ec8d4823b00b6463c041800b000a017c000804701421194092400b8476016c8c78047001619bc2358463235e08d4006926f051e17ca006d18f0476016c6d882cd045e043c014400b8476016c8c7800b001a00a403980151b6201bc60f80971b7100568c7823b00b6347401e926f197a009416b85f2801b003411d805b231e3474909801524de00f410e8cbd004a32e400b820906020b5c2bb86ed253217d40f780c0802b0034909845d0476016c8c7804701061fd415e801508260b9c12d8ae30b1210242878529146500566d8823b055200a2006d18f0476016c2fc862d083e0d2c3fa8db1013e01941738015001a022c724800f059e036a00acdb1059a0424014400b801617ec89a400ba40a002c00a921904b6463c11d805b008e102403d824315c5028611d805b002e156493787f524d5025e0508097044e098440040a181420a5a04bcdc701423e2a02dc05b0155025604b805f012901be014806f00cd033e395817a815702ac018805f012d02a65a491be81430a7c6e882331f09023e91990511e6901b60d7802e80d306ac017405f8336000201fc0cf01423822017c02f007e12b4020c08d0be500fe0cd81970be5000e3758002805f066c185401f8be60a5403682f7081a07ea007c00f0be5004604181a4801f0a54008865f003e004432f8385052a017c8b786430986003c04382791aea071a00fd239003d004617c8011010e01b4206829504b6079400d84bb090a0c140d58878802300440348011005e0e041c287e505f20a545ec825b05aa02a43488041011e252401f408f852a0002008c2950022367476c82471db500fe0aa803e80d30014014405184b6100406e403b8a3e08f48cf402f805e006c034402f80a20a540e281c7025200bc12d803b029a037201dc03b02b101a614a81c7038a052c017805100d20c3a028c295038e18e4330402f8ae60ad4161401f8002465407b801f01d600440608e2c803f1a9c00f80111dbd007e000802880370bbc017800901a610040f68001029e079407180f5038202c402b8107003e023c22e846d0b12139425f886d00363ce43959239232a03da00fc1ed05de038c069808d1e9e007c02840e3829e07b40e383810e5600ba06ec06902e503260778da702a63c42017c01f03da053c0f282f7019203d40e9802e819307940f682f7003e40bc7a7802f9e363c8c12e8f02803f07b4064902f003e00bc2f940c98706197a00fc0d3029e07b481781c1016209d402b8347020e1b5c26c801f019209aa069c1ed000212b40f281ed00020a1406e843b029e09ac0548381030a3a9a024c049138e2ca40698a1280930394071897700922732072c9af0622280a071c37b06220a4c1df8a1881c3001425640d5898212f42ac40d18986038a065c3a1018f083c05d40c58ab20002061c005024d01262cf83cb0b76235483b93351842218443387710b9a)) (q (ReplayFast.packedGroup 5 0x1b440038a6b041a3194572867316c900b6005802d077a0dec3b08ab700fe01a42af8166805b002c599809b027a07443b9876d00470dbc007c0910079002e0c4809100e2003c2f94005805a0014005802300fa0244038801e804700b40028189001601140ec807d01220204011402d800a01c40058189008a07646d680811c750016005800506aa017a002c019004a17cc004800b00fa066c02285bf00be1e043a1802d01c2020c0028b33097601440568305081a0184244843d17f6010a002c00b005a0384046805f0efa1dc403e819b008a076413b869900b6013454d8033209a00140118e588067294432f8096805b002c02f877d0ee201f40cd804503b200d412f8b33010e09dc34c805b1bd639440268a9b00e600141e98cb114a1008e719827b1c61007e6d1827b1b49003e10780771b49002e0058b6f0046003c00f8019155e015c3b9876d00e20582005c00b0046012c15f810d00f601bc64a80e108be00ca005c00b0046003c00f8b65007200b402d403d80e206a201cc98f249a2ac2016c77910b62dbc1e58feb16c9002e011810d00160574016874b0edd00b6011800f003e1d943bf876d16ca00fc02d898e8047008c070846d003e2abc596804f008e3822011c5f304be007c5578b2d16ca013c023808e803f007c0168783004500b635c800f1659007e045801f0be6083c0338b2d0ec22d9200fc04901162074085801f18fe17cc596809916ca1d8400c808d007202840168148803f020c01e809104ee17cc05180c908da11745b2828f0c1e007a051c08d013a2712050cb6f165a158c5b2408b8606003c00c8b6f249a02842f9404982b62dbc0ad80a30106076402485f305ee022a024c3cb0b8207640c4924d00920bd40058b2702ba0cfa051c1d9001e1e0c04540a185ea2d9201fc071027a079c0d04003979a000a006c22100190006000803e813f000405440138002004a04ec001018d0176000822100b9026e053800281330004066407d800201f204bc0b7000502561508002812702fc001408b8002051a044c00123a501ce039800280e301c40014085844211a2040c0010d1501fe00082c680f708841784077800202ea03ac0010d0501be11082e480db1a5c00140698d1e000a032c9ed0005018e51b800280bf3324001405b9736000a02cc3970005015e634800280ab00048a1405380020262027c0b30005011e17f8002808b036400140438442162201ec221034900e61108083034a0024064850f24d100860ba8020806f09641268e4d0fa21af433780af0ee2132c1604033981206d2016c19b0fc500ae01781be8053066c0f84021833600bc0e2401f8002) (q (ReplayFast.packedGroup 4 0x5043c480a5001a00ea001c00300820062003c005000e020c005872b005100460e480048017000c00c4005800a001c503800519ee1f3c803800a801f000c0334007804a000e0018007059e072400a800f03120024008801d17f2017403180090392021407040118006001c16781830029001e007800700e200446d14007891e0054292800f00e2001a00ac00f012201c46d24011800a01f450b400f8312003c04e85f2801f00140078a1b0312014c048806b0006027c00a810d00221a645cc804d078e0dfc1f8820d13e10056002800f14360014007924d1445003e0c48003059200c4044400ba5ca285a003c01f1b59000e0058003001e0dec003801516ea2adc2cf8068802b0dec2cc8e5d0ef2216c3af80691581003e001800b031e2cca003c00703120dec00b8015001d005e1bd8299000e000c013800b004600b45ba80950b3e0fa43e787d10ee2214402c870b243a1afc361801716c900b672e8545027a1de4036885b0ebe29d2011c37b0006002c3b0802716ea167c01b83e4800f000c013800b0ed61db43b887d31b12108c5994003801600b40038b33027a008c3b58771000603cc82c86bd00f1008e003800b166604f40114007800e062400a837b08461f4c3b6800e800f00b4005876106f60f5c21187cf00ca401c07990590d0a) (ReplayFast.packedGroup 3 0xf001600240028003000e0034000400b800e002c761400984820022007c00700423672004c00700123aba006c00d0046005c00482b8801700142f9800f003a4962002c00500160e0c00c4009800a006c00540058026007c002800902b10036002800d00060152004c01f001a002400a85f3002200141594017874a005a011c399002d004e00a800b001e00aa002c01500260012010c015005e002a00fc00d00ea00762f9800b0f12001200cc5f3000a008400540178be6002c9a78004802b17cc0058175000900362f9800b26a20012003c00b01260012001c00f000a004400380090006002c2f9935102ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33176 : (runProg 6 (evenMask 217) (s33176,get4 s33176 0) p33176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z5243 u56 56) u120 120),Z883,Z883⟩,⟨(R u98 Z1756 98),Z6116,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2511 113),(R Z6873 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,(R (R Z4107 u56 56) u120 120),Z167,Z167⟩,⟨(R Z1041 u88 88),(R (R Z5427 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1989,(R (R Z6324 u16 16) u80 80),Z1989,Z1989⟩,⟨Z2778,(R (R Z7296 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z356,Z4769,Z356,Z356⟩,⟨Z1218,Z5618,Z1218,Z1218⟩,⟨Z2219,(R (R Z6488 u59 59) u88 88),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4942 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1451,Z5958,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6725,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R Z7654 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5305,Z934,Z934⟩,⟨(R (R Z1815 u97 97) u100 100),Z6158,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2552 113),Z7004,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4343,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1102,(R (R Z5465 u100 100) u103 103),Z1102,Z1102⟩,⟨Z2045,Z6358,Z2045,Z2045⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7347,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4802,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1316,Z5719,Z1316,Z1316⟩,⟨Z2240,Z6574,Z2240,Z2240⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7477 u16 16) u59 59) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4975 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1488 93),Z6000,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3528,(R Z7716 u59 59),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,(R (R Z5336 u56 56) u120 120),Z992,Z992⟩,⟨(R u45 Z1886 45),Z6220,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R Z4563 u100 100),Z285,Z285⟩,⟨Z1146,(R (R Z5504 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z6414,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4828 u100 100),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1354,(R (R Z5761 u100 100) u103 103),Z1354,Z1354⟩,⟨(R u60 Z2256 60),Z6616,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R Z7503 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5025 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z6038,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6807,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3578,(R Z7786 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z5385,Z1008,Z1008⟩,⟨Z1954,Z6280,Z1954,Z1954⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7182,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z323,(R (R Z4693 u56 56) u120 120),Z323,Z323⟩,⟨Z1193,Z5566,Z1193,Z1193⟩,⟨(R u98 Z2176 98),(R Z6450 u88 88),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2996 u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1416 27),(R (R Z5812 u56 56) u120 120),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2298 45),Z6662,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,Z7581,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5197,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6080,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨Z2475,Z6849,Z2475,Z2475⟩,⟨Z3651,(R Z7830 u59 59),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R (R Z5269 u100 100) u103 103),Z906,Z906⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6124 u88 88),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2517 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,(R (R Z4237 u56 56) u120 120),Z178,Z178⟩,⟨(R u29 Z1051 29),Z5436,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1999,(R (R Z6332 u16 16) u80 80),Z1999,Z1999⟩,⟨(R Z2782 u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z363,(R (R Z4780 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1227 u56 56),(R Z5626 u103 103),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2224,Z6502,Z2224,Z2224⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z565,Z4950,Z565,Z565⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5972 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6736 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R (R Z7666 u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z959,Z5316,Z959,Z959⟩,⟨Z1825,(R (R Z6174 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4385,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R (R Z5477 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2071,Z6378,Z2071,Z2071⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7383,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4809 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5726 u103 103),Z1327,Z1327⟩,⟨Z2244,Z6584,Z2244,Z2244⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4987 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),Z6008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3540,Z7769,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z996,Z5347,Z996,Z996⟩,⟨(R (R Z1920 u97 97) u103 103),Z6240,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7100,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4583 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1154,(R (R Z5517 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2146,Z6422,Z2146,Z2146⟩,⟨(R u60 Z2961 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z495,Z4836,Z495,Z495⟩,⟨Z1358,(R Z5769 u100 100),Z1358,Z1358⟩,⟨Z2260,(R Z6628 u64 64),Z2260,Z2260⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5031 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z6048,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6812,Z2435,Z2435⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1019,Z5398,Z1019,Z1019⟩,⟨(R u98 Z1961 98),(R (R Z6294 u16 16) u80 80),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2714 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,Z4734,Z332,Z332⟩,⟨(R Z1198 u88 88),(R (R Z5573 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z2182 98),(R Z6462 u88 88),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7436 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z525,(R (R Z4890 u56 56) u120 120),Z525,Z525⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3417,Z7605,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5204 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6088,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R Z2484 u80 80),(R Z6855 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3672,(R (R Z7842 u59 59) u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5285 u103 103),Z922,Z922⟩,⟨Z1787,Z6140,Z1787,Z1787⟩,⟨(R u49 Z2523 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z4313,Z188,Z188⟩,⟨(R u93 Z1077 93),Z5455,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,(R (R (R Z6342 u16 16) u59 59) u80 80),Z2031,Z2031⟩,⟨(R Z2786 u120 120),Z7311,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z372,Z4788,Z372,Z372⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z5634 u56 56) u120 120),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2231,Z6512,Z2231,Z2231⟩,⟨Z3198,(R (R Z7468 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z573,Z4959,Z573,Z573⟩,⟨(R u29 Z1469 29),Z5980,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6766,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,(R (R Z7677 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3800,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z983 u91 91),Z5321,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1835,Z6182,Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4407 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1119,(R Z5486 u103 103),Z1119,Z1119⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6386,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4816 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5733,Z1335,Z1335⟩,⟨(R u60 Z2248 60),(R Z6594 u59 59),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,Z5007,Z600,Z600⟩,⟨(R u93 Z1496 93),Z6018,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R Z6794 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3550,(R Z7775 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1000,(R (R Z5369 u56 56) u120 120),Z1000,Z1000⟩,⟨(R Z1945 u34 34),(R Z6248 u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2626,Z7145,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),Z4615,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1164,Z5537,Z1164,Z1164⟩,⟨Z2159,Z6432,Z2159,Z2159⟩,⟨Z2979,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z505,(R (R Z4855 u56 56) u120 120),Z505,Z505⟩,⟨(R u27 Z1374 27),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2272,Z6638,Z2272,Z2272⟩,⟨Z3357,Z7534,Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5037,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z6056 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6822 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3615,(R Z7806 u59 59),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,⟨Z1029,(R (R Z5408 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u98 Z1967 98),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2743,(R (R (R Z7200 u16 16) u59 59) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z347,Z4740,Z347,Z347⟩,⟨Z1203,(R Z5600 u103 103),Z1203,Z1203⟩,⟨(R Z2210 u59 59),(R Z6470 u88 88),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u60 Z3066 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z542,Z4923,Z542,Z542⟩,⟨Z1425,(R (R Z5839 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6694 u59 59),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,Z7614,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5218 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R Z6096 u59 59),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),Z6859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R Z5290 u103 103),Z930,Z930⟩,⟨Z1811,Z6148,Z1811,Z1811⟩,⟨(R u49 Z2531 49),Z6950,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u100 100),Z4319,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1095,Z5459,Z1095,Z1095⟩,⟨Z2037,Z6350,Z2037,Z2037⟩,⟨(R u63 Z2804 63),Z7323,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z386,(R (R Z4795 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1304 u91 91),(R (R Z5648 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2236,(R Z6526 u59 59),Z2236,Z2236⟩,⟨Z3208,(R (R (R Z7472 u16 16) u59 59) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z580,Z4964,Z580,Z580⟩,⟨(R u93 Z1484 93),Z5988,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u91 91),(R Z5330 u100 100),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1840 u34 34),Z6200,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u49 Z2588 49),(R (R (R Z7080 u16 16) u59 59) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z4535,Z270,Z270⟩,⟨(R Z1142 u88 88),Z5494,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6398 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4820,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1345,(R (R Z5743 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u60 Z2252 60),Z6606,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨Z607,(R Z5016 u100 100),Z607,Z607⟩,⟨(R u29 Z1501 29),(R Z6026 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6800,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3569,Z7779,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z5376 u100 100),Z1004,Z1004⟩,⟨(R Z1949 u34 34),Z6264,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7157 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z309,(R Z4643 u103 103),Z309,Z309⟩,⟨(R Z1172 u31 31),(R (R Z5555 u56 56) u120 120),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u98 Z2170 98),Z6440,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2992,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4864 u56 56) u100 100) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R u27 Z1386 27) u31 31) u59 59),Z5797,(R (R (R u27 Z1386 27) u31 31) u59 59),(R (R (R u27 Z1386 27) u31 31) u59 59)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6650 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3373,(R Z7556 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,Z5049,Z724,Z724⟩,⟨(R u93 Z1581 93),Z6070,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,Z6831,Z2467,Z2467⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,(R Z4083 u100 100),Z163,Z163⟩,⟨(R Z1036 u88 88),Z5420,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1978,(R (R Z6316 u16 16) u80 80),Z1978,Z1978⟩,⟨(R Z2757 u56 56),Z7280,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4744,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1209,(R (R Z5609 u100 100) u103 103),Z1209,Z1209⟩,⟨(R Z2214 u59 59),(R Z6478 u88 88),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z551,Z4932,Z551,Z551⟩,⟨(R u60 Z1431 60),(R (R Z5858 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),(R Z6704 u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R Z7639 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6865,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,(R Z5260 u103 103),Z894,Z894⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z6118,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u113 Z2512 113),(R (R Z6883 u59 59) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z4115,Z172,Z172⟩,⟨Z1042,Z5429,Z1042,Z1042⟩,⟨Z1993,(R (R Z6326 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2779,(R (R Z7299 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z357,Z4770,Z357,Z357⟩,⟨(R Z1223 u56 56),Z5619,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2220,(R (R Z6492 u64 64) u88 88),Z2220,Z2220⟩,⟨Z3158,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z562 u91 91),Z4945,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1453,Z5960,Z1453,Z1453⟩,⟨(R u109 Z2324 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z7655 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5308 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6162 u59 59),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2553 113),(R Z7007 u59 59),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4353 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,(R Z5466 u100 100),Z1106,Z1106⟩,⟨Z2048,Z6366,Z2048,Z2048⟩,⟨(R (R Z2835 u120 120) u127 127),Z7363,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4803 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,Z5720,Z1321,Z1321⟩,⟨Z2241,Z6576,Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4977,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1489 93),Z6002,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R Z7721 u59 59),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,Z5341,Z993,Z993⟩,⟨(R u109 Z1905 109),(R (R Z6234 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z7086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R Z4567 u100 100),Z286,Z286⟩,⟨(R Z1147 u88 88),Z5512,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),Z6416,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z483,(R Z4830 u103 103),Z483,Z483⟩,⟨Z1355,(R (R Z5762 u100 100) u103 103),Z1355,Z1355⟩,⟨Z2257,Z6620,Z2257,Z2257⟩,⟨Z3335,(R Z7505 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z615,Z5027,Z615,Z615⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z6042 u16 16) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2409 109),Z6809,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,(R Z7792 u59 59),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R (R Z5386 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u98 Z1956 98),Z6284,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2682 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R (R Z4694 u56 56) u120 120),Z328,Z328⟩,⟨(R Z1195 u88 88),Z5567,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z2177 98),(R Z6452 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2998 u124 124),(R (R (R (R Z7432 u16 16) u59 59) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z519,(R Z4881 u103 103),Z519,Z519⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5817 u103 103),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2299 45),(R Z6666 u59 59),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),(R Z5198 u100 100),(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R (R Z1628 u31 31) u64 64),Z6082,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨Z2478,Z6850,Z2478,Z2478⟩,⟨Z3653,(R (R Z7832 u59 59) u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R (R (R Z5273 u56 56) u100 100) u120 120),Z907,Z907⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6134,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2519 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,(R (R Z4239 u56 56) u120 120),Z179,Z179⟩,⟨Z1065,Z5437,Z1065,Z1065⟩,⟨Z2001,(R (R Z6334 u16 16) u80 80),Z2001,Z2001⟩,⟨(R Z2783 u120 120),Z7307,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z365,Z4784,Z365,Z365⟩,⟨Z1254,(R Z5627 u103 103),Z1254,Z1254⟩,⟨Z2225,Z6504,Z2225,Z2225⟩,⟨(R Z3183 u61 61),(R (R Z7464 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z567,Z4952,Z567,Z567⟩,⟨(R (R Z1463 u91 91) u124 124),Z5974,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2329,Z6742,Z2329,Z2329⟩,⟨Z3491,(R Z7667 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,(R Z5317 u100 100),Z968,Z968⟩,⟨Z1826,(R (R Z6176 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4387,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R Z5481 u103 103),Z1114,Z1114⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6380,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7393 u59 59),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4811,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R Z5727 u103 103),Z1328,Z1328⟩,⟨(R u60 Z2245 60),Z6586,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7484 u16 16) u59 59) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z593,(R Z5002 u100 100),Z593,Z593⟩,⟨(R u93 Z1493 93),Z6012,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3545,Z7770,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R (R Z5348 u56 56) u120 120),Z997,Z997⟩,⟨Z1924,Z6242,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z7101,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4591 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1155,Z5533,Z1155,Z1155⟩,⟨Z2152,Z6424,Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R (R Z7419 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R Z4849 u100 100),Z499,Z499⟩,⟨Z1359,(R (R (R Z5770 u56 56) u100 100) u120 120),Z1359,Z1359⟩,⟨(R u60 Z2261 60),Z6630,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6050,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2456 u64 64),Z6815,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,⟨Z1023,(R (R Z5399 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u98 Z1962 98),(R (R Z6296 u16 16) u80 80),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2719 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,Z4736,Z334,Z334⟩,⟨(R Z1199 u88 88),(R (R Z5577 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2185,(R Z6464 u88 88),Z2185,Z2185⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4894 u56 56) u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1421 27),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6680,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3433,Z7606,Z3433,Z3433⟩⟩,⟨⟨(R Z773 u80 80),Z5208,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,Z6090,Z1639,Z1639⟩,⟨(R Z2485 u80 80),Z6856,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3674,(R Z7845 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5286 u103 103),Z924,Z924⟩,⟨Z1788,Z6142,Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4314,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1082 93),(R Z5456 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2032,(R (R (R Z6344 u16 16) u59 59) u80 80),Z2032,Z2032⟩,⟨Z2787,Z7313,Z2787,Z2787⟩⟩,⟨⟨(R Z374 u16 16),(R Z4789 u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,Z6516,Z2232,Z2232⟩,⟨Z3205,(R (R Z7469 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z574,Z4960,Z574,Z574⟩,⟨(R u29 Z1470 29),(R Z5982 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6770,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3500,(R (R Z7684 u64 64) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z984 u91 91),Z5322,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1836,(R Z6186 u88 88),Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4453 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1128,Z5488,Z1128,Z1128⟩,⟨(R (R Z2082 u100 100) u120 120),Z6388,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,Z4817,Z455,Z455⟩,⟨Z1336,(R (R Z5734 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2249,(R Z6596 u59 59),Z2249,Z2249⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z601,(R (R Z5008 u56 56) u120 120),Z601,Z601⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6795,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3563,Z7776,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,(R Z5373 u100 100),Z1001,Z1001⟩,⟨(R Z1946 u34 34),Z6258,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2628,(R Z7151 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),(R Z4627 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R (R Z5538 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z2162 u34 34),Z6434,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2989,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4860 u100 100) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R Z5784 u56 56) u100 100) u120 120),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨Z2275,Z6640,Z2275,Z2275⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5038 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z6058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6823 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3616,(R Z7807 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,⟨Z1030,Z5410,Z1030,Z1030⟩,⟨(R u98 Z1968 98),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2751,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R Z348 u103 103),(R Z4741 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,Z5602,Z1204,Z1204⟩,⟨Z2211,(R Z6472 u88 88),Z2211,Z2211⟩,⟨(R u60 Z3067 60),(R (R (R Z7442 u16 16) u59 59) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z543,(R Z4927 u100 100),Z543,Z543⟩,⟨(R u60 Z1426 60),(R (R Z5843 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R Z6696 u59 59),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,Z7620,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5224,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6098 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R Z6862 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3762,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z931,(R (R Z5294 u56 56) u120 120),Z931,Z931⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6152,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z6951,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4330 u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1096,(R (R Z5460 u56 56) u120 120),Z1096,Z1096⟩,⟨Z2039,Z6352,Z2039,Z2039⟩,⟨(R u63 Z2805 63),(R Z7337 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z392,Z4797,Z392,Z392⟩,⟨Z1307,(R Z5711 u100 100),Z1307,Z1307⟩,⟨Z2237,(R Z6528 u59 59),Z2237,Z2237⟩,⟨Z3209,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z581,(R Z4969 u100 100),Z581,Z581⟩,⟨(R u93 Z1485 93),Z5994,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,(R Z7710 u59 59),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z989,(R Z5332 u103 103),Z989,Z989⟩,⟨(R Z1844 u34 34),Z6202,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2591 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R (R Z4539 u56 56) u120 120),Z276,Z276⟩,⟨(R Z1143 u88 88),(R (R Z5495 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6402 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R (R Z7406 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4822 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2253,Z6608,Z2253,Z2253⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨Z611,(R (R (R Z5017 u56 56) u100 100) u120 120),Z611,Z611⟩,⟨(R u29 Z1502 29),(R Z6028 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6803,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,(R Z7780 u59 59),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R Z5377 u100 100),Z1005,Z1005⟩,⟨(R Z1950 u34 34),Z6266,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7168 u59 59),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z310,(R (R Z4659 u56 56) u120 120),Z310,Z310⟩,⟨(R Z1173 u31 31),(R Z5560 u103 103),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u98 Z2171 98),(R Z6442 u59 59),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2993 u124 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4866 u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1413,(R (R Z5798 u56 56) u120 120),Z1413,Z1413⟩,⟨(R (R Z2293 u100 100) u124 124),Z6656,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3375,(R Z7571 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z5052 u56 56) u120 120),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1582 93),Z6072,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z6832,Z2469,Z2469⟩,⟨Z3642,(R Z7821 u59 59),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z4087,Z164,Z164⟩,⟨(R Z1037 u88 88),(R Z5421 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1983,(R (R Z6318 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2769,(R Z7291 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4747 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1212,(R Z5610 u100 100),Z1212,Z1212⟩,⟨(R Z2215 u59 59),(R Z6480 u88 88),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4933 u56 56) u120 120),Z556,Z556⟩,⟨(R u60 Z1432 60),(R (R Z5864 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),(R (R Z6712 u59 59) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R (R Z7641 u59 59) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5231 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6868 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z904,Z5263,Z904,Z904⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z6120,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u113 Z2514 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z173,(R Z4215 u100 100),Z173,Z173⟩,⟨(R u29 Z1044 29),Z5432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1996,(R (R Z6328 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2780,(R (R Z7300 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z359,(R Z4774 u100 100),Z359,Z359⟩,⟨(R Z1224 u56 56),(R (R Z5621 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z563 u91 91),Z4947,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1456,Z5962,Z1456,Z1456⟩,⟨(R u109 Z2325 109),Z6734,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,(R Z7660 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z5313,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1823,(R Z6164 u59 59),Z1823,Z1823⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z7015 u64 64),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4355 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R Z5468 u100 100),Z1107,Z1107⟩,⟨(R Z2053 u56 56),Z6368,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7370,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4805 u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1322,(R (R Z5721 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R (R Z7479 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z589,Z4980,Z589,Z589⟩,⟨(R u93 Z1490 93),Z6004,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3536,(R Z7728 u59 59),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z994,(R Z5342 u100 100),Z994,Z994⟩,⟨(R u109 Z1906 109),(R (R Z6236 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z7091,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,(R (R (R Z4574 u56 56) u100 100) u120 120),Z289,Z289⟩,⟨Z1148,(R Z5513 u103 103),Z1148,Z1148⟩,⟨(R Z2133 u97 97),Z6418,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u60 Z2958 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z488,Z4831,Z488,Z488⟩,⟨Z1356,(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),Z1356,Z1356⟩,⟨(R u60 Z2258 60),(R Z6622 u59 59),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3337,(R Z7506 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z616 u80 80),(R Z5029 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6810,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,(R (R Z7796 u59 59) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R Z5392 u103 103),Z1017,Z1017⟩,⟨(R u98 Z1957 98),(R Z6286 u59 59),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2708 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,(R (R Z4695 u56 56) u120 120),Z329,Z329⟩,⟨(R Z1196 u88 88),(R (R Z5568 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z2179 98),(R Z6458 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4885 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1418 27),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2302 45),(R Z6668 u59 59),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3395,Z7597,Z3395,Z3395⟩⟩,⟨⟨Z767,Z5201,Z767,Z767⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6084,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2482,Z6851,Z2482,Z2482⟩,⟨Z3654,(R Z7839 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,Z5280,Z920,Z920⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6938 u16 16) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z181,Z4247,Z181,Z181⟩,⟨(R u93 Z1070 93),Z5438,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2002,(R (R Z6336 u16 16) u80 80),Z2002,Z2002⟩,⟨(R Z2784 u120 120),(R Z7308 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z366,Z4785,Z366,Z366⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2229,Z6508,Z2229,Z2229⟩,⟨Z3195,(R (R (R Z7466 u16 16) u59 59) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z568,(R Z4956 u100 100),Z568,Z568⟩,⟨(R (R Z1464 u91 91) u124 124),Z5976,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3493,(R Z7669 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5318,Z969,Z969⟩,⟨Z1827,Z6178,Z1827,Z1827⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z244,(R Z4390 u103 103),Z244,Z244⟩,⟨Z1116,(R Z5483 u103 103),Z1116,Z1116⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6382,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2893,(R (R Z7398 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1329,Z1329⟩,⟨Z2246,Z6588,Z2246,Z2246⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z5003,Z594,Z594⟩,⟨(R u93 Z1494 93),Z6014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2382,Z2382⟩,⟨Z3546,Z7771,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,Z5350,Z998,Z998⟩,⟨Z1934,Z6244,Z1934,Z1934⟩,⟨(R u113 Z2616 113),(R Z7111 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z4595,Z296,Z296⟩,⟨Z1158,(R Z5534 u103 103),Z1158,Z1158⟩,⟨(R Z2157 u34 34),Z6426,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,(R (R Z7420 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z500,(R Z4851 u103 103),Z500,Z500⟩,⟨(R u27 Z1362 27),(R Z5772 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u60 Z2262 60),Z6632,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5034 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),(R Z6820 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3613,(R Z7801 u59 59),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z156,Z3990,Z156,Z156⟩,⟨Z1024,Z5401,Z1024,Z1024⟩,⟨(R u98 Z1963 98),(R (R Z6298 u16 16) u80 80),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2731,(R (R Z7196 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z340,Z4737,Z340,Z340⟩,⟨Z1200,Z5579,Z1200,Z1200⟩,⟨Z2189,(R Z6466 u88 88),Z2189,Z2189⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4899 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5830 u103 103),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2313 109),Z6690,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7611 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z774 u80 80),(R Z5212 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1645,Z6092,Z1645,Z1645⟩,⟨(R Z2486 u80 80),Z6857,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3675,(R (R Z7851 u59 59) u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5287 u103 103),Z926,Z926⟩,⟨Z1789,Z6144,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4315,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u93 Z1083 93),Z5457,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2034,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2034,Z2034⟩,⟨(R u63 Z2801 63),Z7314,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z380,Z4790,Z380,Z380⟩,⟨(R u93 Z1287 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z6520,Z2233,Z2233⟩,⟨Z3206,(R (R Z7470 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z575,Z4961,Z575,Z575⟩,⟨(R u29 Z1477 29),(R Z5984 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6771,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,(R (R (R Z7687 u59 59) u64 64) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R (R Z5323 u56 56) u120 120),Z985,Z985⟩,⟨Z1837,Z6190,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4455 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1131,Z5489,Z1131,Z1131⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R Z4818 u103 103),Z459,Z459⟩,⟨Z1342,Z5738,Z1342,Z1342⟩,⟨(R u60 Z2250 60),Z6602,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,(R Z7489 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z605,(R (R Z5013 u100 100) u103 103),Z605,Z605⟩,⟨(R u93 Z1498 93),(R Z6022 u59 59),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6797,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3564,Z7777,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R (R Z5374 u100 100) u103 103),Z1002,Z1002⟩,⟨(R Z1947 u34 34),Z6260,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u60 Z2648 60),Z7152,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z300,(R (R (R Z4634 u56 56) u103 103) u120 120),Z300,Z300⟩,⟨(R Z1169 u31 31),(R (R Z5543 u100 100) u103 103),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u98 Z2164 98),Z6436,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2990,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u78 78),(R Z4861 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R Z5791 u103 103),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨Z2281,(R Z6646 u59 59),Z2281,Z2281⟩,⟨Z3366,(R Z7550 u59 59),Z3366,Z3366⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5043 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z6066,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6828 u64 64) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3618,(R (R Z7817 u59 59) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4035 u56 56) u120 120),Z161,Z161⟩,⟨Z1031,(R (R Z5413 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u98 Z1969 98),(R (R Z6306 u16 16) u80 80),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2754,Z7262,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u103 103),Z4742,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1206,Z5603,Z1206,Z1206⟩,⟨(R Z2212 u59 59),(R Z6474 u88 88),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u60 Z3068 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z545,Z4928,Z545,Z545⟩,⟨(R u60 Z1428 60),(R (R Z5848 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R Z6698 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R Z7622 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5225 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6102,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),Z6863,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z932,(R (R Z5299 u56 56) u120 120),Z932,Z932⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6154,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2550 113),Z6965,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z4334,Z194,Z194⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨Z2041,(R Z6354 u88 88),Z2041,Z2041⟩,⟨(R u63 Z2807 63),Z7344,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4799,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1309,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1309,Z1309⟩,⟨Z2238,Z6570,Z2238,Z2238⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z585,(R Z4971 u103 103),Z585,Z585⟩,⟨(R u93 Z1486 93),Z5996,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3525,(R Z7711 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3824,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z990,Z5334,Z990,Z990⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,(R Z4555 u100 100),Z277,Z277⟩,⟨(R Z1144 u88 88),(R (R Z5499 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6404 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R (R Z7408 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z472 14),Z4824,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1348,(R (R Z5748 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u60 Z2254 60),Z6612,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),(R Z5019 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6030,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6805 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3574,(R Z7781 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,(R (R (R Z5378 u56 56) u100 100) u120 120),Z1006,Z1006⟩,⟨(R u98 Z1951 98),Z6268,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7172 u59 59) u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z320,Z4667,Z320,Z320⟩,⟨(R Z1174 u31 31),(R Z5561 u103 103),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R u98 Z2173 98),(R Z6444 u59 59),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2994 u124 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4872 u56 56) u120 120),Z512,Z512⟩,⟨(R u27 Z1414 27),(R (R Z5803 u56 56) u120 120),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6658,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3378,(R Z7572 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5193,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z6074,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,Z6833,Z2472,Z2472⟩,⟨Z3645,(R Z7822 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z165,Z4095,Z165,Z165⟩,⟨(R Z1038 u88 88),(R Z5423 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,(R (R Z6320 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2770,(R (R Z7293 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z353,Z4749,Z353,Z353⟩,⟨Z1213,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1213,Z1213⟩,⟨Z2217,(R Z6484 u88 88),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7456 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z559 u91 91),Z4939,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1433 60),Z5954,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z7652 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5240,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,(R (R Z5264 u56 56) u120 120),Z905,Z905⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6122 u88 88),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u113 Z2515 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z175,Z4227,Z175,Z175⟩,⟨(R u29 Z1050 29),(R Z5435 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1998,(R (R Z6330 u16 16) u80 80),Z1998,Z1998⟩,⟨(R Z2781 u120 120),(R (R (R Z7305 u16 16) u59 59) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,Z4777,Z360,Z360⟩,⟨(R Z1226 u56 56),(R Z5625 u103 103),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2223,Z6500,Z2223,Z2223⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7462 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4948 u56 56) u120 120),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),Z6735,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R Z7661 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z5314,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1824,Z6170,Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R Z7030 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4382 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z6374,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7376 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4806,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R Z5725 u103 103),Z1323,Z1323⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,⟨Z3306,(R (R (R Z7481 u16 16) u59 59) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R Z590 u16 16),(R Z4981 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),Z6006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3538,(R Z7730 u59 59),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z5345,Z995,Z995⟩,⟨(R u109 Z1917 109),Z6238,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),(R Z7095 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,(R (R (R Z4575 u56 56) u100 100) u120 120),Z292,Z292⟩,⟨Z1149,Z5516,Z1149,Z1149⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,⟨(R u60 Z2959 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z489,(R (R Z4834 u56 56) u120 120),Z489,Z489⟩,⟨Z1357,(R Z5768 u100 100),Z1357,Z1357⟩,⟨(R u60 Z2259 60),(R Z6624 u59 59),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3339,(R (R Z7511 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z617 u80 80),(R Z5030 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6046,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2421 109),Z6811,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3594,Z7797,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1018,Z1018⟩,⟨Z1960,(R Z6288 u59 59),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R (R Z4715 u56 56) u120 120),Z331,Z331⟩,⟨(R Z1197 u88 88),Z5570,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2180 98),(R Z6460 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u27 Z524 27),Z4887,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1419 27),(R Z5823 u103 103),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2303 45),(R Z6670 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3413,Z7598,Z3413,Z3413⟩⟩,⟨⟨(R Z771 u80 80),Z5203,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z6086,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R Z2483 u80 80),Z6852,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3671,(R Z7840 u59 59),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R (R Z5281 u56 56) u120 120),Z921,Z921⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨Z2522,(R (R Z6941 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z184,(R Z4274 u100 100),Z184,Z184⟩,⟨(R u93 Z1076 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R (R Z6338 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2785,Z7309,Z2785,Z2785⟩⟩,⟨⟨Z369,Z4786,Z369,Z369⟩,⟨(R u29 Z1261 29),Z5632,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨Z3197,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z569,(R Z4958 u103 103),Z569,Z569⟩,⟨(R Z1465 u124 124),Z5978,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2331 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R Z7675 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5319 u103 103),Z972,Z972⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨Z2575,(R (R Z7071 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z247,(R (R Z4405 u56 56) u120 120),Z247,Z247⟩,⟨Z1117,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1117,Z1117⟩,⟨(R (R Z2080 u103 103) u120 120),Z6384,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4815,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5732,Z1330,Z1330⟩,⟨Z2247,Z6592,Z2247,Z2247⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R (R Z7486 u16 16) u59 59) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R Z5004 u103 103),Z599,Z599⟩,⟨(R u93 Z1495 93),Z6016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6793,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3547,Z7772,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z999,Z5368,Z999,Z999⟩,⟨Z1940,(R Z6246 u88 88),Z1940,Z1940⟩,⟨(R u113 Z2617 113),(R Z7112 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4607 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1161,Z5535,Z1161,Z1161⟩,⟨(R Z2158 u34 34),Z6428,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2978,(R (R (R Z7421 u16 16) u59 59) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z501,Z4852,Z501,Z501⟩,⟨(R u27 Z1368 27),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2269,Z6636,Z2269,Z2269⟩,⟨Z3353,Z7533,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5036,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z6054 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6821 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3614,(R Z7802 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,⟨Z1025,(R (R Z5404 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1966,(R (R Z6300 u16 16) u80 80),Z1966,Z1966⟩,⟨Z2734,(R (R Z7199 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4738,Z343,Z343⟩,⟨Z1202,(R (R Z5582 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2198,(R Z6468 u88 88),Z2198,Z2198⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z539,Z4922,Z539,Z539⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2314 109),Z6692,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,Z7612,Z3451,Z3451⟩⟩,⟨⟨Z776,Z5217,Z776,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6094 u59 59),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),Z6858,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3679,(R (R Z7852 u59 59) u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R (R (R Z5288 u56 56) u103 103) u120 120),Z927,Z927⟩,⟨Z1791,Z6146,Z1791,Z1791⟩,⟨(R u49 Z2529 49),(R Z6947 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4318,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1091,Z5458,Z1091,Z1091⟩,⟨Z2035,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2035,Z2035⟩,⟨(R u63 Z2802 63),(R Z7318 u59 59),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z383,(R Z4791 u103 103),Z383,Z383⟩,⟨(R u93 Z1299 93),Z5645,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,Z6522,Z2235,Z2235⟩,⟨Z3207,(R (R Z7471 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z579,(R (R Z4962 u56 56) u120 120),Z579,Z579⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5986,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u45 Z2335 45),Z6772,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3503,Z7698,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3818,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z986 u91 91),Z5329,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1838,Z6198,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4519,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1140,(R (R Z5490 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R Z6394 u59 59),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4819,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1344,(R (R Z5739 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2251,Z6604,Z2251,Z2251⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z5014 u100 100),Z606,Z606⟩,⟨(R u93 Z1499 93),(R Z6024 u59 59),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6799,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7778,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R Z5375 u100 100),Z1003,Z1003⟩,⟨Z1948,Z6262,Z1948,Z1948⟩,⟨(R Z2651 u56 56),Z7154,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z308,(R (R (R Z4635 u56 56) u103 103) u120 120),Z308,Z308⟩,⟨(R Z1170 u31 31),(R (R (R Z5547 u56 56) u100 100) u120 120),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2165,Z6438,Z2165,Z2165⟩,⟨Z2991,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u78 78),(R Z4862 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R Z5792 u56 56) u103 103) u120 120),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R Z2291 u124 124),(R Z6648 u59 59),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5047 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),Z6068,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2466,Z6830,Z2466,Z2466⟩,⟨Z3619,Z7818,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z162,Z4043,Z162,Z162⟩,⟨Z1035,Z5418,Z1035,Z1035⟩,⟨Z1974,(R (R Z6314 u16 16) u80 80),Z1974,Z1974⟩,⟨(R Z2756 u56 56),Z7269,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4743 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1207,(R (R Z5604 u56 56) u120 120),Z1207,Z1207⟩,⟨(R Z2213 u59 59),(R Z6476 u88 88),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u60 Z3072 60),(R (R Z7453 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z547,(R Z4929 u103 103),Z547,Z547⟩,⟨(R u60 Z1429 60),(R (R Z5853 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z6702 u59 59),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R Z7636 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6106,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6864,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R (R Z5303 u56 56) u120 120),Z933,Z933⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6156,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6973 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4338 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R Z5464 u100 100),Z1101,Z1101⟩,⟨Z2043,(R Z6356 u88 88),Z2043,Z2043⟩,⟨(R Z2810 u56 56),Z7345,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4800,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1315,(R Z5717 u103 103),Z1315,Z1315⟩,⟨Z2239,Z6572,Z2239,Z2239⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4974,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1487 93),Z5998,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6782 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3527,Z7714,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z991,Z5335,Z991,Z991⟩,⟨(R u45 Z1873 45),Z6218,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),(R Z7083 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,(R (R Z4559 u100 100) u103 103),Z283,Z283⟩,⟨(R Z1145 u88 88),Z5501,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),Z6408,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2947 60),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4827,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1353,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1353,Z1353⟩,⟨Z2255,Z6614,Z2255,Z2255⟩,⟨Z3327,Z7498,Z3327,Z3327⟩⟩,⟨⟨(R Z613 u80 80),Z5024,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1504 29),Z6034,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),(R Z6806 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3575,Z7782,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R Z5380 u100 100),Z1007,Z1007⟩,⟨Z1953,Z6270,Z1953,Z1953⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7173 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z321,(R (R Z4679 u56 56) u120 120),Z321,Z321⟩,⟨Z1186,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1186,Z1186⟩,⟨Z2174,(R Z6446 u64 64),Z2174,Z2174⟩,⟨(R Z2995 u124 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z513,(R Z4876 u103 103),Z513,Z513⟩,⟨(R u27 Z1415 27),(R (R Z5807 u56 56) u120 120),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2297 45),Z6660,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R (R Z7577 u64 64) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z5194,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨Z2473,Z6848,Z2473,Z2473⟩,⟨Z3649,(R Z7828 u59 59),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z166,Z4099,Z166,Z166⟩,⟨(R Z1040 u88 88),Z5426,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1987,(R (R Z6322 u16 16) u80 80),Z1987,Z1987⟩,⟨Z2777,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z354,Z4768,Z354,Z354⟩,⟨Z1215,(R Z5615 u100 100),Z1215,Z1215⟩,⟨Z2218,(R (R Z6486 u59 59) u88 88),Z2218,Z2218⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7458 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z560,Z4941,Z560,Z560⟩,⟨Z1450,Z5956,Z1450,Z1450⟩,⟨(R u109 Z2322 109),Z6718,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7653 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5242,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1755 98),Z6114,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2510 113),Z6871,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33176 ok33176)
