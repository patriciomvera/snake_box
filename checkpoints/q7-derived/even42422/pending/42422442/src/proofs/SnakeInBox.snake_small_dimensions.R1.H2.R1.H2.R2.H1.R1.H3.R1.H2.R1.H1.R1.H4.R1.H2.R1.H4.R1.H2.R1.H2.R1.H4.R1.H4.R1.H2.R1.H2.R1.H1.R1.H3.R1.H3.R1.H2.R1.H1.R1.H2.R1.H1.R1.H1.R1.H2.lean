import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 91268994875406) (lf 57349)) (node (lf 7896026205551422750854) (lf 86871082516496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 7896161313535881281566) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 891797947900542990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134610055) (lf 3359103) (lf 134153572876356) (lf 10134610055)) (node (lf 99517413499013) (lf 85772107743256) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 7822239238048180518958) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 13288824902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787525) (lf 98966650249246) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189316623) (lf 7896125281440327368728) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750363153) (lf 7896071254737473241142) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310192311) (lf 129752774836272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 963875879145463872) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 112160655638556) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704851481) (lf 1130480481410842632) (lf 5704851481) (lf 5704851481)) (node (lf 3326231) (lf 639585917098639368) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597573) (lf 3375457) (lf 90169885884436) (lf 1597573)) (node (lf 828746454143238280) (lf 7379481334988652527632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 918833291573428268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205143287027277828) (lf 98965710725136) (lf 135255903092846) (lf 9740205143287027277828)) (node (lf 127005875364007) (lf 6420241640352802766872) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 7896125293534955274286) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960209) (lf 2097307) (lf 16040960209) (lf 16040960209))) (node (node (lf 17043571204103) (lf 864785697394393132) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071952929991475342) (lf 7526983236581629083676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 25502318652) (lf 936856485035114564) (lf 25502318652) (lf 25502318652))) (node (node (lf 117110136283283) (lf 963882476215304227) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 94568603549726) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 936833943771676680) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 891787497708060680) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 135249997512726) (lf 1409392645)) (node (lf 103914386137229) (lf 7527091316375616405520) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 738675561106538518) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490135177) (lf 98966986489880) (lf 13490135177) (lf 13490135177)) (node (lf 11745468587) (lf 95667712540696) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 1008906384169500726) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880243) (lf 1098968479434702884) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206245908618) (lf 918829992434565166) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308953267) (lf 7527055294175667142684) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 8265096213702441074752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249067233) (lf 138001997692998) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230220957885309060) (lf 1144030862041055299) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499755) (lf 900818892124389406) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 1130493675819008012) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 675616913140924428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 13153894448) (lf 7231862348606289805445)) (node (lf 319523) (lf 112159850332176) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 123156845821996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943819) (lf 1130537656955863062) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 878296495806578716) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 7896026202248525037592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301325) (lf 963882482523619404) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826975162455) (lf 1130533259983028262) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10035389090457605750792) (lf 116560313475156) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424759972) (lf 100066027552796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 123158993305676) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 138004547862632) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 5829873768000938803216) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 8265006123018195828766) (lf 2056347) (lf 2056347)) (node (lf 876579) (lf 1130534357749841932) (lf 876579) (lf 876579)) (node (lf 3547567) (lf 747674507178983436) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3375445) (lf 114358739402766) (lf 155655)) (node (lf 1677910037) (lf 810742500590714896) (lf 1677910037) (lf 1677910037)) (node (lf 12819292319) (lf 9371954882630858309662) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 85221681463310) (lf 7047258181) (lf 7047258181))) (node (node (lf 13355901063) (lf 3539327) (lf 13288407110) (lf 13355901063)) (node (lf 1368103) (lf 9371648634557661675544) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 7379562416274619760686) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 851995) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049477) (lf 918821190502998046) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810447) (lf 123155503644696) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724066449) (lf 7822320307239519846454) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001657) (lf 138005084799024) (lf 17249001657) (lf 17249001657))) (node (node (lf 15944596496403) (lf 13423108168) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 117658213859356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054011318296) (lf 9127026696) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3490077) (lf 639585920856735752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3514795) (lf 114359142055956) (lf 1597575)) (node (lf 101165338640520) (lf 7895990169053459496976) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 1008905284121002028) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 828747553519894548) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 918813493921603600) (lf 936849882931986480) (lf 10268778631)) (node (lf 12416508041) (lf 7379472332187444281368) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 117659421818926) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819116) (lf 90170355744804) (lf 17181819116) (lf 17181819116))) (node (node (lf 81604190059559036492267526) (lf 918828892922937388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 8264852999531353325596) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433491) (lf 7896107289032050409536) (lf 7852433491) (lf 7852433491)) (node (lf 210015244697710) (lf 1062957274601717828) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515703) (lf 810743601041883166) (lf 1515703) (lf 1515703)) (node (lf 9224371956932425629850) (lf 1130533257969762312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 108862657576996) (lf 4630683653)) (node (lf 990895282651873420) (lf 7379562399781945344016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840344261) (lf 109962706092076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 137998776008726) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2885804043) (lf 900803493189935128) (lf 2885804043) (lf 2885804043)) (node (lf 15772016811) (lf 9371729699350954491928) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 12886376512) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852564565) (lf 91269867372582) (lf 7852564565) (lf 7852564565))) (node (node (lf 9346855575561) (lf 13087653934) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 9371954901322555981888) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248821441) (lf 1130534361642156102) (lf 17248821441) (lf 17248821441))) (node (node (lf 47830836387863) (lf 5829855753602429288464) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1144013272002838558) (lf 1548459) (lf 1548459)) (node (lf 141302345490641) (lf 828747552983023628) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211577) (lf 9395634188) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 15838576688) (lf 2617319431)) (node (lf 1368227) (lf 117657408552976) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 8265105209906579554348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742797) (lf 11141341222) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 900827138327379996) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 7527136356769936703512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 14362771542) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798700558169410289718) (lf 1130537658029604902) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114908697059465) (lf 139650057355331) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 8265105227498765598796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 135250333057128) (lf 3326217) (lf 3326217))) (node (node (lf 100615985488019) (lf 6715317483540607893520) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 7822320294045380313118) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 698139315632504846) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 891789696731316236) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3293529) (lf 17181032462) (lf 548875)) (node (lf 31337759285257) (lf 7527046280379342618640) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 95669054717996) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1071941932995690510) (lf 7315693605) (lf 7315693605))) (node (node (lf 13745036271623) (lf 711647910458277904) (lf 13959495760) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 7084261376612771282968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 8265006131814288850990) (lf 4899512329) (lf 4899512329)) (node (lf 16040943791) (lf 16846258284) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 963857187447529502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328842871013457934) (lf 8265105198911463276568) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085524113) (lf 8265060179407863906358) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999134904) (lf 891813891691561016) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 46731190509573) (lf 963880277192015939) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 9371900838335818137628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130493675550572552) (lf 1810635) (lf 1810635)) (node (lf 3473695) (lf 101164197019656) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3228003) (lf 17181081620) (lf 1335443)) (node (lf 1286299) (lf 864790094165835792) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 100067101294636) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130512368053829652) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907717) (lf 9664225296) (lf 936857581124190278) (lf 9731907717)) (node (lf 11141415048) (lf 7895981166252251250712) (lf 11141415048) (lf 11141415048)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 17181802704) (lf 891802896575283236) (lf 17181802704) (lf 17181802704))) (node (node (lf 87420906365063) (lf 13087637548) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381430828) (lf 6715389547731715719196) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106334) (lf 1098986071620747332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108525670533) (lf 15033172003) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 7527055295275178770462) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1107970729612066824) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 936823496263729160) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 17181212708) (lf 11074084997)) (node (lf 157232243359758) (lf 8265006115321614434320) (lf 157232243359758) (lf 157232243359758)) (node (lf 125908377247941) (lf 9371846803936382615596) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 891797948437413910) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 963869286505037848) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531337228) (lf 1144019870549000256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443547861) (lf 1130511269750145062) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361898505) (lf 109963243708488) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 900818891990171676) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 116561655005256) (lf 7986667591) (lf 7986667591)) (node (lf 3195139) (lf 114359612014672) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371463) (lf 6715299469142098378768) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 7822239229252087496734) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1130512367516958732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 114358605185036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 2097200) (lf 4764852231)) (node (lf 1315106069726666786) (lf 5829873772398985314328) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1035945575395639430) (lf 918833291707645998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 2056240) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321394720907) (lf 10469531676) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 1144030865665278036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783975) (lf 107762541953072) (lf 17114783975) (lf 17114783975))) (node (node (lf 114358941237388) (lf 900825483422752832) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424767508531) (lf 7896071240443822080028) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510272597) (lf 123159530176596) (lf 6510272597) (lf 6510272597)) (node (lf 3162383) (lf 1130537662727225452) (lf 3162383) (lf 3162383))) (node (node (lf 118208171532423) (lf 9371648630159615164432) (lf 118208171532423) (lf 118208171532423)) (node (lf 499741) (lf 7822338308443889827870) (lf 499741) (lf 499741)) (node (lf 1876131) (lf 16845488142) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 7305793435686459179020) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 936826793187737614) (lf 1106053)) (node (lf 84122774184073) (lf 9371720687753653223440) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223011888) (lf 9371729710346070769708) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 1130538755930636302) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760533807327459983364) (lf 878296495001272336) (lf 16509747304) (lf 79791760533807327459983364)) (node (lf 12282290311) (lf 7822131139562495524888) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 8265042160611307880494) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 16846323828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980775231620) (lf 783720904101576748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 1130534360702631992) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719541) (lf 6715389548831227346974) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 882790748243132424) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 9127657480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3211625) (lf 107762206408726) (lf 872488965)) (node (lf 1286173) (lf 954862086713409552) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1071941933398343700) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 1143993478645571600) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 900819993112412214) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 1062939682415673380) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 98967723819043) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 117660629778496) (lf 134705007206597) (lf 134705007206597)) (node (lf 9408965512754617893054) (lf 140754334285892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822122132367603810436) (lf 17046683715) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 8264925058224903012382) (lf 12953526425) (lf 12953526425)) (node (lf 17114603743) (lf 698140415009931276) (lf 17114603743) (lf 17114603743)) (node (lf 3457327) (lf 7674485122781442850828) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 130853024677926) (lf 13221601413)) (node (lf 999903581552459926) (lf 7822320286348798918672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 137998776467478) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 1143997876691820568) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 7379517368183718068248) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 963880283500363848) (lf 112713566560397) (lf 112713566560397)) (node (lf 1103514964915290292) (lf 1130517866820010022) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44533509398541) (lf 1474595) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 1144013271868620828) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 7896161336625625464904) (lf 65426780905495) (lf 65426780905495)) (node (lf 3285391) (lf 1071971070926241872) (lf 3285391) (lf 3285391))) (node (node (lf 100615582834835) (lf 83572547584016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 137998105378828) (lf 827459) (lf 827459)) (node (lf 3408193) (lf 135249326424076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 108864805060676) (lf 9597689991)) (node (lf 11611185285) (lf 6715317487938654404632) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1144013273076580398) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 13153894427) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 1008895937198424092) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763625100) (lf 7896107267041817853976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 114359611818032) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 109961632350236) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272537) (lf 139653010145376) (lf 6510272537) (lf 6510272537)) (node (lf 3277077) (lf 76974940848136) (lf 3277077) (lf 3277077))) (node (node (lf 7895918115861830975622) (lf 6715326490739862650896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 116558836432926) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1130494775464869902) (lf 1892515) (lf 1892515)) (node (lf 3162443) (lf 8707754992490189996044) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 9529851918) (lf 90117)) (node (lf 1253401) (lf 7822131135164449013776) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 9371900839435329765406) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1130512367651176462) (lf 1876069) (lf 1876069))) (node (node (lf 11208351879) (lf 3383707) (lf 135253084520516) (lf 11208351879)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 7896026214343152943150) (lf 7047028807) (lf 7047028807)) (node (lf 1067481769849749676) (lf 16845946950) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293082253) (lf 864777994370547742) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060967) (lf 9371864807339775852568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513254010118275088) (lf 9371810780636921724982) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9372058511608756486326) (lf 138004547862576) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 1144019866924638272) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 7896125283639350624284) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510157849) (lf 698136016694919176) (lf 6510157849) (lf 6510157849)) (node (lf 3375389) (lf 7231763262812585050120) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138823) (lf 3408225) (lf 9932505108) (lf 1138823)) (node (lf 84122707067016) (lf 7527055287578597376016) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922748) (lf 12081004588) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 819734301515366416) (lf 135256305746036) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 810742501127585816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 8265060175009817395246) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936145) (lf 2097403) (lf 17248936145) (lf 17248936145))) (node (node (lf 25840603766799) (lf 864785690951942188) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 86871887822876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 7527172407557188288576) (lf 16309215443) (lf 16309215443)) (node (lf 25502253116) (lf 1130517868833275972) (lf 25502253116) (lf 25502253116))) (node (node (lf 86321931657349) (lf 963882476215304259) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 7822194193255813709854) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 1130517864806744072) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 936823494652854280) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 17181098006) (lf 2483134469)) (node (lf 846763051944411276) (lf 100065222246416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130493676490096662) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379382255801213173892) (lf 819738698689306648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 7822203197156533583896) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1144014372990861366) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 1130537657895387172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908614) (lf 918841538044854318) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308920467) (lf 95667980976156) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 9371900858127027437632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067201) (lf 1062958374113345606) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 1414163271698956314) (lf 918833290633904158) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1144037465621446814) (lf 747682759690207244) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195187) (lf 1153003977374351372) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3162487) (lf 13288128560) (lf 1105927)) (node (lf 352291) (lf 7822338300747308433424) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 139649520484396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1130538756467507222) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 783715955829489692) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421184014633310388236) (lf 8264961083723387158552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1008918478797406284) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826975162423) (lf 1071947981182058534) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10035389090457605734408) (lf 117659824472131) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759956) (lf 7822239228152575868956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 139651667968076) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 130852286480488) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834823) (lf 6346382602065745772560) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 1098963530625744908) (lf 942147) (lf 942147)) (node (lf 3178821) (lf 7305658327697637818380) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 9530310670) (lf 286727)) (node (lf 31337759301641) (lf 6715389541134645952528) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325175) (lf 6715398563727063498796) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 137998239596558) (lf 7047258149) (lf 7047258149))) (node (node (lf 13356032135) (lf 684626310546522128) (lf 130855172161606) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 6346391613663047041048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 1648386740300103782) (lf 1269864) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 112710479093893) (lf 10603749406) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 139648178307096) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 112162400469046) (lf 15101206733) (lf 15101206733)) (node (lf 17248985273) (lf 135250333057072) (lf 17248985273) (lf 17248985273))) (node (node (lf 46731190509587) (lf 13422362691) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 190221015138330) (lf 10402988040) (lf 190221015138330) (lf 190221015138330)) (node (lf 3522845) (lf 81372987424776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3539297) (lf 9932963860) (lf 1204363)) (node (lf 101165338624136) (lf 8264925050528321617936) (lf 101165338624136) (lf 101165338624136)) (node (lf 581699) (lf 1144013272942362668) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370119) (lf 918841536031588368) (lf 114356189265968) (lf 110511187370119)) (node (lf 12416491657) (lf 7527046284777389129752) (lf 12416491657) (lf 12416491657)) (node (lf 110514207752328) (lf 123156980039726) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973843152) (lf 828752501791981604) (lf 15973843152) (lf 15973843152))) (node (node (lf 9961448974183116652550) (lf 918841537910636588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365777) (lf 9371657643955939688476) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852433477) (lf 8265042170506912530496) (lf 7852433477) (lf 7852433477)) (node (lf 25636626550) (lf 1130533261996294212) (lf 25636626550) (lf 25636626550))) (node (node (lf 117108257235077) (lf 14362001443) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 6715398556030482104350) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1071941932593037320) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 882780300735184904) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3260781) (lf 114360215797796) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 7527136352371890192400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 7822320301741961707564) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 1130504671606538262) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5033287691) (lf 900803493190197272) (lf 5033287691) (lf 5033287691)) (node (lf 15771984011) (lf 900818891721736216) (lf 15771984011) (lf 15771984011)) (node (lf 12248998395249496195084) (lf 954868686199095360) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1675403390463279188) (lf 137999849750566) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 26939175854093) (lf 1008913530592428078) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 112163608428616) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 1130537660177088582) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447000599) (lf 6346364587667236257808) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 141302345474257) (lf 882790748511567884) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277113) (lf 101164465455116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3277175) (lf 15972810800) (lf 4764803079)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 9371909854331165917228) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742765) (lf 16845684774) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 918841536836894748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 105563317338136) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 15033860192) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783987) (lf 1107976778201088038) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697043081) (lf 12214362166) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 9371909871923351961676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 138005219033192) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 7084252365015470014480) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 7896107270340352737310) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 698140415144149006) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 936825693676109836) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 6125057700878335901710) (lf 286739)) (node (lf 1677893641) (lf 94567664025616) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1130534357884059662) (lf 7852564549) (lf 7852564549))) (node (node (lf 40133315338247) (lf 774698303698001936) (lf 135253889826896) (lf 40133315338247)) (node (lf 12282355879) (lf 7379409281792660979736) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 15973179502) (lf 17114718439) (lf 17114718439))) (node (node (lf 7526974222789667537028) (lf 963857187447791646) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 9371909843336049639448) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399313) (lf 9371864823832450269238) (lf 14027399313) (lf 14027399313)) (node (lf 16510779576) (lf 1130512370469748792) (lf 16510779576) (lf 16510779576))) (node (node (lf 83418980732527781374738436) (lf 1144024264971190339) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 9371954881531346681884) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 747682759421771784) (lf 2056413) (lf 2056413)) (node (lf 3490079) (lf 107761266884616) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3260771) (lf 891794097059708948) (lf 1597587)) (node (lf 1302683) (lf 900818891184865296) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 7822239236948668891180) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 936833944576983060) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499205) (lf 954842291477438480) (lf 110510650499205) (lf 110510650499205)) (node (lf 101166211170440) (lf 8264916047727113371672) (lf 101166211170440) (lf 101166211170440)) (node (lf 7181279307) (lf 9371900848231422787630) (lf 7181279307) (lf 7181279307)) (node (lf 7986913395) (lf 1130512369127571492) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 954857684640038947) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369121227842879504) (lf 94568469331996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308434414017740820) (lf 7896125303430559924288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445881521099734106302) (lf 1130537660042870852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136348821) (lf 15033720928) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 95668115193886) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 1130538755527983112) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 78074720927756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 11140464678) (lf 13221568645)) (node (lf 122606218043535) (lf 9371810759746200797200) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140266056) (lf 1130512368188047382) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13624270987) (lf 954846689523949592) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 1008905282778824728) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 918844287226576968) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 891803996086911014) (lf 16443547829) (lf 16443547829))) (node (node (lf 44533509398543) (lf 109963242963011) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447573) (lf 12080873500) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839052823) (lf 117661166649416) (lf 5839052823) (lf 5839052823)) (node (lf 3219847) (lf 138002668781648) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 7084234350616960499728) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 7896026205547059920926) (lf 1564827) (lf 1564827)) (node (lf 140752589668560) (lf 936833944040112140) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 9396092940) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 114361557975096) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 6346382606463792283672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 12081020974) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 12348489755) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 954848888546943004) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 9371810764144247308312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1008923976355545174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 138001863180336) (lf 17114783959) (lf 17114783959))) (node (node (lf 114358941237384) (lf 918839882200670272) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 139652204838996) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 1130537662861443182) (lf 3244303) (lf 3244303))) (node (node (lf 118209782210711) (lf 6346391609265000529936) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 7896125284738862252062) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 738675560569667598) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 882782499758440460) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1153029266276384782) (lf 1138821)) (node (lf 101715094462613) (lf 810743600102359056) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926222979120) (lf 819754099771097132) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 698140415546802196) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 783715955024183312) (lf 2097256) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 7895918115857467949080) (lf 15503646887) (lf 15503646887)) (node (lf 7047028745) (lf 9371846805035894243374) (lf 7047028745) (lf 7047028745)) (node (lf 140203773452463) (lf 16510050422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980976582788) (lf 783720897659125804) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131404458745999) (lf 810734804814512156) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 139650191573046) (lf 5839151123) (lf 5839151123)) (node (lf 2056435) (lf 1130538758749208632) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235091) (lf 13691805772) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 7084324430306089467934) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130511267736879112) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 135249057988616) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 108861718052886) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 1144013271063314448) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 7379562415175108132908) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1130534358286712852) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268844169) (lf 702645109250031640) (lf 10268844169) (lf 10268844169)) (node (lf 3154485291) (lf 7084333434206809341976) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 918834391621926966) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 1130533259848810532) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 98967724777518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 810743600907665436) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105599) (lf 936857584546742342) (lf 2105599) (lf 2105599))) (node (node (lf 7822230220957885309074) (lf 963886874261880899) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581241) (lf 9371729702649489375262) (lf 1581241) (lf 1581241)) (node (lf 15101321375) (lf 10403020812) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 8707502790911056789516) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 135251071254566) (lf 11074183301)) (node (lf 999903581552459918) (lf 7896107262643771342864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670170696942895236) (lf 9371864818334892130348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960523) (lf 1130533258909286422) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957888523) (lf 1143997876692082712) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 7527091320773662916632) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 1144024268595511368) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 91269867831334) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 1474723) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996881045) (lf 7084369465202851627036) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 9371900862525073948744) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 1130534362313244752) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 7822104113566684741648) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 105563719991326) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1062934733606715404) (lf 843843) (lf 843843)) (node (lf 3473729) (lf 17181016076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 114362363281476) (lf 10134560903)) (node (lf 15369347237) (lf 7084252369413516525592) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 7379517380278345973806) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 13154607172) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 1008913529384468508) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 9371846792941266337816) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 7527136373262611120182) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 138002668585008) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258007) (lf 7822320292945868685340) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839069209) (lf 8265105231896812109908) (lf 5839069209) (lf 5839069209)) (node (lf 3162391) (lf 630578717843881992) (lf 3162391) (lf 3162391))) (node (node (lf 7896026205551489900690) (lf 7084261372214724771856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 117658348077086) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 85221681004558) (lf 1990891) (lf 1990891)) (node (lf 3293515) (lf 1153030365653811212) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 107761669537806) (lf 548869)) (node (lf 13745439023113) (lf 9371657637358869921808) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 8265105202209998159902) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 936833944174329870) (lf 7315726437) (lf 7315726437))) (node (node (lf 13355835527) (lf 3408255) (lf 17181474884) (lf 13355835527)) (node (lf 125906229436549) (lf 7895909108658213191704) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528713) (lf 8264961095818015064110) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 13959913552) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 900806791724818462) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060943) (lf 116558433779736) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085556937) (lf 7527172402059630149686) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001717) (lf 130852286480432) (lf 17249001717) (lf 17249001717))) (node (node (lf 7748434236364146507923) (lf 918844286085726280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9371864809538799108124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549285556453179416) (lf 1130481580922486792) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3391773) (lf 7305550239107557474312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3473761) (lf 101165002326036) (lf 1204359)) (node (lf 101165338640532) (lf 95667175669776) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441922744) (lf 954862088592457772) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008066820014244) (lf 85222083657748) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9731907719) (lf 900799095143686160) (lf 17181868148) (lf 9731907719)) (node (lf 12416508069) (lf 6715389545532692463640) (lf 12416508069) (lf 12416508069)) (node (lf 114362699792580) (lf 9371864819434403758126) (lf 114362699792580) (lf 114362699792580)) (node (lf 17248919761) (lf 747687708499165220) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 7822131141761518780444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 208914994790460) (lf 107762542248004) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516339658901) (lf 1144026463994478659) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 8264916051025648255006) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 137997836943368) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 74773770403848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 891795196571336726) (lf 4630618117)) (node (lf 990878240020267148) (lf 7822239221555506102288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 9371810775139363586092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 747682760361295894) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 819738699561877528) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 900825490670551104) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 1107975678689460260) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 11677319203) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 7822203199355556839452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 8265105220901695832128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105569) (lf 1130533262130511942) (lf 2105569) (lf 2105569))) (node (node (lf 17044108140563) (lf 1144031961552699459) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564861) (lf 12080889886) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130494775330652172) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 90169349013516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 3211639) (lf 13959299120) (lf 1006706695)) (node (lf 417827) (lf 9371864802941729341456) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 11007123492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 98966986522652) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651596) (lf 9371765728147973521432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 1144026467618766924) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975031351) (lf 1130534359494672422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 123157382692899) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 8264961085922410414108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 7896161338824648720460) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 138004682096744) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879239) (lf 6420169578360718196752) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 548899) (lf 1107970729880502284) (lf 548899) (lf 548899)) (node (lf 3195205) (lf 8707610877302113878028) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 130851414065166) (lf 548871)) (node (lf 1677910025) (lf 7084324422609508073488) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 7379481350381815316524) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1062934733740933134) (lf 7852630117) (lf 7852630117))) (node (node (lf 7305658333200028598407) (lf 684626312694005776) (lf 135253218738246) (lf 7305658333200028598407)) (node (lf 10847144912193109418018) (lf 6420178589958019465240) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 7822284274044454305838) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493627318318) (lf 2056296) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 112711552835717) (lf 954849988058570782) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142049619144025096206) (lf 7896161310237346398232) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14027432081) (lf 7822338321638029361206) (lf 14027432081) (lf 14027432081)) (node (lf 17181884660) (lf 138005219033136) (lf 17181884660) (lf 17181884660))) (node (node (lf 15944596496389) (lf 13423370312) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076626847213796245654) (lf 139648446742556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 16845438984) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 82472499068936) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3162467) (lf 134150351650836) (lf 1335435)) (node (lf 237595) (lf 9371729694952907980816) (lf 237595) (lf 237595)) (node (lf 614467) (lf 7084369473998944649260) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 9663963152) (lf 891813888269008952) (lf 13490004103)) (node (lf 101166211170440) (lf 94568200896536) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699792520) (lf 139649654702126) (lf 114362699792520) (lf 114362699792520)) (node (lf 140753462198480) (lf 882795697320525860) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 87420906365067) (lf 11544059948) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622097) (lf 6420241642551826022428) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 9371846814931498893376) (lf 5704818709) (lf 5704818709)) (node (lf 25636626542) (lf 1071964473856475204) (lf 25636626542) (lf 25636626542))) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 7084333437505344225310) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1098963530357309448) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 7674737322161552801800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 129753378816036) (lf 9463472261)) (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7896107278036934131756) (lf 125908377215173) (lf 125908377215173)) (node (lf 197919140266084) (lf 882790749182656534) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9597722763) (lf 918817891968114712) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 918833290231250968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386380) (lf 963875885453852736) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443662549) (lf 1130504672680280102) (lf 16443662549) (lf 16443662549))) (node (node (lf 44531361898509) (lf 100067639058486) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 819754098697355292) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667603) (lf 7822338331533634011208) (lf 7986667603) (lf 7986667603)) (node (lf 3162371) (lf 1107994370387132486) (lf 3162371) (lf 3162371))) (node (node (lf 30238650327059) (lf 6420151563962208682000) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 7379517371482252951582) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 1130511268005314572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 107761535320076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3309943) (lf 16375513136) (lf 1543626759)) (node (lf 1466531) (lf 139647641436176) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 9371954890327439704108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 393243) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 10469269532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 17047126142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880279) (lf 1130538757541249062) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724123619464) (lf 963870381587324982) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 9371954907919625748556) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 1130534364192292972) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 7379400270195359711248) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 9371846796239801221150) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1130485979371716622) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 76972793659404) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 882783596853985294) (lf 548883)) (node (lf 3825410069) (lf 7822194185559232315408) (lf 3825410069) (lf 3825410069)) (node (lf 1441187618913452080) (lf 7895990184446622285868) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564517) (lf 1098963530759962638) (lf 7852564517) (lf 7852564517))) (node (node (lf 40133852274697) (lf 774708755769425936) (lf 17181573200) (lf 40133852274697)) (node (lf 11745419399) (lf 7526983234382605828120) (lf 11745419399) (lf 11745419399)) (node (lf 7047094345) (lf 109962840309806) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 16846274670) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 1008913529518686238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 9371954879332323426328) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206673) (lf 116560447045686) (lf 15101206673) (lf 15101206673)) (node (lf 17181884600) (lf 138001058168888) (lf 17181884600) (lf 17181884600))) (node (node (lf 10182981044251920580612) (lf 13690830883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 6420241643651337650206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 85221278351368) (lf 1810587) (lf 1810587)) (node (lf 3522847) (lf 108860778528776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 10066722838) (lf 7158066364012550996100)) (node (lf 1269907) (lf 918833289694380048) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7896026213243641315372) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 85222084116500) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268778629) (lf 954870333050617872) (lf 10268778629) (lf 10268778629)) (node (lf 12349390984) (lf 9371720692151699734552) (lf 12349390984) (lf 12349390984)) (node (lf 12175328511995280900106) (lf 9371909855430677545006) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7852679219) (lf 90170356203556) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938927759) (lf 954857684640227372) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 7822194192156302082076) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 9371864829330008408128) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099733975230) (lf 1130538759554515012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515701) (lf 7822203200455068467230) (lf 1515701) (lf 1515701)) (node (lf 14832738461) (lf 698136016963354636) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 639588116121894924) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 108862791794726) (lf 10000375941)) (node (lf 855771350710796430) (lf 7527172381168909221904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172896167502018) (lf 7822338316140471222316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 197919140249672) (lf 1130517865746268182) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7453250302387237781643) (lf 963853888912908312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 1144013271600185368) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 13423247432) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 1130512369261789222) (lf 16443416757) (lf 16443416757))) (node (node (lf 26939175837705) (lf 112162266251299) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 954862087518715932) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 123158724870216) (lf 7986667543) (lf 7986667543)) (node (lf 3227907) (lf 1062963871671484496) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 7379382255796850196496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 140752589652176) (lf 1130517865075179532) (lf 140752589652176) (lf 140752589652176)) (node (lf 3350935) (lf 129751768203276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 135252279214136) (lf 4764917767)) (node (lf 1315106069256880132) (lf 6420169582758764707864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120453701) (lf 954862088726675502) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 12349300792) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787531) (lf 954848888547205148) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674252) (lf 109961363914776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 1144031965176905814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 108862053597232) (lf 17114783927) (lf 17114783927))) (node (node (lf 114358941221000) (lf 12885426211) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424767508519) (lf 9371810766343270563868) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 123159664394326) (lf 5839167513) (lf 5839167513)) (node (lf 3457297) (lf 1130538762373087342) (lf 3457297) (lf 3457297))) (node (node (lf 118209782145159) (lf 6420178585559972954128) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 8265060166213724373022) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1130493675953225742) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 8707745985290935238668) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 140747018665998) (lf 1204357)) (node (lf 101715094462601) (lf 6715398548333900709904) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 864790096044884012) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 9932333076) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143286557491204) (lf 783705504496336912) (lf 135255768875116) (lf 9740205143286557491204)) (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 112161863598126) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712696983726) (lf 16846340214) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 98967590559788) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 6715326497336932417564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 7896161326730020814902) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 891820488761327684) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974297) (lf 7379472335485979164702) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 891797947497889800) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 17180983304) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 114359276273686) (lf 2483101701)) (node (lf 1279055281468424212) (lf 7084369458605781860368) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681115943860034904130) (lf 105564659515436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187435657) (lf 711652308504789016) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181033515) (lf 7379481339386699038744) (lf 7181033515) (lf 7181033515)) (node (lf 1053954476615417994) (lf 12215287862) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662515) (lf 1071946881670430756) (lf 16443662515) (lf 16443662515))) (node (node (lf 711647915559436422) (lf 819750793317302307) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 139650862661696) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249067233) (lf 1130517868967493702) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230218758660702340) (lf 1008922877850550356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 819754098831573022) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 16845471756) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 81373255860236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 17181229094) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 8265042144118633463824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 116559775957036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535279146) (lf 1130534358420930582) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 42333143932939) (lf 711654505380560924) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 100065759117336) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 13691682892) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975260759) (lf 137999850209318) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10035244958226898321416) (lf 1474627) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 7379517370382741323804) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 116561923440716) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 1130537660848177232) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301511) (lf 7895891089861657165840) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 1130533258238197772) (lf 843811) (lf 843811)) (node (lf 3506497) (lf 7305649320498383061004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 13154189380) (lf 11208302727)) (node (lf 12148056197) (lf 7379400274593406222360) (lf 12148056197) (lf 12148056197)) (node (lf 5436416071) (lf 7527091332868290822190) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 16845930564) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720901) (lf 1144021518205829148) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 112160387203096) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388905489) (lf 105565330604086) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204310421719) (lf 10402725936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 954868679756480547) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7896107269240841109532) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 9371909876321398472788) (lf 6510256201) (lf 6510256201)) (node (lf 3211543) (lf 7674476113383164837896) (lf 3211543) (lf 3211543))) (node (node (lf 7896026202252887867526) (lf 7379409277394614468624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12684992669) (lf 123155906297886) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283)) (node (lf 3375437) (lf 1153051256375050252) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 108861181181966) (lf 90119)) (node (lf 31337759301653) (lf 6420241635954756255760) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 9371909846634584522782) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1130517865209397262) (lf 7852597349) (lf 7852597349))) (node (node (lf 11208417415) (lf 3506559) (lf 114362497499206) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 9371765740242601426990) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 16846028880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552868493) (lf 900806791725080606) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841409253391) (lf 117657945423896) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 109963377180726) (lf 14027432137) (lf 14027432137)) (node (lf 16577896633) (lf 134150821412912) (lf 16577896633) (lf 16577896633))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 116558702215196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145536024) (lf 698139315229851656) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3473693) (lf 7674485120582419595272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335431) (lf 3490145) (lf 107762072190996) (lf 1335431)) (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 963869287847215148) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 137998641790996) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 918823943845543952) (lf 936839987327270950) (lf 110510650499207)) (node (lf 11208532105) (lf 7084324427007554584600) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 116559910174766) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140753462198480) (lf 1130494776941264932) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 25840603750407) (lf 900827139401121836) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 138001863475268) (lf 2089087) (lf 2089087))) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 9371720695450234617886) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1062934733338279944) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 7305793433487435923464) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 11006246948) (lf 2483200005)) (node (lf 990895282651873428) (lf 9371765723749927010320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 7527172396562072010796) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 85222217875478) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 864774695835664408) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 918839889180065856) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679253) (lf 1130538757407031332) (lf 7852679253) (lf 7852679253))) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 9371909865326282195008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105537) (lf 1071965573368102982) (lf 2105537) (lf 2105537))) (node (node (lf 30238650343447) (lf 5756068777307456864272) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1008905283181477918) (lf 1548467) (lf 1548467)) (node (lf 23623114832) (lf 85221546786828) (lf 23623114832) (lf 23623114832)) (node (lf 3178809) (lf 91268860657676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3228023) (lf 852016) (lf 1543577607)) (node (lf 1351843) (lf 116557896908816) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 9371900847131911159852) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 16845668388) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888517) (lf 900805692213452828) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238057828838834188) (lf 7379562404179991855128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 14228553812) (lf 121509793800333) (lf 121509793800333)) (node (lf 13798732086116386390102) (lf 1098969578946330662) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 114908697059469) (lf 123157383241824) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 9371900864724097204300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 134150821412968) (lf 3293449) (lf 3293449))) (node (node (lf 118209782161559) (lf 810733704497561616) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1130538755796418572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 1153012773467504652) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 135249460641806) (lf 155659)) (node (lf 3825410071) (lf 7379472327789397770256) (lf 3825410071) (lf 3825410071)) (node (lf 17114325167) (lf 7527055302971760164908) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1130533258372415502) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122313) (lf 702640711203520528) (lf 17181491270) (lf 1122313)) (node (lf 10847144907794593103878) (lf 6715326495137909162008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 7896071250339426730030) (lf 7047028805) (lf 7047028805)) (node (lf 17114718443) (lf 15838961772) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552966797) (lf 954849988058832926) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328842871013457958) (lf 9371900836136794882072) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 15101206729) (lf 7896125297933001785398) (lf 15101206729) (lf 15101206729)) (node (lf 140753999134904) (lf 882806692436803640) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 46731190542357) (lf 954873077803057219) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 7896161312436369653788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 738675560167014408) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 9127198728) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3195235) (lf 135249863294996) (lf 1597579)) (node (lf 253979) (lf 819754097892048912) (lf 253979) (lf 253979)) (node (lf 680003) (lf 7379517379178834346028) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 891797948303196180) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 10939924496) (lf 936856481612562500) (lf 84122371432581)) (node (lf 12349391012) (lf 7822194189957278826520) (lf 12349391012) (lf 12349391012)) (node (lf 114362699776136) (lf 7896161322331974303790) (lf 114362699776136) (lf 114362699776136)) (node (lf 17181819088) (lf 1130511269615927332) (lf 17181819088) (lf 17181819088))) (node (node (lf 96216999387275) (lf 11543273516) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 810742501396021276) (lf 35737416605713) (lf 35737416605713)) (node (lf 7852433429) (lf 112163071557696) (lf 7852433429) (lf 7852433429)) (node (lf 141304358953199) (lf 1130534361507938372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 1130537656016338952) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 891787499989942280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 135250937036836) (lf 10000343173)) (node (lf 157232243359766) (lf 7822284257551779889168) (lf 157232243359766) (lf 157232243359766)) (node (lf 117111478853765) (lf 8265042159511796252716) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 1130511268676403222) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 10201096216) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 12080840728) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 1008911881727639616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662517) (lf 882796796832153638) (lf 16443662517) (lf 16443662517))) (node (node (lf 26939175854089) (lf 105565196410944) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 864790094971142172) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151127) (lf 9371864833728054919240) (lf 5839151127) (lf 5839151127)) (node (lf 3187075) (lf 1130538759688732742) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 810731505474273296) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 891797947766325260) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 108861046964236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3342711) (lf 16509747248) (lf 2617368583)) (node (lf 1351717) (lf 9371900831738748370960) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 900818893198131246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 1269808) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136196747268) (lf 10940022812) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 846771849111306380) (lf 7896071238244798824472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 963886880570130516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880247) (lf 138001057775664) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 1008913531129298998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796951) (lf 7822284264148849655836) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 117661971955796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 1099008061853302892) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488007) (lf 85771570872336) (lf 100615985488007) (lf 100615985488007)) (node (lf 499757) (lf 112160789856286) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 10403037198) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 1062926485121531916) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 891790796242944014) (lf 77978150488493595035746308)) (node (lf 3825410057) (lf 8264916043329066860560) (lf 3825410057) (lf 3825410057)) (node (lf 175926223011896) (lf 8264925065921484406828) (lf 175926223011896) (lf 175926223011896)) (node (lf 6778560549) (lf 1107970730014720014) (lf 6778560549) (lf 6778560549))) (node (node (lf 9739988966106397196292) (lf 774698305241579536) (lf 15972810856) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 86871619387416) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 7896107279136445759534) (lf 5436416009) (lf 5436416009)) (node (lf 17114718383) (lf 16375513115) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980976582794) (lf 1144001175226966046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 1008921229187940496) (lf 117659958689846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17181868216) (lf 1071957876786708536) (lf 17181868216) (lf 17181868216))) (node (node (lf 86321931657363) (lf 13691543628) (lf 86321931657363) (lf 86321931657363)) (node (lf 171527639580696) (lf 810742501530239006) (lf 171527639580696) (lf 171527639580696)) (node (lf 1827027) (lf 828747552714588168) (lf 1827027) (lf 1827027)) (node (lf 3178789) (lf 114358336749576) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3178857) (lf 101165136543766) (lf 1089541)) (node (lf 1269899) (lf 12080775184) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1062934734143586324) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370117) (lf 963849490866397200) (lf 110511187370117) (lf 110511187370117)) (node (lf 12349374600) (lf 810743600639229976) (lf 12349374600) (lf 12349374600)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 7986896947) (lf 137999715991588) (lf 7986896947) (lf 7986896947))) (node (node (lf 96217938911371) (lf 1144008871808360492) (lf 96217938911371) (lf 96217938911371)) (node (lf 11289920813158002606098) (lf 7895981168451274506268) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112149942421) (lf 116561118134336) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099197104318) (lf 140750642962500) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 7895990176750040891422) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 7305550241306580729868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 114360350015526) (lf 11074117765)) (node (lf 999886538786652302) (lf 109960827043856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7822338331541218279556) (lf 7896125292435443646508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 85222218334230) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 7084369463003828371480) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 954873084245606472) (lf 130305886871749) (lf 130305886871749)) (node (lf 134705544077493) (lf 936839992360697894) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 112162266251331) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 1008905283047260188) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 139651399532616) (lf 65426781003799) (lf 65426781003799)) (node (lf 3260675) (lf 1130533262801600592) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301523) (lf 7526956208386795044880) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 85221547245580) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 130851279847436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 17181376568) (lf 4765048839)) (node (lf 12148121765) (lf 810733705034432536) (lf 12148121765) (lf 12148121765)) (node (lf 4899528773) (lf 963869287981432878) (lf 4899528773) (lf 4899528773)) (node (lf 15906726061) (lf 16845832248) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049483) (lf 963856087936163868) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 7822320290746845429784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1144037462735044704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 138001997414448) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 7527172387765978988572) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 139652339056726) (lf 6510272585) (lf 6510272585)) (node (lf 3195157) (lf 5239505895649074839560) (lf 3195157) (lf 3195157))) (node (node (lf 6715326495144419672198) (lf 810734804009205776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559197) (lf 9371864810638310735902) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 747682759824424974) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 1153029266142167052) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 82473304375316) (lf 1335429)) (node (lf 101715094446217) (lf 7084333429808762830864) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 900818893063913516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 738675560972320788) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277830) (lf 98966986424336) (lf 17181802604) (lf 9740205143287027277830)) (node (lf 100617059360903) (lf 9371657641756916432920) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 7822338317239982850094) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936173) (lf 2097179) (lf 17248936173) (lf 17248936173))) (node (node (lf 17043571204107) (lf 98967589773356) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176664260774) (lf 7084261378811794538524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 9371900852629469298742) (lf 16309199059) (lf 16309199059)) (node (lf 208914994790460) (lf 1130512371275055172) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108525670547) (lf 954875284275494988) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130512367248523272) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 882780298319101960) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 10067181590) (lf 4630585349)) (node (lf 1279055281468424204) (lf 7379517363785671557136) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926090784102505085681668) (lf 7822284272944942678060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 140754333892628) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490069641) (lf 783709901133471768) (lf 13490069641) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 7527055291976643887128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 963870387895713846) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1130534359360454692) (lf 16577880275) (lf 16577880275))) (node (node (lf 783705509597364358) (lf 918829986595848227) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 7379481341585722294300) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 7896161332227578953792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067201) (lf 108862053875782) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230220957683957892) (lf 1144030862041055267) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515673) (lf 864790095105359902) (lf 1515673) (lf 1515673)) (node (lf 14967038111) (lf 738675560435449868) (lf 14967038111) (lf 14967038111)) (node (lf 3244337) (lf 1153002877862707212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3228021) (lf 12348489776) (lf 13221798021)) (node (lf 303139) (lf 9371846788543219826704) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 117659287601196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 1098963531296833558) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 711654507528044572) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 7822239225953552613400) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 954875283268862028) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975260727) (lf 1062940781927301158) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10035389073414974177288) (lf 1597620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 6936804533563976614036) (lf 7527091322972686172188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 117661435084876) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 129752774836328) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 9371630615761105649680) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 7896071241543333707806) (lf 2056363) (lf 2056363)) (node (lf 876611) (lf 1071941932861472780) (lf 876611) (lf 876611)) (node (lf 3522881) (lf 8707601870102859120652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 130855037943876) (lf 13355786375)) (node (lf 15369412773) (lf 7526974227183351070744) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906480301) (lf 13288128539) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743109) (lf 774706001822973982) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349391) (lf 7822338305145354944536) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750395921) (lf 7822284278442500816950) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310323415) (lf 16845176880) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12013707411) (lf 954868679756505152) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9371846795140289593372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510256153) (lf 698134917183275016) (lf 6510256153) (lf 6510256153)) (node (lf 3277079) (lf 78074452492296) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551489900678) (lf 7526983229984559317008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 139648580960286) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130511268139532302) (lf 1990819) (lf 1990819)) (node (lf 3457357) (lf 1153003977508569102) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ea1b4c27d036a0d961b483c706c9093e117872b2196093a8ffc1e10b7e15a2812c1a70b66150a60ec3eb07de30720ffc217042640920fdc1ff004a07ea8b6c6f522d947f628791eaa3f700ac07c90e0a3f303948b9867105ca21ec3dac85b0f6947de316865086230aec18851f58c460a1a8f9c5370b5147c60668110a3df1a7435542a38812103415151ed880e0e1a8f5c7450ba547a60be81f8a3cf1f5442051e58ca2478e41b88710fda1182139c25f00860b7c13951e182fa06f28efc1b306c54776066813aa3b7033408a51d1833e47428ecc26923af191415151d5827e0b0c06682f68bab0eec21245d38baa16342e947d387861f843e951d38862187c22e85b30a7a42ea8e8c5b32175473e17882f90586044a124c231049147361dd841ca3970aac38951c9819a044a8e3c2370462044a8e2c51f0d85470e066813ca38309ac1618034a34b01ac8d251bf86ea0a428dec401083946ee31d8461885611828dcc42b00ee118a430c85510c146de19c83e2a36b09a43208600a3670a448d8c82d0ec146be04d87998f3246b64398762907720ec3dfc8690f7d46ae32791a9851e469e41688368f7721c43dd51a58856118404d91a38fda21c43b051a1893211fc6cf519f80a6116a8cec6010e361afc2d4519b87d2105a8ccc3eb0e3d11062148440a32f10ac22f51958f2e464e43887eca32316542d384eea31f097c139518d80f6030a8c5c2af056e0a5406149dd93ba27440e989c88d771c6c35d5189885218242458440a30f1dbc3cd46bb8d7616a28c2c60b008e09d28c1c609091e19423e3c3970f4621c43e35181a30205640a59008a3033ecc0a98fd0a2ff05f40dc517d83c216fc12e411b8b82104439b4117822e006c08d50db8812436a8bdc5b1088e13ba8bcc7190b7a1c0439a5177845e071c12751758a0e1ac28b9c3ef0ce21c8a213c3eb04b7171c20c882710521f7212cc23304b108f62ca858d04b50706116852f047906ee0dd801d0381109621383c5084945c602e84568ea7149401980250ad2159c321846c8ea3005c3a98750a2df198425e41438112050a89ac7190dd61cd42cb86c2a22f171c3968471910220820a1c4330ac6190c2384093881e1ce2048c6290ca5002603581550012418a005c60b04e500260aa8067206a00240aa814700d20194031900320a641ac18c800a801305540ab800920c9002e89586470866050c0f98470801310cc0aa8091012601a4035806320a6191c238915120ce152c24e862920c2002c21f8009208e149c295902320da05f402d835d037a445c0f39134a2db102c39945398a6a14e42d4443f801a000421f516b86820f8a8b4c5b109e5459e36a8712a2cb01740de516387d61062407c871106d1d663ac880f0b0945860be81fc8e731c6439c47cb90aa1f2a88bc64708660554049806500c6400c18c847120d6419c2b1906f222e13240059069208e0a943528714a2bf10c4133805f0069457628e85a8a2a7454c2c2515b8a4e16128acd1550ca12136438884ca2af384c70885a8a2ab449c41c47e98c46017c22c4193903e1fa2004c52d001200040c9512790e61e623d0c52d15ed1dde02d835d0379002e314860900160004893865101ca2104139875b8eb61e8206ac23701a910fe30486512226110a0c9c585087e202c43980e30eee064a8a9c83d223b2154407478da23a1e32235c43308d54546219846ca29f18fc323831ea28710cc8a1514da22237ea8a5c27900691d7e3ca85c70ebe20aa89dd13b0f1945263428322a28f20842e351178c56445a8a2c719054619043228738a287191c236514184d20a8a89fc17d03ed42fe2d790bea27b0ff4123513b9106208289cc1b1033e00d20d5c19b035600d289bc2c1064544d6831912b20a5091e2d98246a26716c42a05131886611c2897d11f0b8d44b6219864708e1446e118911aa25709a432382a2a2530fdc21147e78fce1dbe434876ea24f18a488b477990aa1de2424c8691091449643987e4a2470034000860f0ce6110442488690fcd44863c288228f6721e43d9511f90ee208a88ec88310e9446e2da83f7049144663f4881f0f3d10fe0068001087e16143f28873101543062da90c08e671c643995117801a00043048441222b1944889c7e510e620e2888c233046e04f2887c2c1063d44363ae887ca217035c33390fca21306d42298548a20f220443a510587721072881c3af218d0c9e1c883d7064d44060858248a1ff09ac13683e2a1fb0b0417a50fba1ce105a87cc7d90f0b21e43c250f784ee0fe417750f5886a10dc2d450f389aa16a2878c1870d8a150a877c4330c7e022423650ed867243ae16083f907c543a6116823ca1cf21dc3ec50e587f6438e0d290baa1c3092412283fb0379437e1d38228a1bb06b411550db8466077c12c50d98c3e116a86bc797105b21c43d141418282008c0a147df8ebe1f7a3a7c74f105a179a3dcc85b0f711ede44187b6a1ab05f401a50d38466096a868c51d0a8521de43c8876a19f1f5c866c8830f19432e443879390521e4a440c8831101432606b82f4875b0eb4863c3f3083943161fc82f0a187220444187d6a18308c408790bf87fa092285ec3e9045a0ca420c80e10fba08fc3aec75d0f11091e11881a7048d42ee1188246a17308b41f4823ca16f08bc12750b5818208aa859c3950835) (ReplayFast.packedGroup 6 0x3ac475985a8864f101c193439187ae0e42935d1132419490e8d3920ca45701bc93952218c5e0a3a906c6090c9d47e62629188a3571c5c35c87148f5b01c43d651458c361162884c747084944060788034a1c316ec86947f78e9210923d6d1bb0c760c043fb87ad051d220e3bc801690f3214434648738c8e11ba3b3c4870ecd21c611890e090d718bc8d548698c5e46a242dc63324551f1e03487c690ab01dc910484387de47e241ac269228920ce21892948fdb021c3f64831890649aa414c06524e5209e034922e903f10c4906481d80ee490a2acc42b0ab1002e12f800a903716c48844251845e094240cc5b5220109c612f827084eb097c13a423f845a08fa11dc22d047510f6214843c888b10a4222428b84c20a2a231c42b08c50a3e130828e851b098414647e1891e4a1a3cac7e10f291e2e3f0878a8f8b20a43e248019052209a3eac82910011da63ea87688f63207c3d84811903e20423fac81f0fe91ffe42d87fe8eeb216c3ba47c390f21f0a1e1c87907851f3e44187ce8f5f21543d7481790aa21aa15fc869057d201e4348806866f21cc19b475790e61d5a3b6c8730ed912d643884b48e9b21c43a6465d908619722f3c8350bcd205641985e68ff720c42f3458b903a162a3fcc8190b151f3e40a858a8f8b206c2c547c3902e162a25ac7f909691ec63fd84b487871f3c1e143378f860cda3d7c7c5066d0afe3d882be8eaf1ebc15f40178eae005a3aac755002d1d363a68016a4a308c492852998c7e11a2920c071248148c603b9230a47b121491e52038866480a151c269054547d613391f4a38b1c6c8e242738c2209ca8ddc077237545f6119917ca2df10d48b75171886245c285fc231217d061611a81848d871c6c36142cd84d60b32398c7190e611cd638c87348e6f1c6439b44bd886a12f2121c231048509161188244849708c4125428784ce0a1a22bc43108ad1176218845c8ccb1c74332446f886611ba1a2c26d0689095e119825684bb08cc12e42558466095294bc3f10e411166218845888ab10c422a52678c86499a8bcc40b22f1046e38c811aa257022c89547e988621fa2809c07100ee404a94ac4df08b1485e1eb83d10711117e316842b242e117a949c1d700694a460968034a51f123c91d42f98b6606f2179c2f307920be2946c6fb0e254a2e24f9150a417123c9055289818e04aa943c0492415488e03f90ed8c7e4542407d22308c10a463168291101e47da1a9c61b06a51f4620390ec8f131e241e188290fa11fb60be92868f5b1f543d647a38b1e1592148c26108561e8c3f6829108c60dac2a581fca50f0e140fe51a984c2024418191a8a357098418191aaa50b07f4941c02b027d024e2de8092a47701248c1911324151e0691d8780a503469c328527f803604fa93ac6090c5a47928fdc5b523f5482e2148609241547ce2159274a25b022c896453b8a7647ca221c429088549f6130829089cf098431784e6a4f718b4230522b84c24904185922aa4f3052404d51d7810e09a41c291d6a4ef00ec109809ca4eb154c231521384c2484a939c62f245d49c606785a8a4df1824314864ea4db055404d526b8c0e47da8f3c76923ce193a934d1e70ed1157e0bb820903a9156e2af855aa4cf10cc044856308dd20be34685e7109e21cc41747a980e61ea2932c5b10a85003e007812a88db10cc03f846c90a721ac42a8852802718c432b86e910ca21bc43987d5105e1e042f3801303a9211e43988468f8f0dd43e380a08ee321c43b8485190d22142931c2dd0c1e132492552618f760cca92fc02b0289216634687ad0faa216292ec7410b7217423e6c8830f9a0f0a92dc4050e86108a917c261245d48862a99220a4b31f543c05221885618ec91083732461152637d838c8a8b15142c785488fcb01dc3f252578df615aa22dc43108b548869108462a4ab1184929c12b0ee61fc2928c5b30489493e2cf85990ac91eee3dd87a2a49b0f2418e477b90e21dea405c3770dd1139e1b9829086a710c402c84e686930d4c1a483e28fcb18dc91080a184c202822c4c7e50a5a21cc4058588a497195c339524986b206ea923c5f70bf200d2922c2fb027d490e215837d0ab248c4910d2210fe9139e274845889b3139c26c85a88ab7156c2d452418c66118291fc6eb0c0148f60358636a4771f5443751bf90e620bc2f3486390ba18e64388862814318e48df409f813e00040505239885200fc22151618436458291bc7850f1d48d616483e2a35b46b43f25233807e467a918c2610c760a428d9c26104160dcc8d9809ea45f0c04147522d85f60512915c7f524420a3a914c05522fd18de21586370aa2118a913c411244b170412c484190821eb2911d1250fdd488640f87aaa43f1664276521d8c0a194290dc7690faa1fdc23052198c7a1c0c2fd869ca42f194490ad193106d484e181828ea33f10a4309852b088515b6219849f233d15ae2b585970ad948460459142a41f14742b4520d8d72187c300520b8a5a110a86cc43121b148161be920490831f54420864c8ab318dc2ac84628ecf47dc035883f013a0e3e40f8766871b0e341e7838ea41301340b291daa30b097c8c2520584c248123b9c8690ee5481e00e801903ed48163178073052111a621984688f5309840bb820706e60a440ea87a90eff21543bf5203810a11b2900c6f30dea)) (q (ReplayFast.packedGroup 6 0x516e2df81e104ad51662df81e104b1515e20481ef04a95156a269453a242171aa28c4650949513e085824a85d3167c2cc856885c70ba41e082e2a89b0fb4070823ea8970a4c190544981ae04740b853ff81764ffaa23c1a506c950fe1f38329287d4f2e1e483c5052a4f2aa22c0bb02e9510e3108286864b1bcc2de873486430c941e88320a883069c928541987f65062a1fc2bb05c950f6149838ca8771d04a1cc697285d50de0d38540a86b485c18f543383ca08a2a18c7df0b1550be2078736a85b16bc872542ba1861caaa14c1050489509e3a285cea84b1edc186542385760cac42154218a4a0612882c401220950361de940ca83f0fcc1d78420a83b16e42e7541b81ae0b82a0cc1a504854eee0c393baa82f100488154158702021c89f5149823a4522a09c3b10841497628585ad24b950462d59390a81f0a4c18f540d87ee1082a05c105223550262008422a80f19c43925405850e500e3108712a8031cec34b916ca7ff0efc15b53fd81764fee1d9822aa7f31a1439653f7853e47b29fac67d0cee18029f9c6c5252d0e8e1ff83a2a7e30ef43fb53978e8e4e5a9f7c27706760d7a9f5c0ff27d54fb613b835ea7d703cc01a53e986720d8a9f3c59909e54f968738720a7c7186c22d53e18db6070c1c653df85320e1a9eed0e70e454f6e2a1859f09e54ede3a293b6a7b3041c0ba53d7835a150a9e9c5af27a54f563a093b6a7a742fc85d805501ee065c01a53d18c3e11629e7c697081e0c7c0418322a7930ff49e453cd8a4206129e5c13306394f262d79382a78f02a411453c587e24f0e3338722a78306941b153bf84ee0d829dec51d0acd4eee3628362a773040c12143b98e8e0ee29dbc5150ba54ed60d68362a767020c01a53b181520ada9d7c3bb22114eb633f810705e94eae1ff83a508394ea62dd90daa74f0ffc1d28420a71f10349c753a58e56432c12853a38c8611a29d0c367273f0f5c178539d8a3a14fa9cdc1b321754e663f4853ea72f0ec421253958f8a221a9c9c6e50e554e462db85cea70f4e1c265538f826a43829c6c5ab0b9d0ee61dc8424a7171d242ea5389826a0c8a9c3c7ff0f0d4e16321846ca707040c124538187fe0e64863537f83861b6c1c5537d85260c729bdc5af04914de6044846aa6ef1dd43c853758c2e4c828f4c21923d14dce032814f012d4c7e108931f0f32027a86ac08121a94dc60be915ea6df18ec147536da64205548d7434582fe0d12975c08325d5497e040925f04014dae01e8155235e4d4a004c09d0012027a9b4c60b0c9d4d9e04290eca6cb00ec93b91ad2415184e2988612a6c718bc32851838c5e460a9b0c60b007a4d7e97b8762a6bb00ec248930aa6b712642eb533d8c464cf2977c61725dd4d6602c8456a6af00ec1088766a6ab158489853538c164c829a8c62300be11729a7d30d013d4d3604d930d871e4c329a5c62d090e00f49a4c60b26754d1e01c91a4a68b198c1665343807e02729a0c60b0c52456499052798072019493c533f82fa0d540de533d80be116a99dd1e701354ce610b809ea66f127441953358c52479286cc05d21b120ce02c8832a42718d490953338c6a209a998c61708814c9e31a803902924c9a997c61504e918ce319803902ae4692996c4b70cc94cae19c838aa60314b498053298c6a01a40a893278616490604d91b1051d026603292412346026293fd27f01854c9623f864ea22b4454220532380f2059406692eca643010c16c918ea63f012413a531d80e60dcc93e5311809611e49888274a6374bdc41c53198672101c1c5483b866620ec2eb53178b1a15a298ac3f921f94c4e0ed8184a623449c41c91f6a61f191c945530d907e175a985c52d08854c26025860b222a110a983c6d50a894c162479300a607083c4ec53018c2e463c88c8442a5ff296c4ea81c913f94bf619489caa5f70f4417a475980ea154c3ac87f2a5f3182c8ac52f7a24e09d297ac1a525e70fec2da90baa5e3012c305864f107244948938441231e12fc1679208a5df012c13a52438c5e490a27bc06924ed13c6278859109ed4abe41692ed246200ac95752ed8c7601dc4169245051d4a9633f86aa8fe318b423f84610fe2464c403883725494bae18c92e98c824502948c17d252247a2935d26b23f147ce204838a80eb01d48f943a38746107220fc3ff083d494e0389241060a494a973c33906bd4b961648600a5c7444c2eb52e1830a00d296fc5550dd14b7629e845ca5b7100c21152d98daa14fa3f3c60f018e011416e80ed0fce110296bc53f03794b562619188a5a7102c1f152d1838e345a967c3c90491139e03984e6a59b1f3c3c152cb880210822c4c5890fc14b2631f9130a487490c91552b7a56e48aa963c20f06ee155457052c5906e4b0e8c991baa58320dc95fc4730bad4af68dd9193106e483295dc411257317048694653a326194a95bc82d0ca54ad641b91f6a567197c40f47cb8f960e5a958d1251072460a957c36b03f94ab60d08184a557181c32851f9808a47e2309c61308854aa60e58462a54b140c32784bf25491d56304886a82571d5409552a787ee42ea952c60308b14a8e19d8184a5430cfc0c247738b6a09123aac7730ea94a7e2d886558a82167c2774653906e175e32a85d70ca54a762dd8256a1b314f486c529b80fe11aa94ac5c104b94a1e25c80d4a4e7) (q (ReplayFast.packedGroup 6 0x13242898a109d7305543dd8f251b2b4c3493c484782aa0b7404785ef006e0f2c1ee82f50b4e16542798d95098e3b7c7a8805f2096097c9a987970f361e7c3df838f06660bec475816f1c0a019442393729b2b169c2ca84f302aa0b7404783cb07ba0bd46ca4e4d8f3e0e3c0044d9582ea2842423c037046228444f18897098e3b7c06e805d0e9a062471947e7888246b404d47c1846e08cc18c81448f7713243f3476587ba0f4c3dd832305f617bc1e582f5046e08cc3b287c1006e36544238d7f00a601446e589431b7e183c199918f1c6f449c3de484785ba0ccc3de8847224e498c1398da79b4e017c0298d8e9b4f36640288eac9b2b169c2ca8ddf1b560b7402984f51e5a13240588a108ecb0f741e987bb063e0c8c17d85ef006e1d944a18d950c22463c3cd87bf06660f741e9948506451d961ee83d30f760c7c19185ef046e08cc3b287c1828e04f23b2c05b046e08d48af82fb006e08cc6d38e370eca3ae416e83330f7a1f04423838f24c6025c7158203040a08447268f0f1e030e049034eb99b9611ec75c4765846e08d48af8765013538de17d8ddf1e5a0b747b184931075369e11b823522be369c71b809f0ecb1d8c3b291250f7e0ccc16e8dcb1b6e183c9ae4e37846e08d48af8e37054a085c32b8dc91e1e0b7426491229c6f38e410882a51e2d369e03584731d7238dc6d38f469d7311cc6d38dce9c6f0b7419987bd108e498c78e8da78c8e480a6cac0370b4e16742ca85a3128636fc75e81551b2a0ccc3de87c1108e0e3c9318ead00ba387c6ed8009012e11cc0358da69bb708d41198203042208147558e4110b30e040fb47bb8f7621647324da7a40649ca6cac6270c8e3ac475a806b0c0a121c99d485990b21eec749894304e61e6c3df899b046e08cc0a28dee90b321642f787bb1d26250c6bf8dbf0c2200dc8c791271072375c314849b0c9d21666dd85950b4e17bc02984f507960f7417a87bb1d26195c4a182370466216430882730f3621243df92630ce63b7c4cd8da71bf9266e182814b06652166029823704663ab42648c0f060a02c409d8df28f773a4c2ca85a7046e08d48af84f50bde0f2c1ee82f500b6014411b823522be00dc13e885905ba266c6cc8e2b02aa365476783030c6a01a419987bb051d365611b823522be0a947878f25042218a424d921d24d200224cdc2dd0992308242cc65700a208dc11a915f1b9635fc30788591b86375c314948290b30c0c31a806910b20a3a4a1c943290e376a4a1c2d905ba3ae2495c92b060a0c04771492b8b4e16742ca85a31bee0c0c8ab48eb846e08cc0a245ef87960f7417a85a7046a165411b85ef1e02371c4758ea905be24ac71b84f492573aa416f8235046e3ca426384c91df23bc4218803504d217c422c84a3056123ae6e38f0107960f7417a85a7046a08c42ca823704ce457c01a84f51de210cc264860f008a3bd449588eb01c222ac4a18987088202fc3f58d950ed2523a4a1c4791df9226676783011bf917be2f783cb07ba0bd444c85a7046a165411b8f4305b60b746df826722be00d427a89431dbe266a4a1c2dd0866373c11b823505b636fc8af8dcb0b2a169c27a8dc307ba0f4c7b7831d1b6a0c0433889429edf01dc31d8e0d1afe00fc23d8f5f846e08cc0a2911105f6051c9204f55a362026a7a1c3cb07ba0bd44984f29846a08dc494892b00693b7e76f84c70986372a76fcdd309923c82498c235046e24b449880349c6f10c449680349c1b05a488845ef87960f7417a8235046e376c2f7803504ce3ae416c892c924f127c15845ef87960f7417a88991dbe376c11b8233086210cc7948f43008a18ec03b85ef1d720b6430b918f1c1a1e5a2f7c5ef050e249c7af4e0d905a48bc147922d1c19249e76f84331e8601dc31d84311e5211e430489271c6e1fd42304e3780ee18ec11b82330f5620fc915828f264a383417d8f551b4f05a409d492788623ca42198f4308f23b7c03b80451b4e0ad40aa835506ae026c71b8f6f0ec6449430948998b4e08d42ca823704d200d4218843309ea52246ed8f291e86011444c8eb9054e369c7af8155092601ac31688e18c124cea44cc4311e52011411882d9125623840718f5f113210cc7a184311e5211e400589270f3e02fc1c78da7291f01ac04d54898b2a169c21884f50866522416d86111256523c6e58dcf0096375c316847929234564005548f8862010c2648f2505b610cc2188f1d0c2218b4a46c00b2917449c41c864ca91310cc218823129120b7449588e10992131c0718f211d5a3c7444c82a71b323c942438513124d522611a82311b96373c6df860f054a0a9c6e48d7f1bae00fc249806b0c5a193c41c883f224a0e3c221809d0a4e080c10881b91b6d521e16d8dbea90b051c8885483846e08d48af8dcb006e014402d8d7f1b6e124c327883f071e520410882a51b91520611b8233013e4dcc0a3813d1b6951fe2899110a8fb0a5414b9130a8f703a411f547985260e9c15a5477835a0ecc11354758cea19ec30054738c36186429f5471a1f61c8aa37c5bf0df607cc2b4546d8dee119434a82970c91198638e86610b5151ae2d980d3019a16a41e68248a60f06d4983444b8a0e112c257546983d607c401a5467845a1f0aa32c35d2885518e1638322a8c310c421a84eca8bf10242df81f304b1517620481df04a9) (ReplayFast.packedGroup 6 0x22660588930832722bc1e583dd11560bbc74280091cde03ac44d88e31232010c16c894126a61e6c3cf876f032625248fc88989293056430d8053128e225405f8459097e3ca4700805318aa4a2a4a0ce0906023b6a48ccea5060237ca471ce6f11360f4c1ee831d115e0f2c45582ef001208c44a485f91232238c16c80e91d6225049459190932f3a949158eb492933a14737889b02b20f4c1ee831d115e002411a82371c52265a4a3c235046e10c4029803491370f4c1ee831d115e3a140048e6f1b9e370c6da8153060210cc11a8237128e315401a9151017e226a4a3c0b1144922be74280091cde0f7411a83d3046e25246ce831d115e370c6da81530602251c4cbca25016200d2457c3d307ba367418e85a712920f2c45582ef1d0a0024737859508fa22bc2778f37098a265c7b782d9188e02cc2f74f6f82b23a948098df30c76031c1809254932f08d411b8997006922be23e8159046a08dc0298035131202fc4574f379d5a37f476782d9060230426cec94907960f7445582ef1d0a002473785a70b2a36ec79b84ef1b3a11fc23a8f249b3b05641188d9d017202c47a1ca5513da03a45074d9d846a08dc6ce80349e6f08d411b8053006a11f46cecd9d017e44426cec92505b239924c3c3dd07a636724a4ce85086225246e58dc308ea18ec95e8dd6929325241e583dd11560bbc2d38595086213bc0108e85001239bc11b8233027a24c44c38e7585b23ab24c3c4c508ea261a4a4c3dd08623a1473783d3063a39d44a48f371db63b3c316847f24d53cde31d83011bfa11d49358e089ceb370c6da8301129122ae7428237046a457c2d3859509de099c0048051006a38a47378dbb046e08d41338051006a457c73d8159098a11d44558987817e261a714c4331d0136fe3b680ec9b57085c7144da1813646c4909400980123a2a6cec31f11d5363e8c380ec9b0f0e7c1b14d83807a00e46df4d7f80b651924cdc54b1b0d0026075899b0d4203ac4cd865f001211cc73783dd046a0f2c11b8d990c36457c1778dab1afe363c6d082d900864d4c23f879b1b3a1dbc9b38d831e5212fc3414dab893600224cdc009046a08dc73a899b22be36666cc849309323c826cccda1091636624cdce75001239bc11b8233093635fc6d58d8f1b420b649a981590f361efc4cd83331b060bec0ba813a9ceb002424d8e749d57169c2ce85950b4649cc7558f469ceb39d47378d7f1b56363c755c6290c16522c9a94e75801208d411b915f1cea123c6cc4e75846e08d48af80eb09261a9479b4e5fa2860ac26dbc381056d36c678e8d971d5936b631691a49b2f01ac9a54d93813601ac740485980ee21aa030c0c70296494a004ce6f046a08dc03080091afe36648af8d931b1d002673d8e6f046a08dc8af80091b7e182c01e931b0bad00266c98155046e08d48af930d007208d411980090136080c10b820d00d23aac72088591d49364e9a9912722b101860308e6e9b0f01ac2314061a61a361c7a192e3007e182421c87e10886467c2938e751b2e0554004809b0406018403482311dce492471040619b2e055404d806b001208341018235046e09a41528d931c5e01847b74d93846208cc6c94d97846236dc6f183590376080c10d809d00ce36e26c9d41503760d6472f4d879e8635fc6cb8d870c4e18a4315862f1b5636c46c9838322824bac15282fb1b06363c0a582d91075361e0228609046a08c4328928f1072361c89291270886467c9ba85271b5a363c1ac805b037d3d0e30482350462448c328928f107220fc8929127071e3d0c6bf8d87008a4dd4221919f1b1e149c6d6805b06ba06fa891d12322b320e42eb51238c5e18b411a8237224a449c3f085d7107e0e3c7a18d7f1b3a364c6c3937504d2363c02d8f6f886600d27a1c03f042e0024a404f178cbe46d2787c26704d20aba76fc61b1b4d3ae6304860b1de2017c7544e4d8c561942706c28105dd369e26e845898ab08d411b9246908f17cc34147659c9a09ca075c0eb1cdd17be0ac84c5142103ae0758e8e812f019c102809681d717bc1e583dd05ea169c2ca85a30eca03ac42382dd1d72014c02784f50a823c5c0598c551b4e38347908edf02b22842706c4a11e4a3c3c78e4c5585ba132462a8a110a5a052c0ac8de91c1a38ca78bc5a30b2a014c02785410b4e13d442382dd1e86132462a852d1e2e43b47174f4380a639ea787c6110c5a120c7874f29818e052c0764f178b4e165421c847709ea311a787d15904e53ae60758d8a9c6b3a0423c8e8a928702c450881591d09211e01b8d7f00a601440278dcb128636fc6db8dd700161e7c0c9920a81d736ec3b285ef006e0f2c1ee82f502aa211c75c806b01d61eec70488eb05f60c6476d863b051e3d7c3d2847b224e3c94139805f1d691eee0358605090e18b499d40eb80d610ac0aa82dd006e031c78787bb1e4a017c02e8eb51c6a097c13987970f361e7c3a6876f071e03ac0c480968f77055423d87ba9e1f1814243862d23ce49e275cc0371d72055416e8f3f1e1e1d8c3d287bd06660bec78b805d1c5e23ac700922b26e63b4c10282110c82450472883811e213c5e2d3859509ea3c7426484931422144c6234f0f8c0a169c11a859d0b2a168c11b9125224e09cc939915f1e3a132424984409d7305542d385950c7e4544239849d09ea3ae4a3f82dd1bfa)))) (q (q (ReplayFast.packedGroup 6 0x18a46d0926f0c1220e441f9125071e110c04d809f0a4e018c03382031ca207dc1c08f11042248a47174da19d1e08d411b8f1d0862016401a894700c64d226cec29d046208dc6c181130232059c6cac2ed20950a7627184e91e41000e1348e8f046a08dc0008037000600fc01e803b1b2a251c9298d83010600d42188db11c560bb4a32829d1e61251e2d382310b3a16542d1823724e6251c78e4d95846208dc79689471d79360e11882371bfa251c6f9485b80c23a3c11882371c2a207601b8d828eab059c888470780c23a3c11882370e0e01a431787551dea3c1442d8dfb103a46946c1c03f007a3bc4754894789d20bb408c481d80d2006401b8f5e8eab1c1c749862f00d246a2383c061011e3a3c7698ee300d6365c752861d05da015c15a828706ae3b9c14ec6072669018674780090bde018c3aa80610106020414e881d128e1c1c6e18ed31c8a00e4316809b0ec2464c03a470780120184041829d1d1e1d5440e89470102018c2f7862f1b0600e46e38dcf1b7236746ef88592366181c6e487071bc5360e317800900c617bc04d8761105a48846c18303234a3bd26c1c62f0bde46947a349478012018c2f78efd1bae3b6c7b180391b4120764a384851b063cfa14ece8f0cbe0024030808101061d5403185ef0d4220746da829d1b2a0bec24285ef0012018c3aa80610106020414e8dbb1bae370c6ce862d24421ae44168de3106e4aaa6ddc00900c617bc01c809b0ec220b400480610106018c74592211cd136d600480610106009c014808f1d1e180430e82b0903b3a3c350863d103a3cfc6e78ed31ca23cec7a6803909323d54902481d9b3a00e46da84851db6395c40e8f689b6b121c9a64d9d9bae36e46e18de5090e20726cac0611d1e1a8404782331b390a7679f8dcf1e7600e424c934c80c31d54747829d00c23cfc7008dcf1b2a360e24c8f3b08e6124c8c88f1c80c3002403185ef00c2121c31693470c5a121c6da921b1b75226e304844080c3002403185ef1dfa375c7048039090a026c3b0882d00c2395c0438edb0ab318ec41340619d1e3bf47048dd7001212140308f630cbe17bc031803901361d848c9829d0c3a1d54014808f038615640468f690c8246d444d82fb0dd61a7244dc48500c600e404d87610ee24a2214ec7550012018c2f78e8f1b06251c04d8763224e0a7479f8ef51136002c758429d8bde360c7478755128e36b4004808f05620a7404385ef00c6360c7478755128e026c3b091930ec6449c0138efd1d6a375c7048e5726ea4db403085591e4a18547b18f6925663d9a4a3c947090a3cfc6e784991e761a847554e15928e3bd477e8f050c5246923aac009011e022c3aa82b09c23127476f481f9dfa124c77847558012021404580631d1e207c3508e350eaa3c147788ec91bf63bf46e38493264d1d5670a8f0b1c2238246fb87551bf93c2e6dd8761071e20b441f8f0710524ccc7b14f079db63b8c9378ece9c6b12748c84e159d1e11cc8c8849b12631244792481f811e002404583d3010a0f7418e85ef02de207c498849b092e3d42498c0850112022c03189311bae395c7048edb128238d2498c08b010a24c40138e8f0cbe1874014863f0c020214044808b00c63c1c6fb8deb1b6a18bc01c809b0ec20e3c416883f240a193c70b86070d723852783c08b1b761d84416922b1cd136ee93c8dba903f0024042808b0112009c7478ec91bf63bf46e38e471df218bc01c8499265249e478287630ec20e3c32f863f224a20b441f91f9240a3bc4785881f25563c1a897d12f0e45464626e87e8a2b73b5c1808e049c832184365400f801e07523f9c61b0862126c13485a7046a16742ca85a3046e01747b7803524e6021c3168e41041a154c03a87f3223a456c9f1845d09ba12b28c3c4e3238d456610987669c6b00e493c80c71c6a1d828a1c05909be471a891c3dd079608c411b8113022e015c178501388f611827b7c235046e09a404580349e87185c0258f37a35e463a742c20b013d39d6034809a9c6f122c9354e3584c21dc4416828f051604a42ed81cd0e9938a624c862f269123ae04288ea9ba7020c0a248e19b3223847904dcb87e21c8a6d3d0cf082d36760ba8140930f144c0a049479dfa121c77a49438f6a1f6a498c92b1449238e9a98e37066518ce2408632915f0c0c93092129107220c0ca45ef801239bc6dd814b02aa37bc03c8d8a81d7012c30b898726e9002607580090d4a3a821ecc61b00a6128c6d341939c6a39ea004c5ef1ea200240c98269128e17bc79086091ba6169c2ca84ef1cde0f7411a83cb046e0aa415382ef11c6412c990912710720f6401a84331e7611e4316920c87b30f2c11883d9009e02c41af8943165e038c50445ef8b4e1654004819304d2251c2778e6f07ba08d41e5823107b208dc6dd815905520a9c1778931086600d402780b101720d7c7a185ef091622bc50445ef9e4a3ad416c85ee926324c47928eb51e7e131402282d90c2e463c23a8987a2321102498c5a70b3a16542d18931130e47e493587eb0c5a1d6c9a99272930f3c74756862d12934be49a9493188fe122c78e48e39ba60b6482548af9cea372a44cc3ab03ce1bec1c541938326261c0c98899222122ae24f93669133064c737800911560f2c1ee82ef115e226444d80bf26cd226e2d3859d0b2a168c6e782d924e5) (q (ReplayFast.packedGroup 6 0xa762209119231d07e610987a080c3273c0c789e68007023c7478061000611cc1a9881f03f2121c24c84931b320a7478e85950032015c72f459588663a3c11882371ede461c08c8ecf02ce0b3c176862f1bfa3ab4413803d21ae002a0fcc00300c23a3c2398353126100de13380570069000e7458061011e3a3c1188237000610cc3838595006e00fc01e803b1ede0a740fc81190fe636522cac7070006018474785950b4e1d6c3aa8e8f08663dbc02c86a11e411d6e03080030b2a10cc3ad8f6f00b2015402b881c8eb7018400187070b2a169c7478235046e1d6c8af87f320963d6477c8ed70c161f023adcecf0eb601a47788dfd029e1fac04d47f38c364cda3f5cef112561faa2d3ce8f053a08c411b801900c6022c0428119238e1fcc17681471c223ab49b0809a8b2b1c1c00180611d1e08c411b84390b4e165400c8063010a1fcc27186a1230e04640a382cf05da026c7a18ea912321faa3f9cef910523b5a2cac5a70e0e3a3c2ca87558d423b5c03487f30c5e1d547af88299c0a053c7aa88288fe73a3c3508ef88b2b169c30484390e0e000c2198061011e16547648ef900d21fcc42dc05705611fce74784e3046a08c411b9187006a04640a38267059e3d0c75445958eb624ac2ca80650fd61fbe0a7809a8fd71d841c7882d107e488478345959bee16543e0c06910d51d6e047811d222216540a381670c523b5c03488e08b4f1c1c001843300c2022c7b780550b4e051c737814f0eb644446f4475b8eb6022c0a785950c5248ea3adc4331ede015c02a808b0f821d6c3f58ef9029e38123f5c1471d1e08c42718117059e1fac03293648fd74c046f9475b9c4a053c6f445a780c2000c2198f6f00ae015430487071d1e216c2d38e3324de1a8471c45a78b4e1d8c89287e08eab1a8474745a78426027a2cac5a70b3a16542d191570eaa3d62383c00300c21c1c3ad801900b2015402b87ef0fe61fac3e0881d0c12175c42dc019046620e441f9127071e026c04f80670406216c70d8f011b55216e13a8dda903b3ab4715860b1e5a18a4327880f9072449c8c247eb803201643f980570fd63ab46fe860b00ca4d7c04d47eb80321fcc02b805509f210cc0478e8f04621fac8c484bf02e6045c167881d0ec60e3c893883f001649bc9068e1f0c56184c407481d813601946f747eb84661fac89287691072026c04f920d00ca019c101862b1bd6385c1c29206901f3af47628ec10cbe1ae430c91b48fe708cc0a3815b02a2470c6fd47ef8eb600643f7814702b605448a647ef80c21d6c02a87070fde026c04f8069042638823f7c0610eb6015c02a8059003e1c1c001838f107e1fbc3f980691c511fce1c7883f0ec644942198e8f1d9e3c1c710865f0c7e184c9068ee70c56186477586b90c011fbe7568ea50c124d8a3adc707000610cc0308e8f046a08dc7b7875b097e13a43f787f3101e026c3b18761224a20b442d91891d5a3b3c1338829006a02146c1480f846a08dc0318069006a099c75247f3800610cc7b7808f04de0ac23f7ce8f046208dc0a3815b0222207488c885a8eb7000c2198f6f00c2023c7478231046e046417682b08e0f000c2198061011e3a3c1188237006e00fc01e803b101e3dbc0ad81f909d2046416782ed1d4a4adc41d8d8305f623aa0fccead1c561874176828706aa0ad2001c061011e3a3c001870703f200dc01f803d0076251c3ad84f90fde13a473d47ef846208dc08c82ed0fde3ab23adc08f1d1e08c411b829d1b3a04641768ead1c3e186c22e853d0fe63b044cb91a7106107e67478231046e07e46c98da1028e044c8c381111b720b3c17687eb0eb6412a6d0cd9303f236b46d04db9897e226c14e4da19d1e08c411b8f3b09c6461c0b381191c020b3c17680651d62026c3cc800a9b2707e40ad8da10ec6364a6d0c15b1d1e169c118859d0b2a168c11b9125224e368473d9189097e046416782ed001636b49394da189f2023c74787ef895a0d4a0fcce8f0032016402a80570fde368425f810103f2449444d8f1d053a3ab46d8c15b1b2d1fbe02b805500320b3c07f81f9224e002c73241f99b6208d411987630fde026c04e814f04063a0431684630a9644440fc8de9040a37aa6d8c237046601ac03480651da6380418c813a9b43015c02a8059046208cc08b81471b421d8c04d809f00d601a403382031e3a38bc7588ed31ca2182498f8f011e2136866d891251b5a1f8471747079d1e08c411b8ef500d61c1c407809b0ec60e3c8929127107e207442d81191d7247da42dc4bf09c613a477c91891de1207674782cf05da002c754480f846208dc40e470780d63a3c1188237028e1c1c01b803f022613a47784707828e3a3c11882370e0e044c8c38111097e13a477c82cf05da3bc48c48ea90fd61d6e3ad800a8e0f051c316823100ae3aa442d80591de23ae431684bf101e1102001c0611d1e000c0a387071dea3c140358da11b6b08c411b81130cfe04426d0ceb92669216e08b82cf1b411c1e0a38e8f0b4e16742ca85a3029e056c383885b22ae3d648c3801922213686005919508c1216e3168e8f0462216c14e91c7022e00dc02c8057059e3ab4305949090b718b403591e324dd1c1e74782311e8e3cec27191872286045c01b80571e3a0b3c758926f22aa002a001c061046a08c4119870704d2216c0018dad1e8e) (ReplayFast.packedGroup 6 0x170486d52bda2c60aeca1287d68d7f1afc3c752b987c64ade86980d1230d4ace0ce81af00694a5639d86f50e294a262c6824aa50b43e420c5281a19e106293ac44709e1477e1fd91de986f433c1284b119af247b4675873b10521a5ca178dad22da024c20786af0d52141c333926b24ea21d48668c37065e2c4462a87170da61a0c164831f018251f42559279a6a20ada93ac3eb0e2e1b14392526b8d2e36b416091c7279e470c87b4835906a020c95c526381ae3992930cd830dea455261bcc3718d23c945d252019bee2e2a8fac3d707920f748fa4b118dea480482f9035041e2b8c58881d3153949561eb83c906c1494e09b8034a49309fc06082b6a48f066401a4d2195c634840e48bd4a4870ce491f46c3867a1b0a91fc29307113c2e13f8f0aa47730dc1ca8ab2a26b0cf43679134a4671b1439040938de6024a917c33b0069265e1fc8996a45b0fe487590ff067a1802790c5b1088e3c8429f522987de513488687229c570fec7158ead230d48862da824a8d7f1e14a2642cd87f616d487f90f50c020cf435f83e3059a16a2906c6c506cd482e0d68f06a3f70a5409c8320a3f3067401a42cd896e12e416651f5a1fe4b941f151f3865a0cbc60b51ed876a33aa8f4c32f1e85479e13b82b0a30346047e49065029a400a8e3c40f226d46ce38c85c10822434c8c390ff005e034430091af867a0f8a8d6c431086612928d4c12304a1469e22686d70c493c067808366a32b465465551a585060bca8cac12317f946266d39176a30f09648699185810204fa8add0cf0829455e02c845ca2ab17042088d8304b2434c37980812509453601581fca23301e43f55111888e13b286bc28105e50d1e1a383e2a027170420887389edf1b2c43088149ed306cc1254f6787f216d4087824b06aa0bca34dc69b0c013d8e19691629c0316cc7004ef18ce23bc27afc2c526593d663ef84169eab4a5c0c38f518d8a15127a6c3fd021e0bd27a3c6970d513d0e1f5917310fe1f7c20c4f3f88120f8a79dc7b5287d3cc60e182249e5b0fec7154f2583a642da790c59f09d93c760d685449e233b4c3544f0b88921892783c4470a893c163008ef905420e22780c3d705ed3bf636391be9df31bbc37c86009deb3a041e78dc69de303941724eeb867247ca773c3fb21753b8e0608edf84ee0ada76dc3f905063b5e16082f09da71a4434a860083f312440fc4ecf8c5e4872764c23128d53b161f594708ecb010c3b24ec180964c1275ec61726213ae631693249d6b122c9214589891e1622758c47924e93ab600d91fa9b0f1b546c34dcf8b66373a3e0c08b0f813aae314921c9d53181c7264ea580d6404a747c51d286d025e01d80969d170fec9e04e8187f24efa27bc49b09ed0126024930a9cdf01bc91747af84ca1eba19bc265066d0afe13182be8eaf098c3ab47b1885a1ec225ac42d096939a61f6947a9ccb0fc411f4e5f80964cc272bc07726dd394624892328c2701243094e478c7e4d52722c21b282938e603d91e89c670fbca034e2f87fa4e0a715c5b3273538a620190e0903308c440c4e2587ee091a272c61d09c91d5630f875490e7022c4394e2180be47d270fd0cd1102385a70dc40328b1385e39590b70db6070c2b44e15881e1a6c14b910e9c2316ec2e74e09882e43e4a3d4e058fd20d4c1774e01a176092406691389bfb06c41254d87867206cc6c34dfb90ea21fc86688810fbe0944396830522c537de1f8878510ee43a49dd92969be7063c6f5c3f121d137a614991ec8477167c06b8547030e08ea6f2c6ef0df251d26f1c5b908161cd22e6c5ad0a1617326efc3e7065e10526edd0cd110242dc1bb872a9b9f06cc36a85429b930ff49e94dc79b76180438d833d21d5370e08194189b770a5c34a910e8d7b06941d9836506be1af419d86010d2a251a6dcc105288136d637a838a9b5b1a5c6d5c73b02353686128937702c136761fd82469107031c02088829b33072485b4d958b761d2c2e84d9388e21caa6c5c40726f9360e2e084110e6931562c6859714b71b549eb4a2987ae0f1c4cbc27705e1251e18f8323019a4eca4a0c3f9076a09dc9cf93be92630f441e2867f05e924ae37987109233020c8ec48eb8b6a0922470c0e3047d20a620786970e65209e378923e903f10442e0811b0e6a1a4c91f481d82060ff413b83b521ee0adc1eb80a501620d7c0ce91c08fe701f406147eb88224a52272c05705da0a1a26bc4d709ca16a23e0c647226216fc15182588ecf00f430587668f4301a4910475ba24e4bba3aac05d25b91c1e03d817d043207f201bc235046e00da2f7d281051d169e04082008b4702040a2459d8c12123c43540038006362c2ce8e8f0b4602942398755001231542d3835322a217bc79d84891e3917be23b847d1e41168e2ce8755014a02fc3ad459d9d1e1d542ce8db5001116760568e8f07ba16741e985a30f4200242f7807f00fa01e403d831d0ace1f043f58efd1dea391c383855314b51fae3d080090bde0f4c03e83dd00f20c743e0807f0b3a168c03d85671d1e08cc4a087070fd602a497f47eb9c8a0c046f5470783260f6424a87068f8301fc2ce85a300f6159c5108a29015215ec4e6429d8c2e0a723d0c7551b6a3a3a3adc235046e26244c680348eab00640268008853b012c14e4707a2b63be22d3c16b230d16560258617231d))) (q (ReplayFast.packedGroup 6 0x213442245f796920fe411e83eb04ee0ed49a382b704d201f42fb887f0fbe3d8c20b8ac712960e54642833905363a041af86cf035e06749fa91c105e117de1348f690e3e45040d7819d0bee00d48e0941a9ed30e6c19c947a9a2316cc7b44b65898e1c8a5a4cb651a2248345a4530586724cc43e8871b2849483613b839b05260aba5a4c339065a0fe45a4827707360fac1b0932706bd344611e920d260a3444a40c2c1132d34461f586670cfe1c8c43e887f0eba1f7c6889311872a105a982c3eb05820fe4543827721ee0bc406b8667262148365b2832d047a2b1c642839507d609dc5a483f9082e1f643c28877260a483433f8a28a41b43a494b818724192d961da8b64a7b716c49ed4b6596ca0ce41f584190fb221dca3dd2331d012d9611e947b0fb221dc3c283eb0e3e417c0c390e916c920d62e08411106951fe19d817d06bd51ee20d841907d22d96543839516c951c61f58720a8d71c0439c5195828e05048ca9010a8cb0a9c18e544f974a46a460b543f86be0f3c972542586721f44203871d1e09506e07b90f6a82b078411246758cea4cb2a03c6d5035a0d929f3c63d0e053bd69fa86cf1de94f5e06b93d384ee0bca9e0c6d304fe0d929bfc67f05e5207e08d868f103d46ce94288e0a29309f41af50e384de0d827acc3e911c108f61db823c89a301642a0436d80f20204111423d89a20db40a391b304620fec0d2823d0672101c1af827d28324bd487181150b260b1c1f142e39eb2222211ec4d12292051c1b684d123660b8c9bf823d07d610643eb90cd110234649c98bfd1aea4926128872b0e5a42dc08e86db0d0a070c19092110ad508f60d2823d016a08aa171d1b309a231841978f4305c616d46b042e3a36606941fd824b01ae0db426880c1056e09f415a829504de099c92483eb08321f643d98c611e860b8c6b086670a0e03e4a3086ab006a1a448da833b277f1b3c745423d87f6103497a941921c6476c11e53bb83ca119c2b5539b89c6145a9bfc36d09a246cc6bc81a507f61a5c8a48c611e8635842da824b0e761abc27186a8a6fb432c85b536f8e564dfc85b51b389a246cc8a4c32f18c12ca699e89c38b1e167c27a49158f0a0cbc47cc7d908311af6136922e89a313441fc836d11f2069435e833927d91af60d282c107f20fac13b90f70e3e511c178835f021221d443f86190cee09b41e788810fbe1af420b896f1bb64e4c48a9459138523e61fc88f9067209dc1498de906be086415648fb8e5a452412848f985820fe41f5827721ee0bc406b86670cfe19dc33e80030e4621d443e887f0eba1f7c7328d11082e23ec47c8ddb1b8e103459453118e4649ae8868e64a40321dc3c28e650e46035c3339314972716349f344d19af20db40a3926a86db0db4268920123e60ce41f58b9308321f643c2931123e60fac20c87d910ee0ce49be91f307d610643eb90cd23521f643c2936123e60fac20c87d711020ce420481df071632de36d872a972747cc1f58cb718da458c7a182bb0fb235b43c287b317260fec0d2939aa403134419c83f924024d560d293eca403134419c83eb24022d249aa8e81264f061c3629326a4034804268535d8e3a0b141f1533187f20a0c3698360a4030cb41fc833907d6106490087d8a623305c7a1944d19464bd45a444d189a247cc1f584190fb221dc0a39311266246548f983eb08321f5c866825117f94cc61fd92f52832438c2c687210d8a3a2ca2383cf26614d2634286aaa62313448f991b2972731b4a268b92a52721d443f92219bb63d62658c1dd252513461fc83eb2622069497a913d2832035c9108ca3196209dc771871f06be326443d8a2909fa10ec3ff866709a148860d29220a6230fac9888b4926924d540c390e90e261e2c43f9232a6ab09dc1fc871f06be21f4514875d0cfe4c12988c3eb065a458c3ec887725ff48cc39186671281488619691630fb221dc1f5871f87f209dc38f51b387d64eec20c4415821e48821b6ccab23660db420a91f326de458a20ac40b0672077c6da436da5fe46cc8f993550d0a051c2e084112622346465583eb26ba31845c587830f0a0aec11687b70f9a1f64187836d08294eee3ec878526b946ce8d992ff828e4bfa8d9d355028e46ca9d9c2830da60d929cfcdf70fb14e0e39d916ca6ab36ac8ca935527054e6e1af85b504de506c1255383a3e60fac20c8dab0fae43349b7825117714df69198e8aa6df1f5c9b2d0cd23522ff29b0cba5289a2ca29afc1d727994d76630944d17154d560a3872716221cec35486af0cfe145a38fc35f06ca28a436286670e3d4d2e86790b6a69309dc9a393b123b14d1e13b82aea66b1474812533381ae45a2998d0d300ae476a875c235067643aa994c3f1264f455487453258da61c4a929c13924a54c8614081a906c94c7e0d7944ea63709bc1af51ed962234ea8aad10d252d2c468f68ceb1af22c4498d91548f0f1ed43c3531b9dc61cec38b8715018242d41148d7f23ae0aca988d2e528314c2e362920a9a232d944708d10a60b2d244708ca2a603141c95252b7850247228d9c4110b824adc8d95155962235e48aa92ffa32a050439d9010a2ab35e48f68b11252a455297cc44909e14b9686980cd230d46ce349868f07f210442e0823321a6461c8d980cd05ed455639d915485ef0fe433e828305ed4b8e6fb878ea5bb) (q (ReplayFast.packedGroup 6 0x1b14388510b88a21892881c6d10e2d417e3ec84169c730fc43c288771cca442c3914ddf80f204fa604c6d10c011c961f887251cc92f86016801f02252f5621b84310a7d2dce2cc90d28d3705447c746998d321a6a58ac36300b60d82559c04f05592a1e191831f0106470a2fbcddb0f0508f61da823c884316c427a859f0a8d08f6a5e8a8715660cbc11e85f7067210849b7836b05f6051c149905320ce0abc15a862f051a09f4061882d25812ace8de8d3a8bef2a1c2fb8c61237a2acc8de905f065e34ea559cd191a760e545844a87a37a52ba210c421073e08f42109401150e08f42108407067217dc1498de907122c545d28c0917c20cbc55990710df60fec38282b51c720d8a58ac23d080e0a4ca4a8d7895672acc5d28be126c22b1e1f7928495672acc16683ef0f061f5ca26841916e52ace6218c6d07d6106454ec2cd0fad2a1e9c08421876a2f542108b150e4e051c8f6873b150e0fec11e8697028e50bc2c682490d524e6c3574a879a3217dc5598a9d047a1a5c543873b285e16f4a634a878f1e43343c287d7289a2a1c5b983951bbd2ace0a38ac715662e94a6181c71f2240dc903918c97ab52bc210c23d162a103c1f98420962b17dc88191bd162a2f545d28a9d97c252cc54e4b159a3217dc88191bd29ae2c542fb94d707de513c8bb878f0f26221c39586db10ee0fbca6dc72129b31b14389544f95e2513c82f84191a93376c3eb4b159a922c54a59c32f2965535e6218ac715660fac8c451bd847a0fcc8de5103a95e440c11e8401295d535643a9296a99b1b6c38954c79e4a35d2a61d4c31565513e578832f156530160e581c718094fde342811d06414f9628e9133888e44ca9b7c1ef27ed4d968d78874850b06bc1428364a68b0b8c396531f84d609a418f52b9853e4fdc0408320a4770a5c1905235a97e1cb2919c3390da61b3c78251f98e3a48d28f9c51d0b62111c29f51af91024fe411790cd110209441bd811d0f9a0ae4191519583de07a401a515d8b6243421bdc72b06f642da8a4c71b235d446602a805706c9438e02a9148a18716c48ae50a988224b927f5c019027d08f61da823c9ef703449a241579ef6055c0a481511fd539ce2da83fb263d38ae29285a897eb0fec0d79148958f48ec6214819a1863242159cf2d07f608c42da92f510323ab48fc8ee6847b2b1c65594bd05660cac15d884307de53341fd8231028e2fd419c84091a76358411e91630b6a38ac3ec82490b361ecc43b80d707c648cca63494b8812252a5faccab297a0acca66832b0576210c1f783fb1a76358468c823d22c616d458487d904920e5443b80d71ce61c8436291f296231b548ef41b38daa16cc0d94ac7a99a17dc1598787162208f4a278ac719560aec19c83e708321f6443b87b30fae43347a191a907f62fd42da872104921b1406b90e2958f0f9c20c87d7219a4d945dc8ac722ee3212588cd3b05671d1c15942cda19a22049b742b3884a535411e93e50e321c9c2fb8787299a0fec1188147232a1704208811b1b061a3c34992b9106a2c4485485b5059a09fc1599119263e030a854c147162242a295cc23107f61c6420883392571534e1af862106c542a60a385171a322c246b08395215213f46aa53e59af24f942fb84250f0e53548b187d71102534aa6ac4251a75534e65b870ea7cb17dc212878729a61b141f793e51a75534e3628c4329a30fac9f24b4988122d22a63c2e104de495279fc3391e7d47ce3d994c7078532461f784188f0f47cc3c38c90a89f310c1f58419219e513a9f2d3e5083106ce0d990d08fab0abc15b807d228105769bb815c899b1f542664787865a0cac62142e58f0e0b92a67c3df01a953365c594cd195642f4a5e54cda21234eaa65c2bb05c1532639f896ea98f0cd4871d0e305c153162df825ca83f101439f941ea1cf439c94b54c3812a313aa60c5bf03e60972863c403218d52fe3ae8886a97b17dc6305155a2aa5132392c78b0e4952ee34987328ceb1a3c33a54b986de1f32a5bc783296b43348d454b3872a417aa58d0f9082d52be11e8d3aa95b0fa4a55c18f21d152a603c807d0639529e0f193f6869b0f5c1a682f0a94b11749a8805905dd528e1fc82811ed1506e1fc82812835525619c8389292a528636d81c3049d527e2cc80f701a952761f888e08bef17dc9cb8d3aa9371b141b046c38a461bb436786c2a6fb4df43965499844e0d743895497910a1caa900c3f12401525619c8386a23301ec88c548381ae520a392c87f0e49524e12c808121a5523e1fc81af0212090a7dac87511024e4a7d1c59704b10c2e8299003061641aa0abcf811f6a055c80c4f7b9f023dec0a68fa2a913013406141c9824607247ff44218e7e1082a43d39303a64df21a5c34b07c552160c38226a9071d74732547b87f20a040d7835ea84b01ec0fe541b809a0bba9efc2c1063a443c08e86851db73b6c12852b98b824ae29e1c40107594ba615b82af231701f48ec50cb80fa4ba277ac04f06c93b6e865872c969307bc9ef496f8dea360a46bc67d1db517de2fb82c1169208c41fc823d028e0fac13b920d21ee0bc4084867d0cee0ed49a3918b04d20a5c588932710ea21fc3ef841711ae25bc77a48d785820fe413b82f10cee19f41ca8ddb11ae2a742068dc6a64f09dc1fc93c305e13da608482ee92971bec0f9838a8e3f) (ReplayFast.packedGroup 6 0x46e631d91b8abcb4a1485c55e38eba42e2a15d42b22c557862d5853eabbf167c2c8853eabbb16dc9de55db8b6214faaecc5970b9d575e2d590d0abab0ef43a38716aba737ac91bd237216d106e61b841aaba30fac2e38821104620ac44088770fbe573e3958721082e1b6c36283930e254ed619c839d276957362078732ab97219437455c9877e1c5aae3c39f25294d1e1da9346a86f16cca1b4ead84623ab27bdc3a71ef54d7e0cd935e9b0f0fec6c3532f8b563842723c047265d0f760448e4687970f74001866707960bd290dc07724350a4603b8290a61318bc98452af81024aba4a3d31f128d4a46040929086cf0fec95986bd06cd2bb65768d270afe2b9a576c5830afa2bb2ad8c3e92b610d0e11a8342ab8b37ec8b9557f886609a4abf55c3a1b20d7aae0c3ef0e4156fe1f6823ea4af079c92b55bda97e42e2addc3c5071556e69499172ab6f2f2c9c98be2a80f0edca0355b58046006408c55b39cd230b2ad8d4b1047d4c4e0cc9312ab5f187c22e55ada2ee291a886d10d22e556ae3c28e6501ae0fe417a83d71bed43266fb8e6507ae4322ad4d1731419569ea4e8b389efb055c0a7814b02a63df2ad2c8230b8d568e3aa92549eef056c0ac8f768d371a6c2e355a18c8e1802ac3cc2d290e310289dc7830f0a4334411825102a6171a0a4c14922763dfc0aa8fb2aac3016422c515789d2455aa9cd5872a710d461a895611efe056c80442cb85961992acfc6d305061892acec3e904b5566e0448256ab33167c2c88542ab2f0fb48744d939b26171aacac1a5045506060c081b8ab17099cac552b787f20bc495b82f4ab271fa42a25119a2324722688c3fb1a210cee290833a9e7f08cc79f4e0987da3822a9cd53913a9564695990ba869b0fe41409321069a0d7aac7c0d72b1b0fa411f558b84d60bc2ac4d33d09e1561e2c1857d13b529962bf8d4c94bf299427d8a5e9d6301ac7585585a232476aac1c66700054c4e2929312ab034cf41b2557f8c8e51d2abed17313e5292e3f4845522e2187c1b24a119422292a529cb751a6a038c529557b972215fc5445579aaf22bb42bc8d3eaaf315fc2b88aeeaaef2864516832914a53c0602f8f00869b0fe41a65575939215fc501557387f606bc02c8242aae31c2c1b3556f87f61af41b1836104ce4acaab6c3eb082d55ae8eb8564aad30ecc0d690b4aacf27cc4f08e6913fd55960718b16aa7f0cbc196953ea55b116400f86008203040401a433b86764ab2989c33b2625211e2f48846aa9b0d54aa65563a1c6044aab0c351029e054c7cb555f8dae0d82aaed4730d05556e27f8d22aab3404c208926704b1555e1fc8362aaab02fc0b9524780aa491aaa9c7851cd14af619492bca7430fe49d055518c3611528abc61b22ad4b861c98416a277053c0a58f78a0cb087c10e92e08d3744ec85b4351a0061a6c832434786a20d1a969c71906724b4a780c3f900b20174780554993ea5522508ca2306522842aa7c32b191d55363f483570a89552e1fd8231245f43fc91783e2a0b30c141809058aa932e6c5d6832b13f5551e0408079044d23ae08288ea973f13fc5cf554590ee45ca4fac9f5172a0cb44f949f586520cbc4fa55438b8e44ec1285541819a013408a553f981a160c550553d9b4e0942a9dc58f030954e62bf8a58aa6f19c47625535865a0cbc550514d80464532a99caa722e62ba247dc881219a0b0420388faaa6316cc7174d21875602ec690552f804a00640df4c098d9a3022563cac71cd154b60d5822aa9eb0fc43c288771cca1c8c06b94f4aa57078c14f838caa53069c1254d2185360ad2602cc051a413a3e2d98e8e8f3302743cc918eaa4f16cc124521787520a4c90b8d8a8b4f1874143413b8276169a9e0c3b527813da613c8f689f1f04240d1824282933f247c7814920053fae00d8feaaa4b087412c413d8036006409e55238b7a1cda09dc02b004a04eaa90c3bf0451547e30c86d8aa2716d40d195129ef707647bd551d8daa4ed2a8dc1e500f208a2a8cc04d044110561fe8414a6df0fd4200936e9bfb16cc1fe81091bf9545e0918da0a703101c9c055158fae3242a89c10b0489541e19f9506aa23077c112550f87d61c8aa86c6ed0dee4fd28cec6432339542e27e8162a5b70fdc96d4f4d8cfe3d32a84c5e90c3a1f52a83c3a91bd1528620382931bd252841c44c05980a2c22a82c68529d9540e13d82eeaa0309ec17954ff8da2442aa7ec32d20e153ee1df82b4a9f300b4013813aa9ef1bcc90754f58cce0bcaa79ce390fb153c61a08388a9df0a4c20393dea9db0a4c203910ea6af18149ab54eb8a82150c368845886871c6c1a183e2a9d300ac00e8112a9cf433444088faa9cb1004a71c3f5239946ce1f491b2a92b43a494b8187292953862df920ea9bf09e4a6ec0b5056d535e13d86d8a98f1bec38a54c384f2043417954c1809a044aa5ec33f071552ce1d48388a85f0abca1782b4a8d7102ca3554af881253021d0c40705260e84a578793110e1cac39686db0d0a50d2a57c3a104a242dc08e81c3289f513c6c554958d8a4342a27c3d71bd1510e1d0910892df1cec4b74f7b867e37a218ac3151ef550be0289442a7370d048e2c6cd23894e068668881059a0f5c47d536f858238e4442878f11f54d868668881258342dc93ac5550e5547b62839274a37b44cc2cf917aa31b))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c1ea838708e601441ef871b0b361c642d0856702521c0c31184590c7a0c7c1ba84831dee3b547298f4906e60c0c24a8c831e7a142c2bb8c8486eb120c789428d850e3a3405082ab054e0a347df84730252120c99e8f131daa394c7a785550f5238c429e8712851b0a1c05084730b3616842b4929a8517123c24a8f22850f0a1c0508e8d091e39f2143c3df05163f0c31f80a108e6014431184590ada0aac93383cd051a0f6441982f5050d0a369528287a2ce0a1a145c0a11d1a120c74141298906123c78f40c587b23dc2050c0c5025202847a04129818a3f7c41682a71dba3bfc8c9871900ee395c91891b924260bec1b581290a9648647b240a1818a3f7c41682ab1e2a0a9c76e8eff087e396438d8719051a382c180806f1cde0a2c050862706d637e47b5428d854e0aac0628eff08663f7c4168f151dba10fc72c80510e3a0f7c2d283e10b360f542c9826708c20c7c7b28e490c6a0c0c146861306ea46747b546138c3a1aaa230c1431ddd10fe38e871900e64c741b992130c4e0a2c7e08f64818b3f7c41682ab054e1c741ea871907b610fc2eb8839224a03141c384610c5e48ac309871b0b361c642d08e4b1bda01e431c8e630fca394c2b380770e06484c31e8e5c8fcb1c742d283e10b36164c13384330c8646747e1861d0c42393c72d8e61087a395425092028c73166c2d086db06ea1f942b4828d1ca60c0c9648e5c8c2701cc98e9205051e484c78c8f1b05f63f32230c2a71cd5031615385d71072449406286270c5e184c7df40c5854e0aac7ef843f105a1c6c38c8639018a49f41b5812908c2190c6fcc5630e0511868c9882d242649f41b5828f05f61c6c38c84610e0618f48dd8f4888c31c7438c854b08c63bca094c2ab1cee3f7c41680a11d39031631c82a71fbe464c06284611da9031615382ab1d9a18e47ef843f0bae20f488e8839224a1dc402883d507b6099c76583890c2617a40628e23251e3b4424f856d0a4e4de42a582150b09031631f8ee5086601ec3838219227e51a4232824d018a030c0a3812d1bf20c140944613854e10cc028871d0e36164c2d082671f861804768862104fe3ba43098e23043205f496b4ecb88661c742d283e10b36164c133864324ce46747e184a10c3a18847688ed91dc210f477446398c72050c7654ef39f9a3d22765c2a71d9518e615386391d973a0c03b8e6a8c730a9c15586391d9639aa777c2ab08661c7438d82670c7e500c3004ecb9cee0dd474e4e4980f605a42508141018651649bc463987b60f5415382ab07123f7c21f882d0e3a0f7c38c8639063a3924765922b0606389c7094ecb8e3a1c646fc83051c4e3b92724c28d18f637e425080bf1db2054c50e4639854e3f7c4168639051a39aa31cc2a705563f7c21f871d0e320bec31c8eed06063dd4713c63f0d3918e61538e6b054e0aac7ef843f06060bec1ed83d5071201ec31c8e27018202fc219871d0e361c64133813f229a152c23286e90c021a7435986211ee5389e15382ab07b60f541c48d06887f20b41ea83db1d963bbc31784e71c92175c41c91251e060e247868375014248c477b843f1de6127c683443f80020144947843f233e389c2938f0906ba08648f04f03905a3bbc2eb8839224a139c72491930e3a16941f0859b0b26099c8dd8ef70866190c933919d1f86128430e86211de63bec781843d1e113f7e41b8fdd8bae3a327e6c63d0d393f0e38e871b04ce10c43118600887b183429584c308793f0617d869c9f7f18b43178ed49ef33d141ec8f3c9baf18243038f32843f45bc6eb85150a16045c10f8f789f6f01dc2f7421f8a2a142c08b86a10d46143c9118fc11f6e3ff408b8fcd00f2087c3028ffb1fce3fdc31680770bde193c17d8839106e04fc89291930036030c02480751f7e08647e14fcd80f2087c7e64fc780a20aba7ddc2db231d087e3f4805308b2115c061861f0b560abc10f95d90a853ede7e0850f2446145428581171f921a847dd8fb71f9a014c22c8fc70c063fe47f2862d10813f367e784791f993f1e302922309063f8c3178841908248aa7dbc4831f6d3eee28a850b022e143c7e3860b1fba3f147f48fba9fbb3fa47f24fc78a16143c7e38fe51f763f7c7e287e90c123fd27e3c6051f8e3f8c7db8fc580de3f127e3cfb30c0a01c47e38fc5860217ba7e0c50f2446145428581171f921a843518fc1054e3f847ee8fc50c5a045c305864f106e464c62482db1f763fb6038927a9fbb0a9c7fc8fdd1fd30b6c6244fe18906123c7f8805308b2187c15487169f8301f4975831902824ea493f4dd78a2a142c08b86a10a1e47946eb8fed1fc23fbc24d85c51d9e20f488e8ff31fd218fc87684690112152c7e0820d0b0d3fce9628ece9baf479428a850b022e1a842878dd700d63fcc8b78a571faa3f1c30285ef065631228b7c50b0a2a045c7e94ff3890e3f4a6ebc5150a16045c28795f91f9e18fc8768469004600642db916f093637646eb84911fe6115c22c853b2bf7187caeb55f98a2a142c08b850f14ae053c7e793671f65479628a850b022e143c9088fcf0a16145435081171fa6121c316806b1faa18148f255f78c820ac22f7c62f0bdd57d61fa8422abe702ec0b955f18fb257be3c2887703824a5aaf6c5bb080609623ccc2db0f3157ae08284f0abd301e4061526d807249b2af3c0670139) (ReplayFast.packedGroup 6 0x16342a34f1d88220c9278dd0cd1e493c661f9925a886f10240ef932a80671b5478e4029864a10442198033005210dc39d91790b7a1bcc0fb856e9e2b04146884f13a20e1cb2786c69706453c262da81050495107e1cc841e9e071044a2c4eff8b6a50a26dac339081636d2779d0f921d13bbe1f593109dd3100ca094e7783861b6c2b5498d916a39dc4c6452da10a14b48184ecd817a5652765c4ff0b8d3a6636c87169cdf16dc2b348b59cde120c45a843120f939ee1df80c29cdf10c445a843320f122d623b88b49cbb16ec72ac5af0b9d26f616d8594933f1034a2c45c98b1a42ea282c4850a0914ae23b84831f5514162489078886b10348694193832647f44c64193886610c4282852b032610d2295c4331d0611e474644358a5610d42198da2886b10d421b85c90b9616a2295c505086611dc84745058a0a10cc218852a8043267c218843320f20084241907c933f008423b8021116b10cc24790888a5741e423f907c8a23122423b8fac89df0fe49da44c986720fe49f64421a21a39a2017c26304ca0f0a010c421136e26340108433086214442524021937a14ac0108239005e26342778113099239744cf88b501c6143c7e84e4f881a0962298c6c5265113262108e4f136d108672e85c7099239544de843110461e1443b85311bd6399494b8dcb030e035c3628667084226a2264c9bd1cde208c3c288771cca13246e54e6f9cba171a72ace5d0b8e26f421888230a6239544cf49bd9cba141421889bd1caa208c2e389b69c7f038c9c349bd9cf638fc7378e5d0a0a26341f889bd133e171c41185130f0a238445a4e7b9c7e3974282898d086e39ec94b887d0eba20046f581872266171c4de4e7b9c7e1b144d485b117a939de2198431018212aa71fce5d1c7e171c4118e758f0a21dc6f5852f252d38fe72e89b70a0b141471f84310b92172c73e8e7b21e939be72e8505886241ea277c50509dd397672e898c9cc30fcc2114e5d89f246b2277c5ad09dd39661f8878510ee2d947324e558f0a21dc7aa8dea8a631e1443b8deb0a624a5a727c431086e16ac72785411ca31b140c393289c9f10c421b95e089df10d4218946109de392e3338e4981ae39069358dca8a5714ac29693289c7f10c48424e3b81ae1c923ccc6110f3138b6315928e9c4f20b48c992a924f9388e035803d1e6d384e1fb940881d7131407543878c1e0e1a6fccdf9207615548464df98aa615448204ded9bda409c295902c9bdb14bc29690809baf18447dd4da39b46424424190869b47125423e90889b1b19143894c8587e243ec6e54879873e459a433cd531aae341ca438be68fcb18bc0ad87e4887b10f4892883924391f2e18187a08f53055403492408c2748443094759a562467a1c3c045070d197610787588c4346846d184871e7913de0a98a248023217442f874f0ede004407644cd8dd2195c43c8866850f212c3598e40839701bc45740a183960284239921109ed028627b80a1050e072c13384b30c423a3474c85d71072449472840a19cfa02840e58267099913de0508e82899b188c74184b38e3a1c6c21995a0814302846c68e8d090e175c243862d00d6478a1c2c35d09c90d5e38d87190c8a0e1438142fd80b64cfa0e5ce6b03960a1e0508d8c83973a340e5882d106e0a1c2438fdc850f072c41688370f560e3c3d291251d1a18bc143871b0966188c17e83570db214f438584f71c7d0bf6326935b05f912ce259871b06ae188436c85270e163ce43048493247112ce3178dd70c99072e746849b03950bf630286071ee23d7471a8f4a83973a3414381cb05fa1c2c79c803f0f510bf674681cb0f9612cc17e8e98896701a41438e8d039639c441f838f24da20dc8c99213245618bc93e836b0f420bec7978dff1b9a033425992051c9e02042668f1f23724bb42a5814722c2026c01d8e2c899b1c7438c8e2689673cbc38e87191f9a3cd217ece8d03961f2c41c91251bae18bc130842924723bf474681cb1ce21f2c41f838f007e39d40ad8839224a01a444d926d0f420bf490986690966133432e47cb9bae4d8a3d4c6090e360d5c31086d90a4e110c8899362839739c40348e8d0c5e0a1c90987a90f963d6c0ad81cb06ae0d547b98e3b0c0e00ec3f2c64f24d239d20e5c069242648ac7098623086218bc93e871d0b4a0f842cd859304ce32147ba919d1e924c34936809f1bc213947b68ecf106e464c8dc81cb1cba02043f24c8580d2484c9158e131f861b6c90286491cba02143f28de1261a49b23f2c06909ca03347b6915f1d9e05f441f8e3b071e00ec04d47cb9d1a175c74682870c5e01a493e922b0f523f0c31e87e5261a0dac41b91930f951f967e1863d0c7e48ac7018f4f1e7a48140ad8e53261a0204034926d0136374401d80cd26e238c23d4c06924263a349158fc30f420bec3178fdd106e20fc1c7926d0f5218fc31e87e51c063d3c6e8920502ce03348c28e528fcb3f0c746862f245601a49098fdd106e20fc1c7926d0f5218f48c9927d06d60a1c3e5d1b90a9618bc03a84f7247a398c71e8e19010245823d4d1930c46384c6f0933702ce03347a492ed00ea020472e46398c7e3d02309c71d07be0f5438c863f26ce0c7434e44618f9620f221fc62f25550e1e264844086eb124c9a1428d8c0a1932143c2b501430a9c15580a108e63a34143828d270a)) (q (ReplayFast.packedGroup 6 0x3a8c02680ef0e160a2c19881291f7e028402984831d663b543268839106e449c416935324563744701816b09be476a077c43d025101367388481000e3a8c7df80a10b360f542d0870b0e120a2c2b280ef107220dc893882d232601346d98eed1d8e3d3c9158e5724624d4c03a8e1905f60dac6f38e6302d24b9409d404d8c4a02840778839106e449c41686211d663b549a9922b240a37447018e5302d6013403c821d018518868c980a10aa218dc8dc8063077e3a9c7fe84f7a6a63712240cea301421c241549211090236446d98d9f0c1618ac19891f7106e15448c991968903484424d8ea30e1202847338e9d1d06182c91e92151c990cc62418d9e8517028430586071d8503be9b186510c563bb2003c0071ce101c6aa287d8800f3a8c145848100a601c43338353228a12fc34f84f70552001c6ec84951ba9001e0508621000e412c24a8eb6800f010c16c80ef1ea63b740ac8303115e0ccc0038dbf0f7903be1c98e6b26a61e6c3df876f0f2e20b416c80430606484c1988007190a03ba310c0a11eca3afc772860b0c1f4d4c317948a89ef0a2c03883531d461a7c0508e671d2a3a349a08dbc80e30a2c24084f7130a183c15480708c1f014c2cd83d52a4a030c869843d02ca24a4624407189ee0a2c2408621087a0f7c1ea871900e20bec18f831d0d0a04749b3860f05b63d847a28ee10c163eda307cc511db62e72038c28b090218844c284f700a610f43078d81124a18cc03883010f5a303416d8f4480e3054c76e8ed500e21fc2307c5a50b26183c2798929188e3a4474384c71b7936067f48e0e930b13dc14584810c4201f403c80a51be224940a98a56924b3d4c76c860b1f8913de1458481087a0f7c1ea892500fa01fc03c8985063a02946c08301182213dc6ff4d819c16381c23f8e02930b3b7476a847f1db124966d18633a1da1aaa307c59b07aa05943074621887a02848258eb7092a16842d280a10b36164c75b862124e63aec30282a91d4e3f146fa93670d551886050904b08fe3aec3028eb9106e464c7f68df500f218844948165019a0aa49768ea68c4301e40508ebb209616942c98925130a13cc6e084c7188d12061458ea3014237346c086330902412c75b8ebb1b223acc24c86051d721aac41b82b123263fb47578df48903120431085d7107220dc89391930016000401e927b1b3d1846316936889033d4c7b08da51e82056c30884811c4518ce6c0843d06a61a7c6cb8f531b4a37647a086331ec9365e3108c489b0302846cb83530d3e36048258d911d6637043198ebe9b030b646ec8dd51b0236c46e84d97814237fc6d4815b1da23aec7b08d971e893b466d4815b1252016405082db1d6e3acc03587f09d5f1c7438c864106321a726d4c0a11b220b6c6d44dff9df63d5a6e6d2110c4924a6050892921ea3aea494c2db05b2377221ec0a107be0f341778353136d0a2e746843d1d46028438e892920963c8c025869f1eb618a46e6828b1f7612fc34186190eb23d726e6c0a120963c8c02582cf0016449c41c828b24dd24a621e8ea31cfa1a7c4944985804201341ed85a102ca033483280c292533a5431c8629091618249b49081107118e60508e668c4b0284158460f818654948ee443d9d46028421e860f0e161892307cf270516008479380a11d5e3cac16d86111e46164c2d284ed07be0f34178871d0e36311c49284c70d561804afb8dcd236a48247688fc51bfd10f62c985a509da3a8c0508f710c1e441431289850c7210f48258efb0096523221ec6390142122c880843d1d8518e601080a107be0f34178871d0e363adc7a982db0986311c49484750d5618e430049858042164c2d284ed01420f7c1e682f10e3a1c6c3138601130a3adc7a982db098624a24c2c2690c5e0a2c76c84c3130944163858ea2a203183c02582db29213dc67ab8f6109161c2c0108f6101421c7438d86251ee24404313862f0c0209a4770510181423aec0258758a1eb0b746e0508180964bda82cd215106140b630f84b29ffb05aca444d458296238a6a0c0a1055d2f56027807b0432030a4c6c3e9047e1e1489d88f892f73d8c86791a892bf008417a82f1019a452a47ec3d707920d7a471c2d911c5040601080f5020123a601080fd22012346abc88d0806f008401b800891a335046a2857515e122d6351816e88670e7498c443187264e020c9c32f192100864c6802080530b047fd40218326008445a897b086623a4014843111f910ce4af8bd511a110c62198431094a13e4ae8495f92be1b544684e77a19a220485b8e770e553fee20693889ff316fc21a4ff7811e0ada4d4c5b90e6123464d4857f11a125ee9d7897a9fe304747f84fe387fe3f8a7fac401221d3fce1fa91049fe341641854fef82060bba7f3c5130d5d3f961f694aa9fc70e649954fe18e8e1c527efd4e7228d0e8e1fb83a29eab1d1c96d4efb8142412c16d8efa936f0f7c7aa45d18e8a17420c9c193136d384e3a38e129fbb02eca7d441f87e6107a7e1c5c50a2d3f063429116853b0b6c14e4fbb8c12012c88a4f75823a3b6a21ac13508693db606b81709ed7035c0b74f5581420bc279cc3ed05ba08fa79bc0a107be0f341784bd58b662f5220ec3f708393cd61d4943c935f101439f940c805326344d7873b005126be4d7857911a13c362078f0c9e3f144c05e81728a8f) (q (ReplayFast.packedGroup 6 0x249c81a829120c522567878393125a225476286670ce2399c453492d865e24b24b3c967131226ca748d50f10fe1f7c20b8e8d87263c3a4b3c8c104d2099c15880bf0b0625424a6c6672a1e21fc78787df07523bbc4a64961931223044b3857f12c138f678785f10bfe1b64293801f04ce00b43858e911c7a3a9c08a8e8c9d4f11cc293844704d2099c828905d21364c248424e9184d2099c15885f1003e02fc748816b020a059422c905d213641c484290951d6a4042748c5f10bfe1b6429382671d1b494429e90511fb6426c838908505b23b02743d0e7082d3a0e1f494b1295939f612893f70e5939c61f3891c9ccf09a400f802704ce0ac40618e63088e577a714c8c11c522582731c5072221396e1dd8f0e9caf09ac13683f52b16560c1f14e3d84d2007c0138267077e38f24c4c989276e227a721c7451cb926267298147003e009c8fe80c30e8a17f42fc85f10bfe174c2858e43173a04a44c44e53877e3c3a6d2c3bf1b493936a7a905e9c8717e4013850f22a138f606182b09c630ea43894e29831e2392711c1e70a91386616c891c9c1f16f4a7b42df803e00c4136826706c20d7c36a81b885bb0b7482682d920d10b7616f82dd208d188605a8279055914ae34b873882af055c7be8f771f0e05547dc45118646188418e45058a0a14442958fa69c170c8c98f87f09c0f008c00c81129c071bec90b4da79b4e42da019c0330fd2501a700c339073a0d8a6ffc329158d37d619692812351379e20690e09bcb0fa4442888711121e143c987df047e09440a584189bc713fc12d4de1881a04d412a4daf881a36ba6cfc73d1b3d008609680209ba30fdc2d7937b1ba242ea6eec52503d615a26ecc02b004a26126eac6ff0dfa10f26e8d5ed1b3638a2172c0e105ca51326e6c3eb27ba106248ac3e901c22454adf4dc987d644ba6e3c3b7044937161f48ef3233537063c28877292936fe0c387851bd536f686690b69b6716f43984daf8b76438401082589b531e1443b8deb21e21c826d2c0bb0455367e2d7941c8fcf02dc055803484a70114221413b8276094c29c84b9027d123601f848d00d21f9a076c2dd01d9366e06680550041365e24893389b23434c6c6c3c5049117ce2f9839f067217d42f486009b031bd46f14d4180de484a3f7c65f0d05081603287ee818b08140624cd9810a11aa3bed22b23624dca35dc6bb0a721b620a8d093201e05447cd417b82f60dbc19b877d03a932e632c80cb02a6130428184b5100532c644288870f0a1e4c12888839bd6220c7324c518e8a1aba623c09d24d23aa2604c16723b5008601090d4973b008495649b7804256424c2c0212add0d9e01083668d7b008435e4947804254b2494c021245d2496010954a9237008492348af80424aca413c0211811207e0109194903b0084658481980425432407c02124651a6601086988567008415947f18042494a3dec02124591e6e01091f48edf008440f463980424c1231bc0211c0118ce01089468c5700846e346278042209a312c0211bc918860108f168c27008440e460f80423722301c02127e918060108f048abb0084769455380423c422a8c0211df113de0109468835700840d544d7804251d2259c0212271120601093ea88c70084948445f8042470221ec0210c0100d6010803487b745442f984bc86af454423585f30ac2157426b84592aa2006c25e8538866316f4379873080230044365427580fe4a2a138c15b269d04a6282852b1f2903be0298456800f03bc9088006818b00f4af3400781de09c42d085a50142166c2c9927304ea001c09480c5079a0f6c19886db0aca3364ae187128663008407782710b421694050859b0b2649cc13a8e8d018a09a438e871b1d8e1914300860308bd09d6050854b0aa2154c76383571c8509c601080071d1a03bc09480c504d2028438e871b079a166c38c83db0b42182c138861f21b218041af86270c8a19442b28839224e336c66c82750536011c65c86e51c7909c6010800701de04a4134871d0e3609c430d8d8d0c0109c60038e8d0c1603bc06282711e8a18b48fb8839106e449c8c9871304ea01d40008e5b08c6152c1ab427181420f6c1e6800706c2031438986db04e226dc60f42718e32031466d8ea305b61d1c66288190e5504a674681290c7239f475e8e828253484407740c581de3a3421e8ea31d1a03bc06280a10c0e126c241849524223acc6cf8f3d07b23d143518f490c520a3441c912704e20b6c77b40c589360cc41348483092a123c27b8481018a183c2598f790251183e30f86191e5503167ae80c51e6513de247848304d213dc259860f0c3e184c7b9460f8c263cba27bc0210e3a1c6c0948f4b1e92187c8da448189060284314921102523d2c75990d91c62203c146443da42204a2198c2691b5e120c2478d9f205a366a077c0071a8101361ca9188800f3a3424080a1000e023c1584007890239c40038ea301de0132145c0c3009e092a077c0a10e161c241458625066203bc6f38eed0c1e3b1a077c61305160f7c1ea831f014218ac326883901de449c27b8ea681df18ac1ef83cd01420bbc03f828b0c2620e441b9127105a4814352892901de10f49a9918f1bc20004909443d84c2028475f8ec30606195c359891b237d0cc603f83bf1ff903be0508e5b1d7608749a98ffd1bb901367388481000e) (ReplayFast.packedGroup 6 0x3e6c311811d2132416c180922b0f4a1eac416876d0fea20dc13a908d1182424c25183d90fd220cc84e84bf1fb2052c06380ec84eb426482d862f0c463a6c74e827500fe127c31f90a106420aac1b9864d051a181c84e835721450dce83a905b205e41041c6820706e6089455c4289a13240bc1098099851211cc04c8439a11a127416dc27121250266144847326e61d848c9814f0f760264460863a85134dcc3b091930efa416c0a787e9242242343dd88c1213a1374849421d9092217a075c04320dd027610c902e8087010c846809d1f3603ac841909905b6403c45590a1060608740a3816511c63f6210ec0eb210602747cd8043211a0b6c80788ab21420a24849909900a6125410e42db813a3e6c021908d01d6420c84c82892126127c180922b1a8a054c3d38fd90f7e0d4c19982db21390a2684c862f0c160a24420900e851302747cd8043211a03ac8418053093e01fc137828902d239ec15740eb813a3e6c21c900f01d6424c0b4843a81d710e4807809d1f36010c84684e321424d9c23980eb21323f6431792f089c710e4807809d1f3618d427180eb1fb24bc484c44e38916426221dc439201e012c04e8f9b0086423444a9099214210ec00591271072123c937443b859e0b6c16c909d1fb2138caa044398086423404e8f9b00de10e40a99093112a42842ce90988873012c21c90931d6a426221cc09d1f36185c7ec806f0602047421c8043211a01fc14484a1112a3ff40b590a10642484c51087a5224e375c2ca909d059e138c51181170876289c747929a8c2f01bc30b809d1f36010c84682d926ea052c06387970b9a20b426292132126124e44a90a0813b426404e90830c2e00f4034862f0926440443587e50c77427485085598d42424a04ec03d00d2010c84690990c1618bc04e921324564284807936708e612743f29092813b00f43d2882d224e388c9a98dd708e602067ec83532139010e03b90990c16156404e8f9b007a1f9402180812125027684c85590f5a424c04e935325861e5a2acc4832131027684c848301033f6431d80771c323e6c01e8e23105a15643d0900f05f6059c066813f01024104713921b0139388e30588370c9d386630592b51bbb20b4991922b201d1eb631d87ad201e42643058eb9129220dc9918fd8843b01fc1378289093e4264061860b10d60abc10e807320813766314826902b6126499d864f00ce20fc820838f1b36027c109902e9a830a9c176906f20b648246a0900e9b6b084c106902f1b3641026c7c6ef06820e2a26cc2310b7a147426c8e8e9b1b1474a374d8184ae09542c68d8c986f007400c81fc97c305dc1bb820703a92e7611a8481079526de0c395e310f926cea2393511bd926262a787c292cf1b1443a94708e231cec9c183ab0dea1a3c34988270e2125861f487d70fb243343c290b7041243a24adc50d2bd51f8e1cf87e292a316c4731494d87e63ba249dc06924d90a36314828c925b0eac71149278b7e3772295c40f0a55248600e8dd8923b16ac9ce48e5873e36d217ec21b05f9230623f8fec8be30f442f848a78e7a360244fc6791ebd22562509222901f0fc4a4a462b91ae18aa300c4070c011f8e203880e869b06a41a6479d87f626da3cdc3ef1de118e61cf86388087010c9b647898b8255621a3c0a1068d1dbe1db951c8bff0eaca6345f187be1e6a222c73b0edd10162de8dd50e690c960d38414863f101439f83248043489401092ba85bf0b047a6426d820e4dfa135c5f1063e11141fa958b04d6099c17782df02064e5c136448d89fe1a6a136c93b04d209b420194f90bfe1a7c7f8848c8bff4174180901085bf17fc1fa83b907620b7a2ffc26b04ce0fd417780d72b16199c72088e4888b17c41358267088a43144ad444592ee199c1f58e9084db199c00190ff04d239ac75183030d3e09b218fc31f12ee17c41348ff5088a1e7479b431f8be23a343c4831f078a562c3338c84863f1e2411c85ff05f609a4135831f0fc6099c33f82f301ae56c23f1c26717c20bcc34f86a1213641447ed909502b2238a3cec69f1d451e2647783fd0c2b562c3338ec48bff09ac13385fd11de099c1f48e8d1c9917f61fe8fee805b00b420b45f1a75e17c22fcc251060a1cb22f8c01f124117360218d8f231d0c2e7f8830b091b4034181900088df0fa4ace8419029a30da222c4011cad0b761f495e484db09ac1368e931d2a0f8a16ac39b248504461b08e5106bd00c62dc943a805b1f5c86688811cf9009e3a285cc803f394c00f802d112a009c7878111076a00c416e82d5123a0cbc44f403184ce41448388e191fb5009e44a8269003e00c4133802d028e229c0db802720a241748389031123a38a402382d905b6149c7ed909f0232138c27484bf212a421430b848d088a3e743f18165105a426c9159010804f22544538031003e06dc2f8826904ce0b7415880bf004e38a422d89512056123c81340278bfa17e42f880270bfe15145ce850d0b6243442378da312a10b5616a906c85bb1c2c78742d5912a00c400f81b7204638a4293891d04ce411c7368e710c2a391c46088e50f3a2184365894d0d6a41a416e82d50f12399244ac895114f0ed4787489584d2007c013803104ce38f44b085b312ce3c3c44a907120a641b482387090c2a41bc1589067018611cc7548839106e42044169061240a)))) (q (q (ReplayFast.packedGroup 6 0x11cc02f82912119019629e877680bf00e47cd849f007a426201cd099001600f4239803920b6017c846862d00ca1d548518067209e1d9c4188217041a20dc83a90412326021c1c0899b22c1019e032803d0072416c02f908d0c5a11cc03382a526a2021c83a85270cba4102032c03920b6017c846803d08e6023c032909300d6413c03382a50106021c83a900f02a2410446091a31d0901ae01c905b00be42346d8906e80cb00f4239800b09be13747ec909d00ca413c3b28203041a01ac820406589b6137c01e84470072416c047800b00ba019c1528025010e08a443881b8807300f4239800b0c5e00e403287630ec2449c8c98077088e020424e84df09ba42347ec909d00ea09cc82082fd209d020601e8077088e01943b0882d0f420bec01c808f00160174040904f06aa388483790c127b248ac0df952f2506403a040c065071e20fc317803d08e64da203bc065071e20fc01e847300161d5421f90a280cb0194075904e80d705f402e844709be136c438917e80cb00f4239906f12763f64133800b00720d54272909d0c0a00f4239906f1f8a403c6cd90411d9e20dc8c9862f1b6a01d421c4039a0de41d404780651fb20ad401c803d08e6017c846806b26d6413c0338083010e403c820820b0131019603b806500bf022c02f4077811e0ad2032d0751fee019c041806480cf41bc02f908d00d618b4134803d08e6002c152907500ce3f6401c81550f76026c84e838f107e4aac85187550cfe35fa033d08d0c5a023c01e847300ce410425684df0cba149c9a840678016366c032d00f029e4234316808f007a11cc0058217095a027c26f838f0eaa20fc95590a280bf41bc01e849d2126017c323847304e209a4005805d042e083483a904102fa39141c08035054645043f8946280bf00f424e90930c8e11cc005805f20ea41bc138820d208239141c083dd05464bac869405f807a12748498473042e09c48374047854e413a01ec03d0726002c86c8712807b002c86c90a30c0e41d401e904f04ce4cf429382ab054a41bc7cd905b093601a49b1886b106e20f441f90a1105a44741c7922b1276403c7ec93671b3636d46fc8584807b41d4075905b05523e6c01e906f008e002c02f904100ce08349b587990101017e134805d02fa391410d8087070207f401a85bf00be14dc908856480bf01748b88ead22fd011e02380eb20b5011e1548f9b090e0a22005c00b20dd00ee908905a80174264023908d0c5a002c2a584830ca6465a005c047211a00ec005904f00ca403c84c848300be0aac153907520b621542eb9041106e02fc15380c1255e416a02fc047211a4264241862d0076002c827862304ce0194807902f1d363a7499e87e90a4e16c402f8543055641d410a865d20820a9c82d807710d242840488097159601e405d813b03be050204bc6cd0ab902468b3933c80bf002c827933d007614d48e540478076002c827862300ca403c84c902f1d363a74455849f0ada42840239093092a4a6c293854b055641d410a91530121011e311856d093e1fa403c805f02d2134c15580c3253608942b0851d0a72499201dc00b209e01948079099205e3e6c01d804701da423424d905b1f3642640ad80c5012e18fc850415b9f36416c034815b213103b67cd804720b601a484c902f0076121c076815ba126056c9a640eda132121c076902f0076456484c40eda1320194807800b209e40bc01d804720b6025c85086050d42427204bc62f00d2017c181886b0f5218147ec909d09d20bb46044047a13240bc04b909d0c0a03b48508629008e4234243806b0c9e20fc1c79276808f426407690a10c52025c84e86050016413c032900f205e191c13a80c50c9e424c41f838f008d03b604b909d2132002c8278065201e40bc32082a520ea08449ab908d04ea0b6c062c49d2405025e84c800b209e025c1c7883f018a4d6c84940c5a57e464204bd0990016413c8178047212638d48c8908d08e601ac93b40478932056c04f8211054a41d2005c065201e426481780470086182c82d80971f36031484e861b01da20e4893935300163f64167805909d230243f790931bb24282076cf9b21320a34076908c851b010c82d909904de191c13a82d90c8e020c13492eb0632197c15b837f22621a7434f8404818b3e6c021905b2132011c1378dd70f3e449c1c7883901da4234323827526d203143149041214236dc975427588e6480a076c4870c21025e021905b2132025c893883901da0a3484640ed81064c3a04bd3530016375c7ec82cf213a13a49044065a13203b4827860b012e01947cd849f0946423484988c1242a3ae2032c09708e603b48279099205e011c032820526d609d43b1838f1fb24274893883f0c3613a400582cf0fde0b66850862926d1025e076904f0086416c8178047012e42746eb912710724264144828d8c1618b43264275a13203b4827902f008e375c3cf838f0936081204bc0ed209e010c82d9099205e011c13a83052142190417d860b0c360d4c7ec814b018e4d4c16c85cd0f3e12fc1c784590032014c8a08f9b056e025c1c0904084eb010c82d8d451fb209d4144d211211909d6316860b06a64274a458dd681db047484c902f0c4603b4020803b1fb23e6c153905b060248ac3d5882d0fea20dc13a908d1182424c251883281db0a247cd82a70512) (q (ReplayFast.packedGroup 6 0x181e448860389fa15b2300c693135117ce117842f085a50c4ab645efa3fa262a2e8c78524c5173619c894a8933111c24c86c51e42577c3338e4922f517268b986710b3b21ec3ff84ce8b2b1b1439185878cce3c82032c5ad00c915b6214842d1c7e3d622b0c22f085e10b42c58795216d0e3e117842f085a1f0c1c7855d910a1e3c960438f87d608bc217842d0f860e3c29b4559865a46ca2a9c5552855154605e82228a6f178c2ed88850f1e1f6439590b71016105a29ac0bd044d13de05f8ede89d716fc9de44e984f60ada273c6c52b81138e135825c89bb0ce41cd8bf5169200d226bc2c1078e0cfc17890fd00ae00d2269d0cd110217e2262c27725d1130e36186d503562502259c42d085e1f0a250c4470b62069ca1b86550a4203e41b984ae893316c49949297030e21f4a4186548927141c257448187fa040c87e446387d643eca38444586024b3c06a4443832e0c02220c5bb087f0a4412c42d785ae0b4c21ed285047d10ee1f3825a88730ce4aab4405806a06dc0de80f72a4d0f761fe824887b31cf44d4438f8b0e2044436438796a22b2c0c78cd6808f1acc96f401f803e011a01ec01f00790e1600f8b9c8703007c202437f803e1c42010c01f00410dd600f8d9a86e7007c3f34367803e37521abc01f1b5d0d5600f85f286a7007c6e84303803e257a180c01f11d1040600f810085f3007c3ce42db803e0d9a16cc01f128d0ace00f891a8547007c457429d803e209a148c01f103d0a3600f881c8513007c40c4275803e1f8a139c01f0d3109c600f82b284d7007c3f84269803e1112133c01f0c71086e00f86368423007c315420b803e189a102c01f0c4906ae00f860282ff007c300415b803e15720aac01f0aa5054600f85508277007c27b412b803e06aa08ac01f09ad03b600f84b281d7007c24040c5803e183a04ec01f08c5026e00f843c806b007c01a40998cce4d2204bc1ad12a2167c8994091848609141e280778b1a096200fc09100ee007c78783fd07261852048ce5b12ed0206284817480ef4ebc477897707d2099c03b84190fb253d400f407784d60b3c00f407587f623aa039d177219e42ca035c2f9048501a62db802680cf0fe496940658b76142c2e8404ba19a220485b93e10e55012613d8ed6808f16cc25990d080871abc32f86b0807f1d149c8403d827204dc01a881f2a0d00ee7e382b4807305dc036874c801701b4063812a800342640059083091e41bc000800b007612bc01c905b00023e6c0059083007e00f441f838f040a403c04190991072449444d84bf224e09a474d8e9d00860e1c4de8fd9209e03340b391c300ae04fc20687f12392045418983fd07c6060c0bf80458b920962021c03920b600047cd800b210600fc01e883f071e08148078083213220e48928837232609a401d8609213a144c35090a10c523a948468049205e010c0aa8fd92386366c3e04043807a20e4005908300023e6c01f883f071e081480791270072416c134809f1b2e36d483a8fd9054a4dd4827403d8bae426201cc00b21064264304936300023e6c00590832132010c827826700d220dc41f882d071e48ac1ba893b201e36d47ec4001a132002c841803920b6460c01d80012126128484690990072416c317906f0016420c41b80671bba01147ec400180024274837803920b6010c827805104ce4264317800b210638dc0328eb51fb242348078165019a1394176807f241247c4275879c8003426401c905b0c5e41bc01d800b210618243278fc5107220dc807912500f20e1c7ec932302ca033484684a121264b5400092450bdd00e6837803b2132002c84180390c5a42342509093007a4274261829d008d00f684c80390c52428400590830cbe175c41c9125224e0a9c827804b1cbe16548cf84bf059e428c30c86828073002c8419099007a18243278067212620e489291270eb2428c01c92ef209d019e00590832132182441c91250886149c41b9193007612848468759009201d4851902f208208643ad817d0eee413a01ec00b2106012c023403b807641bc41f838f106e20b4033908d0016420c01e8f9b007e4264102900f26ce480c85086470f96416a033c00b210600f47cd8eb1213100ee0059083213218248fb8651211a4264317803a807b4264033908d007a416c0059083054e3af48274067807a00ea02fc33f284100f601e909d2132002c841860920de017c846885921421564032d0990c5e002c84186091d7220dc71b8ddd1fb1017e837806500be403a032c00b210642643048eb500de424c435849280bf01fc075904f007a42748378051213218bc00590830c124d9c850886b24de00040398839106e44548209125105a12fc6a08fd91c6e424c0b48049013a030a01ec0eb209e099c84c862f0016420c304864f107220dc892882d070e3f64155906f20ea48ac273900f2082366c3f0902e8073002c84184410092130c262902f213a0e147ec400ba132019482780391f3600f4251909308e6017c846862d0016019c41b919300ea2304820900f01d6416c1348d9b20de25247ec406780ca413c305803d08e6017c8fb908c80cb00f401c8f9b00160194851853d0eaa35fc1ae90c1018206ea032c03d08e6017c846862d00ca410482c807480cb00e47cd8065054e416a032c0391f3600f4005817d04320194851860700f6) (ReplayFast.packedGroup 6 0x2402006c015001a10bc216822f0f9e15843eb81d506ee105a26cc4a109b20c7c4b992f5129d136625089a5130627042da9513223615f495380f91326065c1b983bd286600d2250c75b135e27142b889c0879b38941239441079a182c4c1897309b226042bb84a112e1182e12383e5034e10bc216860b045e15843e781c30fae4b84112460ba882035c12383c5227a182ca2c89170c2e18da305c1a70a4e1844305871f1b72111c45b85771149182e0a38247078a510489e860b2a2603e422384510c32244c4e285c1051a096230cc577132609a44834611885210bc2168e790a8a1f3c4b3460b8852269448492bb23b61cec02c90848a6f14dc4d685710c22182c4ce8f2d12ad182e4d6860b0c321d8489e8e252882035c2e489230ec618ea3b0c9ad0ae2269a31dd13d048e510444b863b11fd1c7e4ce89091152091ca20863b878e0f1407e80f10c7518662bc88ce8c2326b42bb85710af210a43b086110eda1d9c46988c71196111c3a390848c2326b42bc85710aee1d84308861921821c7c3b284291cf210ac73f800d000a22cc4c78935065e127ca1594d11d12311c6c44765885239e422389528e3f1c7c45044a18a0e12823b0c9ad0c1615dc2bc84290eca1d8448388bd020a38942238891120639e438f460b885e10b411793950c151db688d877312fe069c463476781f2042c2da828d0ece263c3ad92a7077a065c1b982288ecf389412381a712e20f147d191328c2323ac1e281050c2a234c46586110a122dcc8bd46159dfe04142da86148ecb1d84a2088bc8c2b544c0cb86148ec713fcae84761922615c4487475b930215c44bf471f87d610bc2ed85d90bbe10b43e787c30fae208443a888522c63d8c76587230e5a0cbc346871f249514de29b842f085a1d841239335078a0f9436294590eb61c823b0c537134e1d84329895c8ec315f44ae90e50b1a163c98987630ec2241a3b1c42f085a08bc3e188850f1e385a3b0d41901ae4bd40d28637076e03dc1b9822a8eb721d43e7822f12151d660d2931328320c040f280a304451c46117890081230244a2d81a3032e18d229bc8cf0b0615fc4d387110a6e15840e3897907ee4eac4b5474d8a3a16fca7083d51d9204ea388cf2d1202254c35dc5bf1e5a14742d982310e22434485d8541048a1b441e283cd089e1aec12c80cf02751c462df851d033e06c41ea8ec9027600d423384ea87ab16fc28e85b30462095c8698d9102760f5493846cd87fa4ee2048c1e128b2516c04883cf078a04c485d953b06011a662d990d08cbf214c374465d89fe22e232ac73b1b05194e0f081a51b8d194629281eb033a4a8a327c69306611676214842d0b3a543a326c3bd1fc1190632080bb044119060ec81e3060118ee9af8635051a095231cc6351b011726214842d0b9118de214842d11fe17244844627885210b4491862712e5185612483c50c6a09546c881dd0c2a0a3231ac131025a00d21b6c1a7048e544ca2083c701f24d7c1468035078a0db412a462d881a09ac12a462b8c5210242d9825521a607a42cc8301088a1892314c13128ad189e33884ce8c4b03b492846158b321112308c1310c2917ce3a3894c8bdf0e7c99545738286423a26dc9b5071f136c1c791fd0ae6262a1c7c38f134e23c4796895c89b7136c4d6438f8bde0e3c1de8749045a10bc21687170d8a18422f7c38f09b647f42f785f3131d17be3a4938d0b7608b448584db085e10b43e1878f119e36644d644db89b60e3e1c7897889b710a48fe84db097e17bc3a490852822115c84d805309363e7226dc74909b5188e9668dea89b716dc8fe8429210a173ca0885d309b611548b8899d0c3e40c429790a48c2f1c6430b461ba5764d9c3c44619a5ea3cb4469461789b2510230ac12d01da3bfa308c7cf29a9183e095803508a615021c7c745071e142c2e9460ba4ea15821c7c38f1331181e00385a88c0711a423585e900321162300c459123913f60449150871f0e3c8fe860127aa13f2300cd9f071d17ce2f985810af626ea2f9c8d30ae623522b6c74108d24e8c30044fd931622c430188f0871f0e3c29391fd0ada13f44dc91eb0a2a17cc48386070c16237a2f9c8cf0a6f0fac216842f045e1f1443e87210f861e3c2f185d91b3214dc43186ca89fb15b41c789b909fa44f4485842f085a08bc3e2887d22e624ba27ed1fd09fa4edc2f944fda3fa237c47393b7045e10b421787f90ffe1f0c3c787c50fba10a427e888e8be710bc216822d0c0e17cc2b087c50f86162c1c981c3110e1f743c7878b0e5a1cac8b182511eb21b6c1bb83051146227498c88a08c1715b41c788cf0af60fac4ae81b31b0e244c026896c8aeb190c901456d8b760e3c2d5942686af0ff485f80f7217604241ab438f871e15d42b685730b024edc2dd91fd0e8a39742e7858f0c1e180c45b860b1119183e45d88f70c17516c0f08609a3fe159c37b92028adb4edc8fe88a50e8a47f472e85d311ce13e42b64575871e15d49db88b28aeb47f44c786031c8623d21c7c9b9134e0e3c30444fd89fa0944265814b22c50e3e30585af0b8a1d149c889ad0ae615d41c7460b8b5e47f448385730e8a4e444894609a3fa4edc304860b0c0f181c483460b87d208b4217842d0f9e15843c181c3217252ac7ac88a1030e371c4464609885e10b446f888f045e1f3c3c18f5911e1))) (q (ReplayFast.packedGroup 6 0x1cb439582650d6e1a247b7464b94d2171c4118785171218eea268c268c4f315c626857f093231920b1d42f0c8a0a4c381407382c60c140af40479aea4ebc5348627008e2fec31d8b070d2e01cc8e3811d04a243343eb8eef0c9501ce62f832f00e6192e34b93831a2d011e5838a69275e189c5fd863b008e35dc16082cf14d2192c27c84ff0afe195408e815306a237348b186670fae433444094e71cfa0f1415382f08cab09449d2878f0f2621dc44394712a1e1cb4359860d043b492c10e86ca8c970fac02682c10b8e208441194e710ee101ca38950f0d8a199c4a08cbe808f35dc1f582fb009a317c19781931b9a53443eb866b219a220485b872b0e5a18c43468853008d18ee9d78d388b2b16543904637800a0fbc2e391171042208c44088770e56570439186b30c621834335882e8c4f2fec5348d3907d637d4654446f931a11bc0a5c14b02b2550a30cc32f2a9d10b671c882287330e6421644418cfe45d202ac5af26f642ec02a8409088203348704617881a077c1d58d8f05420e2c26bc1ab09ad17de37889a88bcb131438a45e387f21b4c141867d05e64e84acf86b100aa137c8e745df876e4eca088c3f904ee0ce408845db8e8a38422ecc7d91ddd16b62d6850b1b29060e0c1808703f9162e0ad83228b0f0b0420786971052443c54386c10c8a06ac87e45738d8a161a1bdc22f219a22041bd87cc885b0fcc19c8df70859158636d94d889b70ce41cd94a089971e0c43a8f391b9512ce0cf9132885f56c42fb958c885b1e3c442872b216e1b6c0e18fe2800b185c00289b8877b1e0c41088751cca2d942e34005800a489c39d83bd1b0510ae13b93fe800b001448543bd885615ca006c0bb02dd0016006822d085e10b400283f10b161f143c5887d252e07044d34005801a08b4217842d0f8a21f426593f3001a0fc4002800d045a10b421787c510fa4f12002c00d09b610b4217822d0b161e2c11f80d72b3212cc41185c709f21f1443e852722d2372c00684db085a10bc116858b0f1608fc25988230b8e131c0028973001a10b4217822d0b161e2c87485610386082446683bd04490016006822d085a10bc26d87c510fa4a5c25988230b8e162c3c5823f098e1f7c3ca85e50bc600142ed85d90bbe024430c84188c3f187c22a44cb830e132a311c277280d186e36a91f28c2f10bc216800d28ce221439586db045a1f1443e93f30c2e1d1c386461792f2136c006842f085a519c41185c7045a1f1443e86170f161f642f285e3000a176c2ec85df07d2563420c8159252e1c8c5b281c10c333ce40084617801a08b4217842d0b15172614e870e8b3b0edc29bc6d50e2d136637b86ed0135133e163829089970034116842f085a188a1eac6c51c01090612081b107aa0dd410d808509d50e3e2df813b04b900361c7800d13691286a66872a8853111c249400d801a23c2085c0f9021600d205bc247078a516200ac7eb09d60214069826b027d003629b8015016e0034214857f0af2270418f89ba8853236c469831f0ae22352006c0b70bc6176c21488db118e234c1f5857111aa1bcc22488bd00021b9c3c0800c88931bcc32a44298afe15e44e0897f13761bcc2148655121d10a6217842d045e1f3c2b087d7079b083cab640b7885202dc1e688db089223542bb84a111950f3621485830af20f34224899109431cec134844d210911262e086bb0de6147430d8564879b264c35d89c4816f3cb44b48f2d016e112411784b30f1e0f3446a90b71e4a155446286f50001112645e857912250f362bc8962816f383c0e18561121502461f585c70832054c12840218822008200ac0910a6e005479689a6802b005425f8429079a1b1422489c10e7642143aa80b6889312fc214842d227a3894a2080d70892128443d87ff099e132c33884ff0c751286a388e3312451126217842d045e1fe43e287ff10fa51c431343cd802a12fc217842d079a44f471281a728824cd42a280d70892260431389830aee1ff44b887cf089a08bc134890288931674338891e879b270439d95c8812314dc04883cd089257544c143cd8a6e149c04884a1079a1362299c05923a5136622489831c360ef448b822503861582224c9af12f10f363628015097e10a4217842d030e1d542998e790f9e2022048c5710a6e005425f842901220f340d289630de61cec84287550e190f3629b8091002a0fac2be8527097e10bc21683cd10ea112405b8e970f9d02de2e4861f09b2117422a86b9016e01641158243048a1c2c1e2858d0e691726214873b2109136630f845d2ae61b62224c42f085a14bc70e87ce879b149c25f80050bb617648b987210d8a14bc6f693512042463c89388390c9640aa048c3eb0a4e005425f80910e421b144b481a5076e26ca048c01510ea21ec3ff8091126e0f34a0c8968879b10a421680d70206197426540918ae2271400a842f085a17248f480d7117250643e780910e21005600a89a525ea25a200ac3cd09b210bc2168015133a185c4dd8577131e112443a87cf0e763a7a224c3eb0852543c39086670d8a1cec28390850d4e1c34224868f0415185e1f5842f085a3c0c487822f0f861f3c3ec88750c231bccab687210e760e4c8c640158ae200544d192f512c5182e1df90b4802b0f3426c85710bc6176c78186f300021b9c437925907d6080c006890925ea) (q (ReplayFast.packedGroup 6 0x546c0cb80c1006a03341ee858f0ace4e142b4430387fa4d5209fc1e1077e08a405a945b2a360894a2c83d1078a04fc01580cd060643dc14494e1037d1d7e3af91a88e670a5c158415da352048c0ae4683962615fc6be418383060c7221ec3e90879162610595cc8967042401a41d583aa0eb63bf8016874314842594163873e4c620aace150d2e103c39d8f470e661bac0d540398f2e00e453483ad07424fc42c480310e8a0efc0b191ab0e2e1c54369815502b61abc2858683108e0b243818799880e503a0b1c3bf23561c5c0b187148c33191438145898c321f821d0c3ad00724fc41d083ad007229a469c80310b1203145c48745077e1c5436d8bfb1aee379439540c5818a1c9614a80a929f516262dd840d1bce096409b828d0b0f0efca6f43a194d21e5c01c83ad0fc61e641df87450e2e1b1438a91ab29be1e7c2c385c504060e8431e81ab0e3e142c287814106a61a742f58459265240742c4901a87431d1462886a90a16199c39280e3074234ca3f1c3bf0e8a1c5c38a91ab114e1bc432a81ab053a1a3c35447998e8a4ea49978655877e1c542f287172356535c974458796e20cb45a343ad80720ee41d6414ba276052c73243ad875a161c3cb8a691aea2fec0a5913b1cca2e22325c1590b8d161e3cb8a690f3235d45348d3907d60ff432a82df04620eb42c3864b0b8e2084411882b110221dc3ef95cf1aed161e1608719081e0f8c39d85868cab1e5c32a8a68875b1e5c5348655075a1e663cc8d388fc330541968c408cab195469c47c1a93a44847654045881a0b041fe87a7008a18b4135828d293e434a022c1d7032e01123d4c66713851e5e3cb874520e11e7e7218a690e8a05043cf47978f52104c3cb47a99aea34e453480390f821ea23e5c62d0b2e065c95047c187d610643ee88010b8e192c97a8ce88cbf197c34647bb876e1eb639d87168f5706ac54390fc8f532e241f594d1083257948d986c50fba061c40085c72be2357c2808d6f1e0e354a3d3c3fd1f1d179e3d885e68f4b1a5c20782c1150e4c523d0c5c7223e45ca3cfc35320211e763c290c88ecb1b14aea42bf857e1d921a9c35317f51e5e01c83b91a711d26a5b949c8e3f1d14358403980722c1a353c3eb1b9a534420c866d0cd21f5c440872b0e5a18c4359879a80731a9c01c80d1008e1d240188c5f14d20cbc64887d70f2e1a148668bfb04a21c7c08e944a8e93011c03286a70e9203423cdc68d10a21d923ccc32f18bd1e5e440872d1aed1e5630687898d9621843a8471b8e3645aa353c0d10d4e011c01c803105822fec3c487d71dde35dca778d168f13433438f8d77080e539a3c0c6b30efb1ba440b87508d4f00e41d6c2330d4d0d5e2d78356807303440238039195229a403283ac8eef1b144a043ad92f62fea01cc047075a0342002c0050071002e002800a8ee70014658476d800a220a3b3c0051df9005e0028016802700140094765800a1fea2f3c0050bcd1d8600291be8ea3001440a474f800a1d3a3a5c0050ea10eb61d6874994d2357c8f48c5e875b0eb45348d5f1eb21e143ec8f63195118ee16182908b5b0e5468b43ad875a1d1453481410b5a2edc1a990108b5b3d8c3eb90cd0e910eb66af874514d20eb472e8b46875b0cb47b187db0eea2e2485f91fd01ae0eb46a9405587fa01521d0cca112f62fca068cb0701a234e402383a10e9653942d68a6917124f0c31d8783219a2fec38f83a50fed1d2e0238b89074216b4534874b17f60d4c128878f0f0a51346f98deb184e31940c386d5004e1d6e2cb92648e97142c3a584038cfe1ac21d0cd5f008e2e243ad803114d252740718783080643345fd871f074235da3adcd5f14d252740718783219a100c3a4cbfb06a60942388c3f52755100e3a585bb08062534afa938d022e06ec3888fbc8e3f45dc68b4711831e33ba373c32b05761e6a360c40d046619fc1fc82c111ae4c548a48f37021a056c8758e0a875b0254a8540d181a234e40238bfb07ee1d249d381fb25a2410a1a9c1231951057e128937702bd043e1fd805481a3011c1a98d38808f35d40238b0680cf2be42be8b0c808f019c02383ad01a229a428084ff09f2043c1978d5f1aa653446e686c50cce15fc7908d6e821f140427f8c5f1abe354c33f810f23da1ade2bf8d6e81a329a431386b718be03446d685c710561f7c7778cf5197e1ae6a8291168d6f0fac534825b0cab0cb465443ad875a34e2068c2c107fa103411988d72292528c0ad83231c1604e409b80d121d5189e197843a81a3164c17c4067960e0eb453480470c4e19546d692bb244e10442e08233230e03448a6806719d119561198b890caa1a9e2068ce90cbb0fe410882770cee3b5a32ac2cf1a7219546bb828787e253448b195e51b9a46cc2bf87d7042a1834440934524960a1c3954655865a32d463b827729ea22143ec872b233615fc36d839322ce32ba313c62718be245469c462796e22cdc19791e9087653446e68b8309f21404362857f0cce2df47908b8e875b35d431383ac8c9713fc6af4627a78633a21d6c0470c4e100ca64873f106a0eb48e683f5077650bc38b4627808e2c1c313840329c5189e201862707ee4732313ca690be635dc32584f909fe14045c4822d07e2189ca26915524521e0c362860d0cce19ac2bf86551942325c7908cae8cab001444082bb0f9a) (ReplayFast.packedGroup 6 0x16f41fe85c5069e43040a788550a2e05f417e8243217640a408493590b1e41ec2b281f90112030c7cb42fd8b7a2f5417e808921da51ac89f42fd8aca163c1ee837506a105f63798001218216f444d85690ad640f41ee8525106648449ac84b311ca415c83d807f06fa3e5c106849115b1053e86080c90de60ff40a7817d04860bf429983498e761c3217ec6f300020bf427f8d5d0e7614b217ed07b205238b4848417d8b7a1bcc3cf817d0692459417e913f08ce01ec25643498b7a1bcc3cf817d0e320ff411884a5011207dc205834885fb0e7c380414f8b7a1bcc3cf800121820ff439d852b130e45e46d987350e1a1c5484d9011240e1a841e891d320e20bc4842814f05fa0aac7168f8a8f3f15a43cf8832869f11240644349895e013c22f81bd06920f8c1a787128fcb0cb4561470188161c041fe8231291e4b4c99582c30eff07d40f680348703104433b867d06ce0e0434f90128ccb1a3c33243cd876a1c4a064c3cd116228ec45880c9079a430445b877f0fca37f43408a570b0627623f2d5390fca22ce92b921112591f964fb87e511660fac3f185c709f628ca3f1c821244220aa3bfc7e3079a03243bf953891733bbc4e748b1879a03240d988b0916729142be8a3e9163295c2be8a668fcb298c2be8a548bbf27f42be8a028b9b1b1474042bf873e1732064c3fd1162091c1e68a6d11620f3416788b30bbe11cc52688bb01920eac50087130d8a51c443a8dfb27022892064c473149a22ec23987e513ee0fac45c8a4325260ddc36f86e328e2543c20b93450c1a1f5c32b90cd06f60944131830901920afa45dc6db0fcb1cac44388010b8e22243ef888510ee51c4a87916313ee08bc9d28cb90f8a14a451c45df91620f3445b85df27761f9444d81c31171177e0d285df076e1b6c26c872b058a221443b9313034a0ff4a38950f0d8a199c99082f501ee1f9c1b98226916f0f3452648b38efe22c61e688b1036628ec45881b31bfa16cc1e683fd116e474485d840508ce22cc2b581c3149a22e64578a00916706cc36d86fb116522de35d88b09167293439588890fbe27647778a2e91630f344ec857f14cd22be1f590b71b4e1e3c455c39310ee22a6a6c9470914b277c2bf8a6e9147221443b88168f3f15ac44d84670f3e0f72450c05b05dd227625983dc8d031a0474747e587fa069498987e49137163c98b4681a7a24cd217bc28324aa0bda33cc6810cf2026a42cc8590069225e16f8140912313642b7488f897203b227ac4b709e92236382870906c50d2e050834a91070bbc1eb957111f921a64348ad490df14046ab486d8a0213fc6a7486b8b0615fc6ad46d98db21c32271c40d09c5148e291856890d30e5466146618cc2227a431c51d053a1364430c4512bb5216622f928690ab140427f8d4a90a71404aad48518b22035241ec2c110792026765880915f9211e9089367221d0ab61d482ac9083042413c82f2907b0ff47b4482783ce10ca048c87510fa21fc86688010fbe02423facecb17dd1f9e0f287e68fcb092c259c0f709650f361e687e51e5a33b23f2c7f50fca0f3467690c104622c2c4138821219a46a48bb8cad04ce346a413c57f0b8e13fc6b343cd8fca1fd486083fd079a16cc79691d11bfa42ec202883d104e39da41ec8211d963372413c5c5010a119c03f851706a12026765865f8afe3572266c63128e2543c35984cc879b1fd43f288090cbe43041188827079a25ec1f5804d0afe34341338c9e879b3b2c410882b219a1f7c1e690b6904f152c413465fa182197a419c3fd0b1e14941ee90bb021206f232fc54b104e197c418c4ff19b9197e4bd91170b8e2084411882b110221dc3ef872b19ce197c66e4827904e2bf2404c7e50fea43041fe88090b663cb48e88dfd2176101441988310ff242dc0e18251023a445c2e38685104222043958aeb19161b6c0e3856b19fa022c1934833a35220c686688211d9634ba404c7ff0fcb20243f28cec905f13fc6b148098fea202486087e5105e337240fd117103e171a417c2030a96209e27f8ecb222e207eaa18821104620ac09088770fbe2066440872b219a42dca38950f2ada1acc3068ddb002520263f28cc88fef13fc57e47f590321fdc4048bff21821fd232fc6312a1e51c477786690d8e197a40ec82b0fbe208c43b950f28e23d8c33386c512822ea240cc7f717b6202640487e3161620562bf8d72901320243f190c107fa2054084948f0486016c4058818902b20544044819903215fc63a87ef19bd206656687ef156d205686087e30ff6517c40a88190fba20047658d5c903320647b18eef190120667b18ac2902b430440a857f15f9205627f91171d962084440872b0c6220ac3ef882310ee1feca2f854b102a3d8c1f587210e463bbc36486c70cd224f43be481590561f7c4118877102a205e1f592fe902b3d8c55b480b85820bba404c7e30fff2bac3fec57f1a6d1fee2df840d21a609640f5826a8ff313fc69747f78fca1dfc5e487e521822efc3b18bc28feb57443f8c4ff17dd1fbe1f5832d1bc51eae28e85b114b51bfe16085bd081e1a5c29586fd0dfe1eaa3f5c69701251f9e0ed8034894f119c25347e5a91e0694989941901ee00d40f28dc68fc70ff42d983dd048242ea3f0c0f701aa16441ee479f81ee0be23cbc08500691dfe3d3945b03c216fc1df94150452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c1fc80c909d619941da8277017206e4a1f88828ccb12b425586a526a20bcc02c91ce89d713ac0a54661914a27bc1f595d1190a56c48cd84c72be2298a321c14b01f6517c2df95390a3a1594275d12b268d04361fc8281021a06a4441442d818210b2227ca3f09f62902216c64309590f4ea6c94d0863741c475088d70d5a4254348869502a61ef418d901086cf16f433f85b10a3a0fe435183d30e720d9c14186d722150f4e1e883d321e60bd21b3c72f06cd0e0636b8860850f14742b28089241d005628e91ff03c213ac321931307f24aec1c086fd1fd602148ea845f002a0a0c332809a81f703ec28e814b01921b543618287089e235c0ad842d0a5b19fcaed931509be1aaa216c6d506920fe42168b8d0ec62e02227c0fb02961b54227867f1281113e07d814b01920a1c227846f103a1fd2227c6d5069214b439a87e10ec62d021a4c6f306910a1e07d814b07f203242df8405050e0b0420687fb21a64adc983844f1c0910162df82330daa14748f992650b62576c40d80070a76198420242878892147416786ff07d2211c3eb87d911021e147ac8d63193a1cac19686db050e47fc57e46ff8e6a208c41588770fbe1bfa0abc44f260d03ee3f280fb02ae052c1fc86c311ae056c216867f262a035cac692a50f0a13e4ad2442d885a11bc3fa47e581f6055c23783e90fca0df45d947e582ae03ec23783e92be22fe207dc1570296032407d840d05820fe4119914911ae056c3608323256e199c3fd82811c92202a07dc15707d2052c1fc82bf103e19fc42c8419082e0cb41c98c7f1dde09dc9a393d314521f9415b807d01f60acc1af4859903e19fc3ec878527ae5632429c32d1959207e1f4881f108f106419687c11939207e1f487d90f0a3d64af88d5c8fcb3d8c560415782ae20ac3ef882310ee052c06486fe8fc320ac3ef8f628dff0fe47b1950f1686199c13b8ed689c713fc5c0415782961b0c0ab80c90dfe1f84591897b1686235c27147e181921cd67658b808dff052c0648ecb17022e1c2248b8d0d8215fc5a18a810cab0cb47b183b70c1353443eb86c50bff220425041578192055a1b3c89f06cd052e51b814b19910df619684188297052c064837d0bfe2d4c2378bc48bff2d4c1f484ff09f2337422485ff19da339caf8916302b24a94ac68685246917fe33f85bf0466147479084470b621984a28829c8a5747cc72893e489c7056c980437d829603245a995a50f0a21dc7ac90b919ba51c436291f306fa339a270cced077e12821bec52f28e1052e0a58a3682af2e1c2be8b788297055c064814b0a0234945f3846f16f1052e0a580c902ae06fc1be8d3d0a3a171c41088230f0a21dc2708e1f16da163440744e190ee1e1458f87c1101e16c45ec437d837e574467641bf8a3a16f43798e0f0e7636cc8778564829708d406481570a9606fc1be820302963314205c57d1a6d052e205814b0afa207c5fc440b99b615f4678437d8b7a1bcc39d852b22f219520dfc0c902ae152c0df8cc906fa052a1c3c123191506fe0dd85bd0de61cec295903115da0e1c83885830afa1f920abc007046616fc0df851d02ae13e442a85b10cfe198420585a9080b12e409d834f89c253820abc0c9037e14742df823302ae06fc06484e30a3a16fc119834f081a434c42385650bfe171428b8da30809138e0df851d0b7e08cc06484e302af078430491ff09d61bdc9c29151004600642ff85c50a2e044c0ab44e38a3a51bc22485bf04660d3c20690d3108e159414484e30bff16c433084e089c7171428b90950e1241cc3558fc110d10d3e06484490a3a16fc1198007069e16c433085a90972461c1e283d109c2538409d8453021a22842a044e18dee218a205c453021a13c20dfc1bf046b140466a41bf81921bfc2e28517081608d40df85ff0ca908d60f0867f0b7e10348be86090ea61cd408684e2837f078433f85bf000e08d40df8734846b07842df91ff0ace1bdc384938522a254bc11341bf89aa03ec08684e1046a00d40df83bf0f3f02a4113440b8b8a1bfc28b8aed0cfe102ca6187fa8e6b2ca4179440b8816160c380c57d1609102e1f5840a8dff332406484490e02032422486ff0afa574467846ff83c2336c37f91170b8e0cb4342882111021cac36d856b242231bc206910e8e0306ec81483870afa160cae88b0e8c1307842df86088dff096c1f48b508a6713fc3af452d8a5a11bc5fb8559177514b65a5897b16550d3e1a78a330b06273a1a7c34f10a6171c4118785169e5274663434f869e14b428095d08a5b0fac20584ff19a5102e12d832d18dd0d3e1a7858315a9052e1f5840b16a257c45e0814b0831102e5bd846f17d1101669187c116d10df6280857d0b062c3c40f8a98846b08d4715434f9a5a326c6a7855916fd07e642c80fb006901860308a3882fb0ecc771414f87fa00d425981a304950326064873b0de6053c38a870d07261b142318a4c829f03241fe814f0b6637f4707817d034e1f9c07b824a82fb383c37985bd0a3a159404485b3036637f41fe817d033e10120bec3fd2175053e06483fd029e05f40f281f885fb048c653417d81921bcc0a7856b02fa021403f82fd0b8a0d44860851685fb032437983fd277605f40fcc1db0966090c0ed8f0307fa068c3f3845f0fc21bfc0a0417d8de616f444d85690a4a22720a7c0c90de6) (ReplayFast.packedGroup 6 0x13e439d8359051e55dcae88a4c82931714037851708e61a9435184f90e760d6416581f7022e05247e4906b20d2419c25186051d56216483088390a4e449412942cb860e34bc3d08c3c83ef0d6439d85c500de145c35286a309f2109c41988591b261b6c0fb85bf01f6400a0fbc51d050e159424e8465059501be1ac806f03ee29344f7849f142218be2108a1283ef045c8c0410d8ff213fc5c0891518a501be1ac806f021a27645008a4d07d6013424f8a0b06522872086c06f021a1fe427f8c9d12f62fba086c06f06b207dc21395492a6a0cb4086406f86b201bc296ca4d093e135e51284bb8652284a24fcdcd089b29843388a1286a3434c1e888511b210a3e2138a4c80df1cec1ac806f0ff220bc27f8c9d15fa314c685832d07ce0e546e6824181324d12037c5bf06b22074239835100de02b4147851d1b9e127c34c82410899127e382872f09ad11362d9851d04621a6400f853f107612ec24f844d09b2159226bc70b285d0c1e196832f2ba23062147c7ff2a6a0cb4197857f182501be1ac90192156216428e86fd084e175c41b882d00de429c26b852c80df18bc037828f060e34bc4218c3c90b31ffc8b187dd1002202240ec3590b7e0d4440e88592a7e2bb242cc42715d90b2e2d9853f0a820a7416580ec908f1b0c369809a859712ec165483ba99e14ea419cc93188a508c69a481f98c647a46b1481d8b661bfa384c7090ad51fd615782b500a2030a01bc2c1006d1f9600187e507951e7643b879c86b30d643a380088fe709dc76f87f3055e01f44c280f70a911fce02788fd28351e769e2879c89af44acab542a59b760b04152829510163b5c2598343035500de14f84d7006e0f8a3f2c6672245135e1a082a109ad1f862c6921e8eef0f5c0c2845e8ec74d44ad1473985ea1aac1628fcc8e6b09dc47e90f68dff147437f86fd01851cbe89585648dff014c02785408dfb01ec03f93bc80bf07b402f46d7856257dc8a0427b84f60ac2356cbff024632b2323c29d0e190d661ac80088107129425680532b5d01e60418079056907fe0ff8f8b042a3e42321c1e5044d1796af7878e83b7076c113454984ee495487b452da25647642b544259c0e5222202cac102462a5a1acc425077600221a4d1ab1d310c6e28e883283730a7c0fa8548829700d425980d4821b171c41090cd22ee31fa064c49b091e3ea200ac29d0691002608681b9002a00240a583f9019219fc2d88ea306b214b418d90fd09be147496c4359819206e4202814a83f32dd45298e64837300540a586c30372235c0ad81f90d86235c0ad82c107f2529435490850512426c38680010e2a38b41ac9030837300240dc8a4c898b0fc432341b9898a19fc0a58015001206e4296c14106cf03ec8084015802a052c46b85e50a3a1b0c36a815b0a5a1312154c67f290100560048a4d0552052c2f28009002a1eac36a83b70ff21c4c36d8642802b0aa40a5817d0b8a052c15485e5002a1c64004866503ee0d9c28b46658a0234922f2c14b055205f42f24647abde2212321cd931a791796004840b88163492262c009149a032606480090ff234bc2e388230f0a52745b642a9821a052c15484c50cfe190a262c00902960aa439d87f91a7a171c41088810e560e1e36d84ea855300243ff41f7828203ec804410d8012293207dc38717b50026004810d01f6052c36188d702b607dc0fcc67f0d5107de17d86c311ae056c0fb8fc30d5d07de83882cf08e620ec84d4009821a052c46b873b0582032407d86c302b6002433f86c1262a035c5438407254a13e42e388230f0a56344f889e913c20fac3f14009821a052c46b86c302b60fe406481f704ce0ce41cf92b9046e558c00441f781f61cec0fc814b0d86043446b82c107f207dc1db82a905121a940d591670e265294362945107d651c443e88010b8e177c52f9293089d0aa60a59481021907de0fc810d0296235c361815b058203ec064948105121a940d584c522ce07dc23284ad055219220fbc6d50a3a0fe4702954d0a8a4b6417781a11136381c0fb44c587f25294a28953883f303240a5810d11ae1b0c0ad82c101f60fe42df840d0ff6434c887828128364adc17786a50356016432384a90252295a0dcc5bf27a6265c1e892e4821b052c26283b7021a1c5437d85e4827f1b4c38b410d8192052c0dc84c5027e0edc989810d028207e40f293c6898b06e40a5867f098a190e36a8940898b190c0a580fb037219fc3bb84c48c87052c0dc945f0c860ed49a38edf21964c02321c67f076a09dc9a394c30fe60ada262d57528e221d443f90cd0fbe42dc981956c8373052c0dc817d029606e41db88b3098a052c0dc80fb0b8a145c06483b726260fe413b9347027e161c9d891cf22561c4c0a0845f006a199c6d1924f0d8a035471d89ec89870a0c8d341b9829606e427586f7098506e60dc80fb0296190c330c70d0e2a1b141c984628c871b6c3798642837306e438486fb098a052a0dcc14b037213ae1da91668373052c36180c901f654e40dc839f07f209dc9a38edf053602e40d591ce837303240dc814b01f654e41fc84eb0ad61994903807b22fe07dc1da93ee8373052c07d81b90db61bdc37984c30c872294451872a8373032407d814b03723c7438687150daa0e4c33041b98c8616fc0a581b90a3a159423284c28373190c493945f0b7e)) (q (ReplayFast.packedGroup 6 0x51c43088d0a8107037400484ff01060d6412940838a620374037800909f20b2c00a808307d6159430981b319da0134331820f197a1bec457466387d613e412046618cce1aaa309c3eb16862e346fd804d2a1e2d8433386fb0d5622bc342820f2689020e1f5857f1ae6329c6fd804d2a1e51c468a86670d8a1bec35587130d0a0e4c9a240158b7a1bcc39d87310e1a45e4327868f002a020c05f8467095e4d4436b46118d8a1bec71842cb85962ffc2bf8bf90b9a2c8c2e8c1b3178917362bf8bf907d6396444287d9178a1cac20b86db0726459a2b2c3eb1cb2258420b878f041e42da298c0dd00de002427f84f915822a5c4ec872f07d62ab41658b0b1bf6543ca3886670d8a1aac342872d268a22141c98e590e262a0408183fd0e710b2e379873b0cc101be165853101ba3274530832d1ec653443eb87dd08921b1444088011ac61cac40486db0a3a1c34a37806e8a630b2c06e8009028e11cc2248c9d15fa26546b183eb0a0620142bf8d5d0a3a51bc68583951dde118c9a28ec50fae1834344868711021d8436f872a893b20bc53642cb801213fc06e82cb06b228943978a128597002406e849d02761aec165849f8afe339a24ec4f9093a112424f8b8d07d615fc5c3851d28de2d84251c39504830904762449f88920fa472c88850fb23bbc20b8393093e1cac36d82150a621c4a24fcced057e346a24ec4f915822a0425184491cb22c2c44287d90e561cb48cd86db0d0a0e4c49386ab017e0adc76f84e504f218d40b742ff872a466a06ec00901ba049e69784fb1a4903760048aeb01ba049c0e2c57f1a6e06cc66441279a5e2f6c5b681271a7a15fc69b8e59110a1e3c39591770db633f443c8cc8824f1cec37983310c9e1c3434788471991037600487f9149a127c0048aeb0ff22934697844909f22db469e8421187a15fc69b8cc90d860fe406e84650356130c355809b0d0a198c39682f50ba2221206ec51d089216fc9de856503d607c414480eb0e71002624e854b05fe049c30880dd0b9a00242e388211046433443b91770c26445c6c98631038a24e4638950f28e219a43368780838b364c88b86310b8e20848669177104621dc2a581b3038a24fc64f950f28e2195c36486b30ece572a0e2cd93222e18c42e38821219a42dc0e29177104621dc117854b07d6543ca3886690cda1acc3748865066e1d8413187cc8c27171c41587df104243348bb882310ee32946438c7906721e84a38956d1832181636283931d0100265d885c70f42208c5ca88770012040ca87866727a62ea22e6cac9151a445caa185c7075b2084411882b219a21dc3ef90b700da206206ec0dd075a171c4108823105643343c288770fbe42dc1038b41167618143d09471073e0ce42e68b2c875b2ec458c87a10b8e2e545d4882310561f7c42840dd95922a3455f88bf14ea364c2e395431042208c41590cd0f0a1f7c85b90b92b1a466c0bb806d17c2010406e83ac8c23322c093c611093a049c2e3882110561f7c296861309a6109a309cbc510c2184c5d048618b8e20ac3ef882317422c8c428c3f9233620761c9879c824f184409382ff093a2ffc2e38821104620ac866878510ee1f7c8bb90b70a5a081c40e885119d9216615382f290a3318c309c6130011207659c8b6716b21f4ea388277076a0ce41fc949a840f0fa485c8207082d184666487d30b8e20848668611216e070c09391770ebe364c36d882319fa34bc526839f06721e849958c3d078a37dc3098b6c8fa70bfc69e4611893a2f6a02fc05f0601049e24e8aeb0a96049c54b42ff903a171c41587df104621dc1f58610824f171c41090cd216e20ac3ef882310ee550c093822f084e0fac390956d05fe1f4c35a817a908715fc5fc483b87d6208c41588770fbe543c3908eef0cce1b144a08bbc9073171c41090cd1066208c43b865122ee20de8b98c2c90672ba48bb8cfa903b2074416c73b22f1207624e85c7104243345758cfd22ee2f6a385cca523d23062328cae90f422a9a26bd5b316b5127624e84d70ca22afc2e3882b0fbe3bbc63882bf18f9194621383290b8e314c41188772a1e51c433386c51282337226bc49d09ae1c2c32887a11821194632885c7104620ac43b87df22e63d8c509474da2e6308a397c3291e851c2e24e84d700121946a2f813b0596171c41587df1dde32f226bc44909ae1944251870b16660ca4213470b9bfe318c6118d930afe1b6c2758c5c89af135c38585c7104621dca8794710cce1b144a08b528e1715fc2e383e9104620ac43b87df2a1e105c7778667072656ac6738d8d19791a661fc879c89af135c3338dc88ca330442108b428c0b3bbc59e452d8652324226bca810b8e208c3c2958d01ae4f4c56744a3950237fc556449d893a34bc3d08c3d0012127e09d8cc8893b2bac645897516da112469e91171b26171c2bf86870d12208c43b92971b9618343598788860f144c35842cb959e04ee2df8651059603f407886350276095a165c5bf0ca206bc31c813b0c6a0d42147c0eb05e906be1fd81af048501be1ac806f0a59094e129849e80df01bc14787f909fe0d64629832f19221f643c2944d17021f7440087d711023fac0a0873b105e1cac36d874d10110a3e1ac828f0292322a147c3590e760b2c213425389ae29320fbc9cb1dde282a0a4cd2f284630f2037c14900de) (q (ReplayFast.packedGroup 6 0xa941ac83ad103e07ca0fbd5d1075907ce1d682a5038a00241ac81f30b8e208c41588770fbe45cc0fb41f387d607cc5368d930b8e1b6c41587df082e0e4ca1e43ad854a07141d686131eaa0ffc27f842113dd0ffe27f8850875b0a940e283ad0f420d647aa8c3c87ef09f415b43ad854a0d6430287a100120a949e183590b8e208c3c28a09293a2cba152c1c50b7e10d400441c5854a071454b42a580121fac1524317865e0f9c6f142a5838a0a9418b8359075a2bcc4ef91e915690eb61ac854b10d2171c88b9543075a194218bc2a5038a2c2c0e28317155a45cc1f7887515d60ffc9498adc862f00240e283f709f20b04200810309021744333831710ea543c5754317a19a2204a738e7d062e1336153816e880310041de8a8088030b04866888129ce39f485b872b062e070c36d81730ad602fc90843ff80124e041c98aeb2a6e2ab21fbc54b2a86171c41090cd216e01b441587df104621dc88b881915d50a960e28009054a4f0c1ac8aa310d21e8218fc4ff0f410a960e28b0b001210043a39129054a1d9c2008a7307e20ef48d783ff15490a96152936f150107e634a923a838b07143f58008838b071418f81f90c5e171a0fcc31f03f207141ac8009104621dc1fb8e1322e613fc5cd85650df61d321fbc82310ee55f218fc1f9038a0d6418f85c709fe284c1fb861322e619c443a85cd1d890fde27f800908021d1c1fb93a722e621d486695ad22e621d41f791af14850c7e0fc81c506b2002417d854b1042208c41590cd110221dc3ef91771c261b2427f878110720c7c39584cd222d1e0637d883a8d9343348bb87f92b520fac20b8393270245cc505462f89fe280226bc407236d0c7e3d08c3883f307141ac81f9063e171c27f89e1084227ca18fc1f9038a0d6408b800910461b243c2889d2ace1d1c3c041f9838a0d640fc85c709fe081e31789ee83f300240e28359063e208441587df104621dc3c282070ff207e48f495a6840f43348bb888106b21cac85b86db09ae0fac103841708320e4c9c0882f065e2cc226bd0b7038645dc1ac84d702c6332218fd3c30e8e220c18f45fd8d2a1aba2b2c82b0fbe15922e8c2c10bf9159677787a1173107160e285650afe17445fc474d85962e5a0cfc1b1033e198e097813300690e461c88d8a8a230ea4149841d817e0ad20e2c565083a00240e285110afe198c44f8d148cc706cc1f5804d197914463f586fb10c615fc2e385111ae61fac0d98cec8a231d34288866310ea45cc62e4663a7020e4c3314511880e0ff4160851127be17f40978037814200da3a6c1b300be53bc43a874c90c72084866883ba16e070c79a4511880e08c41fe82c10206120438d95030a21017e20385b3219a2204a738e7d07920b1c14f80ed00be092a2b2c41d0aca20ec43146c98fd6208441188810f0a21dc364872b0db621b48b98b1690db52b4734886d09d62e8a44ecb9b08422c7a41dc57f0c0a17bc45786fb170e21e45a94605987a10845b645ef87d222844b084170f0617361078dbc8acb002420e87eb0aca18142f78bdb16461fac2e645ef904620ec2f74605801210743f585650c0a2f6c59185cd8b8e17345ff46058fd6208c2f78605241a2c6a302c7852b1a035c1e5826717923964ae845ef963e48045df45658bde18142e3889d0aca22be5b0889f87d6013244ecb6d077a43348bb8cfc8c0b0b044108823105643343c288770fbe45dc44f90b7040e2d3444e83cf07d61c84302956c913f0b046818b5b29ce21ae1e28e388bdf0b0420386fb0bde171c44f856510d6228e1f587d7115e083c20b48a1a1720fa44b08215082d227e69e8b6d11f60ef22f7c4071042208c41590cd11f61e143ef889f216e070c10385ef16b1227e5ba8e3907f23342431cb2308422e8220ec0091c26218a152c401083a44a41fb8481054a1a7c7fa48839046554c441486d9cd22e5a1dec3f10779218e004886d29ca2c8c18fc31f171a10044318b3316c245cc1f79364913b4334a73917716cd21b618f842110da2e84210874727860c7c44185c71cb21e3c8bb88631861220e41090cd22ee30ac1ff8c1a90db1d1c1fa87111c7222143c7886d0b062ffc5f393f91fcd21b69b791771a3521ae59194e7171921a627f89d890cb0d6462948638df60e92430c7472021197e32f8afc874b0e947f0485186b2284a3c0c7811fb520be505842113d11fe68b98a188f030394ab2476788422a02272c4e50d551ce65468583175d0ffe1ff83a5274e0f1c16646e9953e160c5f64009a75e00221a0c67d23490a3e1c5838d07ae0cfc1a0829b053206ac14746d790d62bec2be8b0e8d932e9c7348b2a8d77038c0728b328cdb2d0c7348c108c9f160c53246138ff22932308c6ad14d9130e4368a5e8297117c0a5435b8cfa130a1a5c35b06950c0e1d983028bb31d1c22045318e7616721aac35900710b9639d864e85ab0b046c542cb880e0b52129c40706a903761f88dc081070fa4743406f87e257c200ac3ed05c9002600480151a96160c57e400981ba002427d8015192a2bd442a8a570e5e31240378be70106355c6fd950f28e215fc2b286670d8a35445bc851d020616cc9cc82f2810706fc2bf8d5080df13ec3978c490afe354428e953128de2de46838e590bb10056041806f01ba002427c8c9d15fa2fbc4bd83eb14c200546b18dfb009a) (ReplayFast.packedGroup 6 0x1c8433386c5128222e23e9cb090fa618fa3f9cf132a1d1f4e28a871f0cee19f462887450fa62b3c1da934721963b7a3e9c3a902a21c5237ad3d30a92199c1c98c848a9309dc87b85491ca223f2269c7830f0a134c47c463f96121bd457e8aeb155a18fc7a1832f13b104f609e95e88c7f1f4c57e44698c7e11a23e9c7d3155910c67348783086238223e9c5150f4a45cc43a88810e5a1a1462847a580622c2a3c0c3fb1dce06743a6c30104911bd657e86f5158117de3a086930bed1bd6556872f15d51b7e1f395b8880304ec20042e385c61caa35bc0e51fb5194685784911f6118fe66c863b8c7e484419043d9956a108454440e587b203940718a7287b3271c07489ca82ef05dc3b643158de60f6208dc3b504fe4ba204ec3fb0e3210442e0809d244e524c95d914d186e1af449282a3062a046c44690128c57133c78c841e835f489c31492bb03d20c040d786348ba3002414385791abd139e43b84e6883f107c1438009099e15e4796857f1ac9107e20f8287001217442bc8b828ba30fac2bc89a11ad615fc2e88d0f072a3bbc2319345190a178e3eb860d0cae220439586df0dc61e222e8cce10afe359436a85ef17e6172462b801f11021cac36d8878883f15e420f8287001234cc00482870be6338220fc57900120a1c5c18d3300120a1c5f9874719c2107c1f983b11cc2343c1e792e322ed0d461fd8b15124226141808635049216341a8421b8c5218ac096821b0c4a03b41e380fd06020a449e6440187fa040c32884008b930fe41198409073e0ce49f48b1506c24d74998834b02a218ea21cc6672a1d0a1e3a68287001210e439d85c90fb221dc2bc950f0b06199c1838d528b9315e41f584170726174439d86f522da1a3c34985c90d6d02761fe810301390a0e349809a804309a4369867d2b3e3c04141873b0bc600849d04767870a1e923a8c73b1b5a49823a6c579001234e4143873f8e7e175204ed227257630dc04e8242870b1c6420790eb05820fe478693cf025e0e140758e0d12511b2608e82d48cbf0b1c26b4401a91e38bc121858d033a18d4200465182060ff4a4783dd048618a42c9819d08be3cfa143c009050e15e46bb45cd8d8a1fca143c579050d16b61eb83c906c50ffe3d78750850f173414380090ca20ffc32f83e70b5a105a32fceef18690ffe1ff87d88ca3133c14380090cbe19443ec88770afe45cc36446518cbe19442bf874d1b0e32ba364cd8718c9197e32f86c90e9b0b2c36d872b110a0ffe43b83fe8d9330542108b468cbf19443ec87dd1002171c72c872f166d19462968c5e8c7718ec77545cd899e0a1c00485790b9a17443eb87d90fba220443b88010e5a171c342864f89f218be1f586610e4517462d6956c8b9b17342bf88850e561b6c2758d6e8b9b21dc3e944cf801215e4674403d87520a4c01d803d1b16133ca274565907a00f416a41bda3c252f40de44cb8e8e3f6a251c57906a910e62bc80388803095c383816c85af102486982550b1a0b5a1ffd17318bd0eb69c98b6085af18a431581e9060221c40b6804f04890a96053816e850f00249d782858af234e20fbd14902b507b60c386c5073e10e20dcc6dd02c71b843c44099996e1c52038c39f0d31017e00f83eb25260dec16b8dca803f1f5c2658c90801301c457e80090fd601c402f81f707d606e400f81ed072a342a00fc16300e206e46b181f700e202640d982a507d6105c3ec88770fae2204004872b0e5a1b6c342801f04831b14a38416380e207dc1f581b902c507b620b87dd0afe20044048a62837301c4004809902ae337202fc0090fd6017c004807103ee3fe41f5816382c62fdc0268d1282c701c40fb809902c606cc32f416387d60a941d6841680bf002404c805f02af1bec203823107f60e7c12983390d86058c0dc91f9013607b413a94d3050a00d41b082c70695017e03881f70012026467286fb1ff22f0c2bf8cdf00be228a00fc5bf081a16cc8688927050e06c400f826b28c502660388b810132002403881f70bde2fbc3fd857f0b06352c4328915146a055c53341f7a75e01c4697409980121fac03893af0132358c09a94af03ee0fac1208b5f1dde0e541d6c7dd268a3b1440086850cce171c27c86aa8483103409a94af07fe171c2bf858309f20eb41208395268a56c434280d728c605bc1c7805301664c1c3274241881a04d4a6294af1a1a090468243ad894632ea152c395197507de2068135298a15fc69881f70b8e13e40938cc7048313ac2b180bf095907de41088810e561b6c2758cc6813300243f58071275e0eb4152807101320fac2b285830bde2f3c5f283950a26090204cc2a503ee01c49d78b6b17b220cc67d88390f1e071c27c887726fa02646e542a5a75e00240388d2f054a160c2888b76854b1bec15243ff904620ac3c287df217208548cd41f7801201c49d781f7275e01c400483ff07d610042b2cb21009a2d7a200c5ef17862f3c1fc94f31ddd0ffe5b58bd910661e3c71c83f9198d07de3f586fb03ee0eb65fb8d350bde2e120fbc1f729de2c820fbc1f7054b15fc2f78bf110f22f0a0fbc40717b24f7c14f838504ce331a0f9caab13ae515453f41c58ac61c32038c071054a21a43d082a506b22ab4038c07108920712038c3ad038a0a940f983ff03ee0f9c27f8a43072a01c420b41f789fe0afc51b41f383ee)))) (q (q (ReplayFast.packedGroup 6 0x534427c850109fe1b142b88cd519ba3c8467342bd865a0b3c21394d11b9a13e428084ff0d8a199c2b8819519e233947908cda81bf037c15e801085ef15c453742bd86aa15c412f83550c4605f42bb8a5884af4e4c44083bc844353442b0942a832b0fac20c94d11b9a06543eb40df84be00441db810906aa037c10ec5c1076e09a436990a905ed0656440821c82130694a0c8ee7021203dc2c6828d04ae377c11040df865a0fe41db82cf04063d8c21394d11b9a1f5c27f85711102087406f874f1709037e7b187d90f0a0cb41f5857129a23734306842709fe1f743eb822d05ba37dcac6833501be03643e682bd0ce6211442584b50ef21f1428d8194843b1834a15872d0dba0872008c311146e0c4412f8011034a506432983fb1dce00e4123858d21b642a41f58449065215c450a444988321f5c2b8888114de4e4c522401184be0edc36584bb07d610643eb87d911021e1443b84491126278c50c94d11b9a0b74ac6872d0e56109c30680410a5e1a2434386b316ca0042224cdcd0cd6534430683eb083229b43ec87850fae2204396872b115a27bc34486b303821e22188c65508263074196825f06fa1f5c3db87b309c210442e08dab08924aec972868500720474a20857106223092270c413183a0df43eb8881065a097ca6886c509c11ece2098c1d06fa1f643c28b53289a308a32ac25f0caa1b9e1db86cb84d21cec09f465584be19541f5832d0d961b9c32983fb0072091c12d84ff0f3715c46b346e7865a0fac1be87d90f0a1ecc3738b392366316a373d44d0dce2e12365c65525ea1b2a3a7cb91084e06b436a8f070a022dfa365cb8d217a318a304c6e528550f3619683eb0c120df2170c57f194d0afe36a915c84bf097c1e685c505c22adc4e682bf008e1b2c411882b10ee1f7ca3891630d8a1724a9a46cb9d96171c2b88abf0aee13e45618abd1e5a126453a42e185c2273c2e282bf008e0e7c4b789df0ae2276c36a87130b921b6c3fc942a85c30cb47b187d70fb2220443b8acf29a21b144b783eb0b8a0afc0238571084e13e428084ff05c22c3c57d859516050f3612f85c50af2517c023425f8ea2097c56e825f11ca0f342bc8a1d0b8a011c1aa8c0b122a2cf42bf81b319010f362bc85d1097e0d541e68a471416053629683290fae1f643ee94d11b9a22043d9880102990f3625f832d1ec653446e687d70fb21f7444087b31002053468d425f8ea2239412f83cd158117fe1f58ec5082e118c9a2860d0fae195c440872b0d661b8c3cd43cd872a3bbc23187d70d8a22041708cac84bf239412f83cd07262c2c3a787f929a21b1436585fe8ff30cb497e474f86aa4e4c3728885111250ac43b87df065a1fe22ffc9cb0bfe3d8a365c3930a5a17fe2ff87d6879b0fac20b84630fae1b144408b0b05c31cac36d83cc84bf17441ca8eef097e3b1423187d70fb21f7444087b3100215e41aa814d18c617147778579008e1f643c283950ba2097c17089f11d0629bc2d880dc85c351345c6425f8b8a15e402381b31029053630683eb0e5a1cac2e3857f0d121a1c35985830d96217442f874f1092201c131826104be492c28192bd0652053417048e5997a1d444728395159d23961f58ec5082e118c3eb888111ce0d544728c7291cf4e4c2bc8ad491cb2b3c611860d0cd633b4396872b0afe1a2435986cb10ba25643a744038a1a100a46fc17302da143408c48db8a1a04140b848d58e761a5c35748d38a1a0414a2248cf8a2612ba466c5130959183e2d8860e91970eac1134651880e0b32244c667266510fe204843e8193122406486508913122424a84971f55231e80f820d1f1523167d884831f5902ce02e8458814f02cc05380349183029c0a2477782ea05c40528144850303fc86b41b7803206da098c2f305ea0a041e882c3051a096412a8597026221443bb42b3a8b64c4c31a4185851a163c2c6825904ae0f3c09886350566061245fc3ed057614b43eb837b01cf0fb43eb87d9219a1e1412890b72b1a43a403680e701b60752441d45d03be18a41ce88828bf322143c785f889a356d426848bd8c764542268c1190256134245dc12f28c522e619f819b279922de2578e21056d216e14981350c5237846c581e9058e00d4058885b02d9227e080889e91631424aaa48af8176437a451c7a50135228616887cc90c707740eb810110c5227e27884f308a612e401a41d58316075244ecf6b047d223605d9478910704b405d863990a208820a5c1030c6a18e40ee814a90e3068c122486d83c208a2434d441034e1902310cde1026a075c0ee80eb10c50e9e1498f7b05aa0e9c099812f0c4200d2432c033076e02f486e4863817605b2428c199035200d241ec1c329091e363c68f249077098c13287cc907329c40e98a789067074c56e482f87e20fbc539481f87e229da40cc5af007d1fce14080348f9319c43e491728fa73ed48b947c99e7621ea1cbc7c9072d18fe56e86e5160d0d5e1ab938b16110d5e584863f0fa60d5c57547a5880e0a4c1d4815129e10d5e57e87f30f4a0b044ec8a9706ae2a040718e410cce265c56747a58f4a20641f58add252651c4a8786c50cce25045674819a9de1e923f9c7a50a2a1fca37ac6f51c96265a3e9c7d315d520261f88da88fa72c243e98ac10e8a53f44ec47f38e8a1ac462886670d0a1fca3fcc3eb0e46) (q (ReplayFast.packedGroup 6 0x2d1c2c1857f0c7d17ce2e8857f0af2160c2f946999e5a0b8231fcb3f0c362d122f9cc8f1912186c64643bb83a61a6a00ac0fb143d004600885f3002a31ca008c0150022322a142cfeb2bd10056008801519920eec00a80112212332211ac235146d005600a86e7002a00441428f1915d618fc2e8465384fe557a159ce651b96035c3d442858ea200560088285002a17cc15943d3a5d61aaa159c2b307a610de2b88d3685670acc69c40158be6005204bc57114cd00560088d3d050a004432986990072005421b8a4d19fa1b949c983f10f82364c44284c51a5e15dc27c88771a6e16546924015949a30f415d9455065600542b885770c26199c69b80971a491a665268359076e052461e87ab22aa34dc36284c50941194e2f98b6d034a0fec1238653007215c42bb860b1a4d19b64108823110221dc9c9883719f505260a48a4c8c2b186c5b445c98c362de211dc5b112a2111c11d91ec899f16c424c80dd1a510a160088285083e133a2c8d39315ad0a160088285099f17cc5754285802217cc3fe85f3050a0ffe30d85831a490de643b859484bf2ab42bf858318ba14ac62441978daa17220cac5790ae22c3a08dc5790aee126457d40218a025152008c02118e6004408d819525ba20d47ee414b8d9a38bc3d381970b22052a0cac0110042046c0ca80bb077e4ffc7ee886d225a233466a87e902510656008811b0c2a00845a980210022046c0d7819507d208b44ac8ced19d2308c19482bb003e50ac16e8dcd0f9a1b9436e86e10cde19ac0bcc17907fd06be286810728890656008802128b2517ca2d83c507a204749d683e9045a33b465e8c230576007c95e88810f9a0de4395411b8042046c0c2c4cf159d046e08d863f0021046e0108185023600846768acf16a643040a68c228237008408d8185883e2b3a08dc02100220fa45678ced057a0534342850d254a308a057c1070cfe5624136409d8f0a21dc12f4021823600440d7869d004206140578b4310ca02740ca85711965065643283b711061e2434c888310ca1e243c281850cda31f40ca8c9e8f1322149c9857119010276650842108563052010c69d00421e2404e85d114e91e2620f8ac080431a742e88abf0f122b24210802115411e2656285c10daa10841de8aa1110217249c98ab88d3b0acc00441af8236004403a81af168602bc15988830d3a0f4c65485711966304c64093930ef3220400f41af8022046c0d78075168506be08d8011035e1e22102c2050a121e743bc8ac48f3b15e42c18c968f13143410285c18b8215e42bf8cae840b081456284990ef315dc55e42058af2160c24c8c9682a3081497c81508b832b0c2b88ac4835f046ca2f81af2172061c56082bf05c106be3c287d915820bfc63f413198be1cbc6af411b823604c2057d227257604b414680af08221704a49885127f502760d7809c8803142424c40218802008208dc96f04d21cec08d8d828e9f07a419d463f8a1a09a439d867b0d610eb65c48571170d063e1f38329299504c60c780110c7e06140988b8d076e1d3c2a44131830a0fe41db82b3086e1de43a781310cce543c43a8881075a2e223bcc3b707f21e7441185c709f251143a7c0f301fe0a3411282290146214234ec10707f219fc098463f831e004431f869d0e9e17442008a888e9f43045c6469d831e004411c83b504ee1bd42a48edf07a2495447e80ff02ca095436a917e887b0fa421e8dcd098e096a344c5210342499231fc18f002218fc200863d0ba22a0231ec3eb07f24eb416286890d0a1a7439693450c7a22ac44246898a1a4a9231fc18f0d121744365800915fa0ef4440872b0c7e172436a870b8ae22c12365c009160d1a26008818f020e19fc9e946558ae215dc541859514f90f4e1db80bb21b9063e008818f07a60616872941901fa03c40c243d38022063c344865507a62e346ff8d628d1300440c786890cab0acc62f83b70ae202ec86e8c5c85670acc0d486548d1300440c7852d0fb21e141e98b8d2b1a035c286944487a714b43eb888106521cac36d83b707a5195615981e1015e088a0c7c011031e04ec1fd8f2d11d617445828571160d063e008818f0ac32ccc297cb8d029a2a0228dc3b504fe1f520c7c18f0ba22ab46ff8afc831f14340c78aad0a1a063c2bf8c5d0b06138624c8c48831f0ca4296818f08931f643c2958d01ae0b740c394d11b9a01bc362866727b62c120c7c14d0af20ca416e818f030e35dc15f8d72857b4d1439682152b79097e79c950e829b1cbc0a6421d8dca364a0cac4c5272505669c986e5110a364c3c281592b190426213857109fe0652008c01104be31cc15e8437076e04241fc835509c2279450e821d145a11249c944e1857a10dc1db810906aa087425dc4bb02fa15dc64d44bb876e12ea21bc3f9076e08cc2048339086e4cc49ae8150897705f425d8b3d167e1b942808d9289770fe43ce8885272615dc63d44498f3a221215eca25076e1b2c15e803908921c2c60c92f5169648a42bb85710cce326c04b8cb288930fac1db8221065e112460584370db61cac6c9888509f2140427f857110ee30346078595182511269c986e5110a364c43b850109fe15c4a388c0d181e4c2c60942bd876e194c06f8c19122a2d2a06fc221065e3042008c01106aa037c15e8a3686231bbc9cd42bd857a09a433e832d084e) (ReplayFast.packedGroup 6 0x32e299800905ca1d640658a132b8a29b20e0c00903820afe21583588383002415f81c105860cc439c42bf8eb20d640e0d54922c61f643ee887710023b2cabe414980120a045ed8533029207042158604829300243ac835902910a066978bef00120a0416182bf0856039a161c3b70daa00cc0d680bd0a2614d4389856309590afe004875905030fac6fa8a6084bf14cc4f7820f9bfe284a0e0c35913d6108450640cb9b860d52055c0df0156032c01c8d3903823c542e0863e83830704107873b135618fc1d68d6f1aee080c31e88bf18bd083e1d68d6f00de15f42968d530882317a0e0d2f50c4506ce05e84ad0e2a050c113415387e21792065c1b305021b0c05580df01964c4c3d5815301cf080c17283eb057e083c12f8dfb09a61c840738c5d03822cca073c22f057614b43eb87d906f600bc68a80e716c1097e6b98b8d04be318a15fc3eb1bea299c4f78a1304bf01bc29640cb85ca06cc14080df015612fc008869d01960afc0c3856105ba0ca412f41b3858639cc2da81b307f60a0405584bf01be0b940659313076e06940a6c24b01f2042c3f3879e8197032c62e8d73029a2c12065c341028e08bc2bf857d07d62ab4296832904b653443eb87dd1b9a140c29490cd0f8a19ac4018251019612d21a0c2c50afe25ec53342c592f62762161c35d06a90a06055834d0d860f3498983b70f560b9469b857d07fe054e1fc83550cfe4eb408382810682117c28682c503ca0b0c26c815287ff34f45b68d25187a131439586db0e261b14ae09155097602f452643cd95d60ffc3fe434d836639cc2da83fb1a6e0d3498983b7034a092c2be80f90fce089c1b98d24869b06cc3ff40ab802202ac5fd4081820e020405740ab8022037c05586d510361a241e682bf030e06cc5ed834d0e710f361fc83550cfe4eb4083845f0a1a2e4c37e8174869b1f643c290b916450b0e05783548157004406f8bdb01560f3428682e505864c4c1db834d06632fe40378b228587143400882c301be0044198852d065214bc4218448869b1ce41fc867f275a041c1a080af069a117c16284d927750b0e1fc93ad020e02bc1618175118205c21e6c35905ca17cc37383b7079a2802198ca8b0afe2e8a172c73b0de60b94198868f108e1c32055c07501550d7608283fb1e1219fc9d6834105e60b147b3835d09b21c4a39cc52d174102ae73985b507f62f6c1ac89f522c61f5c44086e726260edc0d2824b01f2042c3f3822700fe02ac2b586db0de61cac601857d17d91b9e5fc857f152d13c6ac084f08d3b0fe41aa93ad020e143416187768d33174454d46419e6242da31fcb890bde2c1a311cd6f0afe2c1a0bdc17b0f9917ce5028b2b217a2e9a25dc87510fa43343ae90b7107a37aa147c1070a1a0efc05d8fdd12624a940b792eb0df6079c44c83c7051d119603681d481bf011c6394081817a0202023c0470772037a20ac3390edd0b4635f825081bf011c06f82d11916119421585f307f2105431184bb06721dbc5a2846f144d12ee1aa84bb1439188e1aa836b290e12ec516441587f2069420a8d871c02289c362848d812251c220ac355034a105463f948703a628b42468ca48be710ac10a446585a2004402380df177611943118bb488cb0edc10a8dc3163213142b8857d0e562edc5d786db26261192168c04701be10ac1684465a77603ac2a442d18a62329c10ac57106a9054e174889b0ad613cc232867881bf011c00882d101be13ac1d88215191613ac36d82e1007232b4ae8824f274a50ac0e1857728ee03040a98a2085c306b41db87ab216a00ca06fc2d1008e004410a8c8b076e037c17085f3182632cc6579487190218ac5a29361003d18ae0d28641283117ce2f98571182917ce02383b70ae232d42be8c97017a2334aca8b47003e017c641912d00950b863ac820f05c2304c6598b4500be3202170c3eb05c230646058b2d252601bc8cd94711bb61e0c0e042e185c215f4315801f0be639da315cb3f017a23342f9d12b1fb90b861f5822f1696321c037919b0842007c20c8ca5219a143485b825101760dbc08e816f0f9a035c1698e4081bf011c008821519160edc65682e101be281a170c3b7144a0cbc11042d18022011c10a83b7175a2e545dd82d105c22ed42e0c4eb07633f7405d91d728ed0b86008804705c215c45db43978ec20e5a170c3eb0eb2083c58c8bab045a1314037801f0e56466c648837107610b465d69549044108562988bb319160edc170873b042a4a541688caf19023c940e9878f0d3621dc27c950f0cce1ac2168c57107d608bc60a8c830b822d1c03784212336007c6488ca1219a143485b86b106de199c16887cc8b83069497a8ca10f4213ec3058c9687631f3416982d185a23902170cbb319160edc39d8215007215c4513809104821c5a10ac3b705ca24ac198868f108d083e1db86fb03ce02eca4c93fe840b09440bbc06d02ee43a2005d0cd1bb642dc12895b11b8a073400541d587da56fc06d90e900820752023cc73158200442f985c50c56083c10a85790b822d1c1028046842b083c3158413281615e4068420f8d3218ac3a383b105c2160c2bf863f20ee085410795d285c306cc17046998c561a6458c857f176a15e45db852b0e711a6634c8579176d1a660d9857f1769002e020800a8be72b0400885d10d322ecc2f985ef0af2))) (q (ReplayFast.packedGroup 6 0x1e3c27c868510ee0a94267861516e10a965b786611b950a5e5ee8bd70c362f7a14ac6970e761aa213ac40f0d2e1cec41491350de204543544271a786081212fc6fb0595039e2e8800904be039a12ec001152d07f61738aee83e715e468041b59722521c5b141a1952a45cc54540f58a120a9206ac2c7025e12e407a80d482731424053817302ea04cc08041198a1245ea072c5b51d5a0be2043c2530da61b3c13a85f1022a056c9964001840a0004043829700520024119826707f20b0436a840d01ca04dc09c8119068e0bbc0d08dfd05b506868e481b5186e016412c85970a8d046609c8137023237f44c2411987f20b0488c8e0d023103961da80090466099c36a80e482330fe4160840d0466039409b813904d624a419d80a128fd0396206825503063a02043c3b500020a5c2e88009040a36b436a85c5010e04d4ac2803909b2344413885c703e60a540f5882101ca145c35286a311023f547e98fcb08e63f5c9c984611d55021e043803d0409021e14b800106c600241028dad0daa10341b4808704ba165c2c684eb0a7e0d6c22c8513017e0ad489684ac810f08140fc80010daa0da414b83631e5a00246d6840d229a060c1ae8119063a0c8c04386850d2207f40d0836527820a9c04d816f238a13e436d840486c7081401e8205081a09541028001052e07e400485d10daa10340c1835d23be0c8c38b84d90d460a5214bc3b5052d0d462d895db2bbe0d44276435d8daa0f242638363238a1c1c1ae4297840a000436a8369052e1a241354297840a103412a820500021b541b48297007a1034869859709d61a24932942506bb1fb415a43518a3e045214bc6d5081a08cc2df861b0d12001c1358379218509c62e88270852b174427b4001840a0a5c0148dad026a0004004840d071e3fec18e869506ba0ed420082950e264f9c19e8351026217442b88aff1506108455744058ba2171c41088810e5209c61388ab4871f081414b81350002002420683d707920ed420081f906ba0d8c1c7825506a21c1c14a82b4871f081414b83b5026a07e41ae83d707920d8c1fb840482631744004813115090a5e102840d0466197414b42118cee084214bc001001208149e18039007a36b42e884d90b8e208444085370ab209c49c9862713a109c62e887a1160507de14b82b483d717440fb4001840a10346d68001026a143401e83b503f20fdc0f5827106ba1c5c389835b0e06116c19e84491ff61a7c1c7444987ee01d41e48363080b45fc6f0435d8da61b3c2f8815b1ff509c61da850d017e179205cc6ab2afe12b2000c001040a0ed405c8271007211a41ae84050186009403d862c86bb0ed401e8dad0da61b3c0ad91fb0fea030c14b8c370e0637e2138c3b5081a16fc36187fb21a600ec202831906260a5c4238115265902e61028001076a0adc15a827d267a48443fd8129089200e2000c2050b2202b41388205076a00048d5852880031714102859101724f0c36087fb00720ed401e8dad00021c4c36d88d1032a15c42bc872b155e1de45414001840a36b4382835d000116462838591076a179615a947d0959164622587fa871f1f84869435d832a15c42bc86e515bd07c68fc827483d704d420694c503e207ac1c7810106b90fde05883f68ac3186438a4559954a4e4c55a45378b222bca297c5710aee2bda202c27d1de907de26c81170d6e07ca014c40d04660b0446b83f903ee00a2200c401080914a628385fd022a45d227bc11703e603947e844d98fee2762263c3d70ca617c2224c57915e911063328a48880b0e6ca2744018526362c0f7839b03d20b1c01a827d156623f20c1c3d703050de625c838e86bb0b1c9434205a75e08121adc5ed0bd21c0a08dcb0302362a221a6c57115fd0d064108823219a0b343c290b704a2236454481d1039e1db215fc40513b105260a48a98840b0d0415f80ab01be0d3438586d506b60de419c839f1b0e3a042bb83eb06ba37ec269820507fe2aa453984012b1a57445b28aaa87ff0ca42968553269508164bd89c71396222c10243798156037c15f8341069a0d6c385857712f60fac1bc8f2d079a2b944e88ad914f237ec26984012a1e5634ae884c704bd0f361fc83eb290e3c940e98a890f1e20746d3437981be02ac15f8341069a1c2c1ad8f2d06ba521c4618aa5040a29e21aec8d9156a0814544435b8022037c05582bf06820d34385854b2b8e1cec0fd897b0aee0d7482181d30aaa277456c80010a260d6c021820a86bb02ac00880df057e0d041a695c70e161cec2a581fb1e5a410c0e9883911860814552434d81be0d0415f80ab00220d3454f8571153215dc54995d109f20d745458f2d14e2126454a855913920ed427b435d87d614b439787d906f22a521a6c2bf002202ac39d857115320ed429b4341857e2baa198d4bf02ed0b9e56b948715e50afe2bc80aa850f195453f428195223c9456b425f95b6521c581414995be521c587413181ce17442108ab0819745cc1f7867104bd02ae9d780df0156032c01c8d3905020a1c098842b029104c61438dc302610a1e1438b06850302ac0658d5e840b0fa4296801f0fb201bc8668785040a42da12fc87510f61f343da833526360b9a0e0c3b7007215f47668d2882932e246ff8c5e81cf174458040cb8156037c0088149050200240e082bf0196002412f82c301cd) (q (ReplayFast.packedGroup 6 0x3540e1808b0c7108de05e88cd119e0edc989846724f20354225803482f701bc0a993c300020edc1f6822f0406293400f90b71922105c12881c300da05ec4db822483d7144c0d94151800205442078421046e0edc39d87eb280244d4414813f0de2082c2f8867503d635946868f1b003d08de210800102a2103c10185710afa075439d87eb226a34cc2948d2883ab01bc0a983ed045e007c85b8c91082e0944036817b023a21f4786875d05721f34132836f03a905461f983af02a107f600f90b71922105c128806d02f602ec25d417b87da4a5c6e586c705a605ea0f5cd330ae234c20e3c7cf0cb219cc25a8844835306a40e381eb166507ce2b88c5c83d711bc9e18c3c838f071c0f587eb075907ae0d481c7278600041db814705f607ac01c857111e62e445b780e503262d8c0e887d683d70bec00081a116da2d8447680e51719071e0d493c3289a1e2c43f8783219a11bc0e387eb280233f47928d38838f22042378001076e4fcc0e341d1867219420e3c4a11a7906a60338ba12786019c591944d0f0a1f640c98bda83431bec413417f8fd600e42b88bf881271b0c379817f012506563f5803882ff4c9413941598672529c09c885082a31d0c9654139846e197a033c40d00020edc0338139044a075c05a828d04d60b1c9e0831d0b160a9c3678364827306640d482190c59019e000840d076e08cc115822903520a34163834b056d00060338205241a04c4056806707f20814160800104e24eb41c2800902a23cb42408667027207f476283eb0e4621d48668881216e4b1c39581948273002409c41518262019c102838500020b041fc93ad001209c4056815103fa05641e686f515090566056813100ce08141c282c107f24eb4004800102a2039c5708a7915ca055e9b083bc82a3002454a8699153e2a3c12b8a708263019c102920d000208140338355015a05540988f2d02ad0526a878667132d04c6033820502aa4f0c1ac8355015a0fe41678001029205440ac8a79026227420acc0ad00ce08140aa8001059e0d541fc93c302920f340a8ca9f13922a3c5388159021105261408a7b1c721e3a098c46f03f902b62e8806705520812043c67f132d019e03385d10012000410280ad010e1a5c36585772b8e1cec0fd94390b2e373c0a481eb2086074c7f38ad8810f02b403385d1010e361c09883d9160504c603380ad010e361c09880010ba20524117839f067208142038527059a0d043c188750b8e20bc39188790db6093c39593a503a2153c0e78885110e1f1401784c10eda29fa0a4ca95151610845384087840a4f0c03385d10002021c0a480e702a22ad4572878d22e5054603385d1290e2b720a4c1a1153e3ed4547408780121a645808b13010e2bba056c0670ba21c2c365408795621b7c5704067840a09d404384bf00ce3cb405681491626046c2bb850715f5052604380670daa000410293c31e5a02b40a4817f02a2101c19c839f04a60b3441085c709f20d4422880f50dde47120a8c1fd03e615dc0a8417f953615dc54941498daa141c223849906a22a145388253290e29e2056c087000208149e180671e5a1b0c28e838101ea2c2c54b80ad15d503d60ad8339073e094c0bf81150be24cb2056ca8115ba017c5564067840a021c0568195038e052407a852f00cd052605681950002021c09c82052786171446880390ae22abc0a489db080e0ce41cf8a9d032506560ca8682838f08149e185c5015a234400080870272136c09c815102af15c40a44151950a2ac402f8ae082732a642b88a9a815b054405686d7040a4f0c0a880ad15da4bcc0ce81571ce604e4043870107d60bec55488c915b24a4c3f187230b8e199c27c80e513aa0354082803502661ac435580a5116903960c98d490bfd02b628380e508ce02b42564151827208149e1808702a22c3c36b957b15e611bc0a988a504a204744584151840a0b6c04393c315d605440f9857d038e2aba0f9caa915b2017c53e41c79506017c56f41518a0e1b0c102852902a21aaca36811482a31b0c10286950d221a7c0ad88471e1504e6043825c81eb03549798105054604cc07a4087840a15e42bf8583038e04e479681f307d6013411d83fb0462347401c8d59080e0ce41cf8087020a14348fc81510e2508ee0ab8d1483e715fc2bc8001040a2434152825f07d60a5a09cc1c70b0615fc2bc820507d607cc2f7804d04761b5434485c9007204e45be423b96c60b6c5c741f38b0615fc2bc8001040a07cc12f82cb180e2c9c5f5823b2b8e2f4a11dc3951dde118c76287d90d8a199c3c2823a85970b9430d86e884bf300c3f58c0083e700042bc857f0b0607cc1028297054a1b54344825f00722fac09cc0d50271097e30d825f17990a965e882db18010a5e1ca8eef08c63b142f1934483e7244448688dd0a5624120e3c57f04e2071c7968d36838f000413885790afe160c14b820503e60b2c0e382e7054a50046a3852b1a590a9668187eb1a01071e2c1857f0af2071c8bb869b0f1e13e443b84cf05490b2e5b882e516e90a966a18697054907ce13885790afe160c0008297040a0b2c17385b10daa07cc2038339073e094c1668783104221d42e384f906a2111c5b4880f1a5107ce5ad81f30a5633e2173c5c511a233fc16dc39f010e4a32165c2710af215fc2c18001052e071c8bb869b26fa) (ReplayFast.packedGroup 6 0x82c1ea95c0811707dc0198001076e019c055808b0aee15c40498d9d2b2a02f4625409380ce02ac2b880010a96011c2988092811700cc03380ab0002022c6ce81a10331022e03380ab0ae207dc019854b008e024c6c3808b12f62864a438a0a8127024c4bd8a148067019c0238001076e02ac05c803301ea15c40bb853116de0ca40a6c14d29a105de03380ab0ae200041db83f1040603e494b814d8d8a1eb207ac001283e00ce05c8067008e02ac0fb803306d605dc2bb857101ea0fbc5b6832904b60ffc3978dcd29a213e45c88b7f0ae62e1207ac067015615c42bb80470576000410183f1084203e494b87230d8a19bc33580f507e2019c11780ab000205ec69b814d038642dc12795d30f1e1b8436e802f02f20f0a0bdcd431a6a482c696417783ee02e4033804700020edc055857702ee06b411284eb0c16070c36d90b7049e4334696801f16fd05de2b88153235205fc19590cd2a2a2dba0a9ca6f07fe293a019c067008e02ac05c81f700020edc2a580110406054c0d686d521ba0894305807b02ee00ca0a9c571041606d41f581f101eb14b487c80f4817300041db823b252a08ec033804700020edc055854b048215dc2b880b907d637d40a981ad0b8208da0a9c20302a6312c0d48b35126605ec0e840b980ce02ac2bb823b048200042a580b90125090619c800100ce02ac2a583f30ede15c40a98399166908ee0338001076e02ac2a58203047614c439d83b90ae2024c59a83eb0e2e03e4120423b80ce02ac2a58047000207dc04583eb1bea06640d684eb0aee0ec411bc60b141d07de1dc800083e308dc67f41998a9606640a941a9812628542378b34831f14b44a1818e82ff1afc8d441778d1208020a6c0bb28ed03e643a887d219a1d7407c40f5803e03d46de40f9a16e03d6866822f04a220ec0bb406f858e362a033c00100de501c13f86d5076e06b403382e10e4a182c11280330d124994100851f01e902e6ab48c3a80df000403783b7017202ecaca40b980ce03e4000806f035207c405c814d007215c45018bd1065e05fc3048c02829b0004033806f01f20edc0f880b9029a28043f88626817307c403380f900de2e8c4f980b903e715c401c40b980020edc05c8ba7029a2e7cae841f180ce03e4000806f07722e6c5ee89fb000206941fd8725063e2f642da824b02164c4c2b88bde81f3000403781a527fa03e20a8c20b02a1070639d943882a300040e08d3e81f301bc00083b903520edc0f8803903e606941fd80670e4a07dc0a8820b0476094c2da824b01f226143628571091a2912129c5711a1a0c7c522423ba90e3c9486687d70ae2064c537420b841608dea4385711a8505461fd873b02a250e48e19288841715c467f41f180de082c00081a50d864f040ad81f10f1e433443b88210c9e171a0f8c001076e06941fd90b703e20942105c00103e60ee4526800100de0ee41db9313034a0fec1058d370b6a15f41258d25021603e41b9864284170c7c69741f784fa53720f9c1f703e600e20fbc06f0d8600040d283b9187a4f040ad81f7023a550c12884f90f1e1aac43b843883ef000403781a527820edc1fd81f9039a17c4113858b03860f3c85b8e8b0f1e1b1443b947083e304740e18227039b4f040fc85f102b6162c19083cf054e0d7a0d4c1a507f608c419c840703e238020a6d313034a0fec73985b5029906861ce862a833315c4a438c3282a7319c2b88c6a812730fc2b88c408117561c622400b88de002c131837a80df022c0378067174101be0458b330126022c0d4800104060fc40cc81cd00de24cc63381d10db60edc0fe8c4b0aee31940d08c332526536a037c1cd000206a40458093033213140a9806f0afa42dcab681c30726318c39586db06ee4c640fe8c2e839b00040d4808b0126066450a8a19098a054c03785710e5642dcab68a6906ee0684505419980020664a0b8c45187e13140a9872b1cfa42dc36d81c3076e4c646168f25188215ac0fe921083334f0c506417b8db607f2049c08b0352024c59a87eb0ae22cda049c00101260edc14a8667017612ec6e54093942a15c41db809314d1054639d8f0d10520f5c1e482c929a6082a05cc3b70125022e033808b1646022c0d4806717f2108400085710afa02e40bd8beb17ca4c4c0cc40b98ae2108400085df13fe29a41db80930a0e1b0c50284c50e5a1a1406080b90569022e0458b87011606a42be89ef02f62de2045c1a902a2022a0ccc0d50e4a4ffc13e803482f7000405e88cd046e0edc39281f72261022e9e18001076e08bc045817b039a007c8668881216e09440cc823b00be4e043958e7d0aaa34749088e768477007c1f68001040626fc6ad81770aee1e143c58d7d0fb221fc0d08c91082e372c68f82d32971066600f90cd04a2047485b81c31102108400083b70a2602f40fe822702de1b6c0cc872b1ace1c9408041cd88424f0c00083b707da080c6a1897d1a6214340e886db03fa349c2bb8d3f034233fc0e6878f0f0a21dcadf9597252e372c06b81870d8a199c27841cd83a21b6c85b8251038601b40e6856b0ee6484473e41fd817a1c4c25d93f283a3093c9d283310e5505ee5278a6f003e017c0e88a448117108400083b707da08bc10185710afa13140a9806f02f607f49e1808b1a524924696408ba7860edc05e88cd046e351c69990b71cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x349415d85771a7222cc67e837b0f0621d4407410d80be002c08681a10b62063c69e8d250aee34e406e88850f1e49220d0c05f16d904360338bdb00bf043402f81ad0342062a0d6c05f021a2e045a1872f1665068eaa1825b060a445a0d0c03301be37fc611418b8066337202fc00b00be3c34164818a832313ec66a418b8d2e070439d85970b1a1624a3986a880bf3c7c086818b029a00cc611803308423394669805f0aee32ec4598ce08317019c01981a303410436005810d031e00cc0df8cd502a315dc674410d801605fc0a6818f0a1a04343c190cd216e00cc0a88ce9184633b402f88b31979054644085770aaa1cac6ab41258756078c11340f580ce2f6a045c0bd0116233a005c0cb02fe002c036c0331845003ea008d1480170534019800f0016108466f400b840600cc2be857100da05440058dff12aa22fa005c5c701be002c0748431085e32f2005c4f907d2051c1018cd3001602f43c1889c80db00cc03680df1bfe3372036c203006607546728cdb1c1202f41c982b71c42233a007c14d0066339c25f83e9028e15f42b8800f0a5a0ca415d87d72b3a0b7428190cd0f6e062c0c88805100642dc128877b109a01b4092855f0e960dec13085e10bba1a2c187400f8ae215f428684bf07d2051c10180df03aa06b40a885c700161e0c07a823e80170fa4866800b001d05461f4822f1042208c0a890cd10761e1485b846504a106b601981ad19b5003e85b800f04a106b69ff80bd1c42124a0d4d4a107ae362a007c06d0a06200c3b8877b001d068e5cb8421178506860338b2282ff019c0198bc482f713949ff410d9eda563207ac0d70019019e03380f504d21cec1df9102816f16c42d484b90c1d019e033817b034603d40bd8067007216fc0f0920f016e05fc0d081a9021a1b6c6c941a982fe03d40bd8067007200cc60e85bf03c2483c36d81a10e56221443b844d0e45068e70d8038834306d4033817f093a1e846b1417f81ea05ec03380390b6208cc2df81e10a3a159c907834f0e3a12dc2ad417b82fe06b40d481a1034600cc00888311b261b940bd8c1a82ff06840d181a9035a03d40d3817f0c1621520bfc0f51c4a069c0bf86270cda171a0d6c067006628240d481a3034203d403381a7006605fc0d641b3834e16cc81285410da255820d6ca350fa628ba0d4c0331856068407a81a30352019c12383e51c4a127469e832f04b506a60338a6c834703d41b681a1834206b40d481a309fe314a0d4c1ad00ce068408b81a90366038427f8915099634ba0d9c1a9034210840338a60835306840d684e3035106b60d981ad0342019c0198c210f8228220dac033185506ce0d68033165d06b61dc81ad0342019c0199455146a28c407494532b1906b61dc81a103520c7c3138b6a8353019c4f741a181ea06840d481ad036613e428084e083670ee40d681a10b8e208c43b8785104208b40d480f50b6212fc0198c1d1cca03646e587211012183428c81c6835b2ccc0d4c3b9034200cc664891516a506860d081a380ce284a0d0c3b9006603d40338a3b183a06844f780f500ce00cc27c8499046906862e38821104622043c28877272606844f58a3d2b2e570486d81870d8a1d6a0d0c5c7104621dc3c2843b13de3ce43914179877e0b62033c01101ea019c0bc41999ff233d20bcc40d086a04d40bc80bb0b2e16340b9816d09a222ec34a86910d460efc14e871680cf019c008418f817a10a20bdd0db03be0eac0bd858d03465464122417f875654420bdd0db03be1f2a0bcc4351bc204d42c6859903ba075c180844510e200d20bbcdad0021054e48a8c2282a30fa41168821104620ac44087850fbe1cac11f919b19220dc445040f581ea00cc67340f58022267c2b880f4829b00cc5a940f5806633a2065c033199102e60198a368127077c457408b9c424ffa033cde1026a218a023c3650b5a5192019c03300020edc03380ab0022011c04581f7012602e42bb857101ea2fa476680ca81eb02e4298800081972f745f48b2507de0ca416e825b030e13e439d81b28173024c0fb808b006600041db80670156004402385c10ae22f7419480ca812707dc0198001076e019c05580112a92024c2b88531029a2f72049c067002200cc0fb9549011600041db80ab0a96011c04983fb034a02e42b885c70aee13e406594071b0e34446e7826f01ae147c0c784eb17ae10b438140cb97ba088460140b99042208c415888110ee1f7c2968be32b824e4c3628e011795024e0338011006607dcaa4808b0156011c00085770ae2024c0d684eb0c161b6c5eb942b17d9024e5ee8a03217a2c92045c08b0066019c0558011000215c42e08ba2811700cc03380ab002200040458ba70ae214c45d1408b80ce00cc00881f7173655244f98109015500ce0008033034a0fec0338047045e0edc055808b057615dc2b880931b3a506477f959501ae032c05e8d4c8127024c04581f70002019c29880ab0ae2011c00083b701720f9c2968df50fae433494a8f25148902e62b88a4f23521e3c27387ac8127022c0fb8001006606941fd83b700ce02ac2a580470aee15c405c809328323bfc0d0959501ae05443e480bd07fe353a05cc2bb034a0fec11783b70daa501c6888b1104de035c19a818f09d61b6c1f780cb0786525c0bd40938ae200040a991a90f1e433443b87d70a5a) (ReplayFast.packedGroup 6 0x54a2075c4ff1a1503961e395ba810b11ac9bc808504a9035694d846b010a05b2064c6f12975031e06a88eb020a4f2c31240bd8af202de0068040815f04d4206850d0582041c13684cd063902060068001030901060008ace801b0ee4002c00b001a066c002402b8582171c7ef886b104500160028041017a0322002c02b0016003400281551a7a0efc063402b801600340cd802a801b003405b800b015e142404040af801a02bc05b400d801603c412680b7020e19fc28691691fba003425c8dd2818f03c407581fd0db6093c39581c3110a36fc29a40b7808200140638d3d077e02da064c8cf26a24ffa063c041017a001407880eb0a260fc406380c91a5e1cac3968e59077a1b6c645878f03fa09441d5830906f633f2064c8851cb234ba063c00b01d6171c88b954310461a1408e94f50d560bb40b74041800a102c015c0eb000a049c2e3882310ee1e1400583f1252e1c8c6f58e650d8a199c0c380d70a8a1fa4179400581e204bc075802b008212fc005800509f219fc04fc73b0d6100161f4822d00090106005815501ca13e40d08041013e02de39d810c813f064405585710aee3542020c0e509f2068439d810d0a620322015c02b01e2002c04f804109f202dc05e81070cfe23340b786ab010a0a3c96440b781e200ac04f80af815e002a020c4bf01d60fa4116812f000b550cace85c71042208c8668785216e563485c80c700823ca43b5802f0009027e00580e509f2068405b80bd013d02de00580e50856064204fc4e9056e12bc13c845c805703c4005802b016e027c08380e509f2068405d80d50a3a05bc099860f0256076a04fc0b7005603c417d854b0a4e04bc101814701fe11cc05e8585101a204c40887bf0ed220fc199809f0bae3e9207fc18b0193064407240b78056002c14780f1005602dc05e80e509f2068446682b501fe44aa05bc0e50a9602ac0c8402b801603240cd80c9031e03c42e2824d0b86032400581070796039427c81a101d6001c05d816f023a09443c787852172061c11395470b46497c0158d21016e05fc28f8678819303c40a580e5019202f4466912d1fb9032600584f9049a02ec1d393ff0fd203244334191832233720d0c0eb07d20e4ca9e94492b61052e07880e509f203ac05d8fdd27fe44b446687e90192352c0a5843d192a17e46ab419b8cfe041c28683a71fba0f4c006414b8f0a42e40c38877001653d494b87e91ea1051621b8d38821b1c5c05e88cf0eaa07aa078c0f10856002a078cbc501e2002a07fc0bd119a233c7ee93ff225a079c37d8e3126a214f446540f3830e564a075c00b01d6052c6e18103017605d427c816d023a550c5e240eb801603ac39d81a1017a233c78f8513095a3f9c183804302ea021434992c922ae0a2432340eb801604340d080bd119e3c7c28988cd02ea021408380ff01e603ac0a281d70446066c22e91570bd217ac8f7410d8016068478f8513085604320d0c00b01763f742c383bf09d206bc908845902522de20acc39d02b1062e3d582c282ff16c444f4171880e50d2057c50d015d05462f687a4825f0b3c00540ad840602b2090c203083d03d610185d081e3188400840a38eca4a5a045c4f90b8e208c3c28877011502765c285331695022e159880880cf51141ba95f280170ee4005400f964e15c4592400b8016028c61e400b8146003c090800b0c261e82005c0a3001e002c03380f11a6e028c019857d01163492033c00b0242028c033803301ea45cc3d0887509f643340458d2917ae349c792809d19f103d6051812100661e8427d8571011634a2072c5c71042433485b81c30299028e0198c230146048401983170f4213e427d80f514ad028e090800b02fe45cc33880e50f4221d476284f9219a0e4c85b82510386047411481710146110a078c1a71d1e494402c80f10d021f9c2a84121801e062a072d1730ce221d476290cd0726190204ec3ab10d101b62bb8a48801f003c06540138cb61a343d88856801f01b40bf83e7013a002c019812f03260cbc6fa87d70fb2433443b90b70386004c2138dcd09f21404333800f1c1e165401c8f2506fe341a007d0b7038616d400780390b7a1bcc2b482e90a4a13cc08593bb19a9003e7928571001e329a009c17f025e080c019815119da0cbc6e6866f045e0f9c0c987d7107653448668251024242dc4408df50e561cb407286b3002505460bf812f03261f5c86690b70fb221dc1f3832f02a2109c27c85530b2a21ba0a8c17f025e064c2b887d7219a42dc19785531ae504be04e80b881eb0efc06088b6813b234c005c00b013a0682005c12f01ea06d404e800b023a29341688c3c825f02740df8151006602740da80f5037e30740d6800b036a03d40df85b10a1a04740978133025609443c787851cca035c94f8453006a148440441bf81ea02740da800b023a00cc128878f1cea332a07ac09d01e904367ee8319021906d604e8b6c829b02eca90409d829a002c08e803302fe09443c790cd0fae308c1f4809d083105ee0ec88b8821b05eca22405f922a2e82005c0331992019c005814d00be2e842378a1280bf0534005803300be11bc51b405f829a24540338a010017017c0d0810d00be002c0a8c18f037e00cc0a88cc4821b017c08681a18c0a34ba086c1a100ce002c02f810d17b600cc60e81ad831e16c469e8c8b187a)) (q (ReplayFast.packedGroup 6 0x28ec50290c104ce291c0e9849d0d35004600583fd01e203dc0d385b300120b04203817b029e52a4092400980220022007c00b001a0d52004c009001a0814040800f00be15e42bf807119d214ac0364071801a0814673400f801200341028b5300120034102805f093e15e40408ce9001e01b62c18cd480bf00341028ace805f17bc6644021800a33b2007c1050a12029a004c00917664ebc0078205001200bc02f89f700da0d54010406d977e2454038405f840a00145e4402f805e0024591402180be2f6a007c02f001204bc005835500e60084007867f00da0fd459185d90e221d1cafa83d105ea035c732878311024e4c2bb8bcc80db01c45ed400f801e002c1aa812f00da1c443a3859d012e1f045e1409796422c7427f821c80db01b43e0807117b101b659087ef0289003e005835506b204bc04b806d0cfe02741fa85d90e221d1c21183d105ea035c0078e650f0622049c985770ae2342204ec0710ae22f72038c32d021101b60368821104620ac44087df27263d8c0388711179e1f0458e4071977e2c7c0388bca812f0d542b88a0280e7002c1aa802f001200145028b2b0f822fdc0398c03012e2f8c2ec857717d9025e00287c117ee0cb4a68842705ba1b1428081871e0e2fb2039c215001501b6765857117e100be017820500122f12017c02f00420024005835500da03b4039832d0262109a039c00b07fa03c406b81a71c4a03b45ec84ff1d96445c6c988250dca1dd45e5807302f6023c0ca406d80160d54860800b0ae22fc427f8ecb1b2620ac37287df17a23d8c3888bdc805f00240b740219402002605c806d012e027401780a306aa00e40048b43182214ac0108c94814715e4560402f813a01b48d481230f1e1e140178355028240444bd8747023100be05c806d012e027405191a90f26221c396868702464e94318878f10ee14cc102822f0dba1d7c2bc854d09f2207c3e1802f050d028e8d4878f02ee16c405180390a3a202409c40a38a6600143af857909f2046a04ec06d012e02e40548039001216c44f7852b01ba1e3c12882bf0b06295a04bc0df012e002c1aa806d017208bc8d4853302461e3c3c988870aee0274a4393a50e5a1b8436e868712f615343e184b1005e028c33f895116ba1c445b440a3845e14cc8d4878f00160d5409193a50dc21b743c988870e5a1a1c2a687c3005e25ec36d80a2805f21dc3c283f11cca4a5c6e5802f01b1028e3268b6a813b15dc002875f09f202745c684991aad02768d4878f10ee001404e80a30309025e036800b06aa02e404b80e70aee295a073c507093227ba04bc0b900da025c0058355290e080c29380e707e203e494b86c502ae28d42778a4081cf279c1fc815480db01b406f40ab8532012a036c0b900da02ac01c8009028228dc09180ff12f61d7c2808861088101b605c806d001604ac091857702ba4e9436d80e701fe15e409193a50db6521c8d490cd0aee1f5c0058aa915b20cac64883a515cd039e8d4878f10ee14cc005800501ea039c4bd83a52a650576002817701fe15e457d412b80da002c019818a80db152c05c800500da3894388874703f604ac299812301ce225c0e488331ffd04ae03680b91c4a02a62bc89d880db02e486080f500da0b14095406d81ea0ff407880d700da46a42998123030a1e449d294870f7215dc054832d1bea106c0ae83c10f8e0c32054c3fd01e203dc0d38cfb0322348a036c3fd01e2069c04b806d033606cc29084b307d6521c0d1844f015204920cdc3fd01e203dc0d385b31bf60facae8872109f21b149b085430fae148420b84b306e60e4c11380890959065609284b280db521c1fe80f101ee069c51e817b096604941b9806c832305ec259837302490616299800512f634d208ccb6d289a30f205cc0df017204648d4878f030a25ec9d78d3681b3036430685e6830b15c42bf80ab06aa002c73a8a768173299c10a80b88233064408c8127040a339c093857f159d04660048039032a037c0048039290e46a42998185219a002c2b887d71a1a3d8c3888118832b037c00285330f3506460c88127040a28da0c8c19101be066c1dc8194833703d410289ce832b002401c9487045e06545318a4f148a37ec1f5950f28e2068c1d586c509824d843eb871308321b6c2fc8989049d065600481f28323002401c800505ed061607a8533069905de07a800516062b2429989de82df00145ff4155882a27a209cc005171903b6192800a812f29b4002c17702aa00cc39f8001000a0d541ac8719012e103c34b90eb0ece235c160910f027219fc33b93cf0fca44b43de82010c8a37e204bc1550002037c0768097065a534436287ba812f0554019873f000200141aa8531012d03b639f815500020014076415582ee2f140b78155017a0204006873f0e76100c60e8acf009a33a44168cbc82ab06140aa8195031f15e4567418b8af2273a0aac00b02aa061606f816f146e05664bd8bc482730fe41ce813902b20ce497394a70fe505be39f8cc8829700345674145963e27ac2998b6a82631fc450040ed82821cec076412b81ea2ba454889d30a662aea093d0c100150466004814481db0d9c52640a7823212e4053400980120d6400540a7a7ca111c1d080a7094e03b2086c123146d041e09889ce81ff141c21484470742129403f810b22f6223c8de40f18b66) (q (ReplayFast.packedGroup 6 0xac415b83831231053e3d185ce829b0e54083414b84ee0bc451490e308bd05261cd84c8828b0fe419e86cf06c104e609c8497092a11f47d74139918a126c24290b0826f231c10982091f1904c643a887d219a1d7412894492b1904be1da8714825710d42c68e2e824f21cc15a41258dd61b3c387400180020d5a090c0011809046e0008c16823300045dc411380023582084c0011af5041e0008cc0820b000463440f9800235d207bc0011ad103d60008bc681e3000457840ed80022592075c0011851039e0008ce281bf000456940dd800233ca06cc001199d03460008cf6819b000457140cb80022e92063c00118b103160008c42817b00045ab40b9800226c205bc001194502be0008b08815b00046b64079800231b2035c001189d015e1da8ede80930064012806b07b9000e00194ed080e36ec34888a3006f19f4a804003800615941d4810305aa01e48e1400385aa0a4c00182eb055a03340b294c080070b5406694ed0582101c00182f10092015c0ad81130686198a001c6670cfa000c01b409d8b5e439404e40a982b617c419140a7878a4bea051d3b700bd02860008b8a80cf3694033814c813b002401c881900bd025e26f93588117022c0008786812300046aa408b8002294450b83291455021e0008d2b14ba0cb464c407387fa117c25982ee80130024043941925ea022c1db8073034a0fec11592090399022e1db833d277d00260439419291e03dc004408780be367c2a58745010e022c1df95c9285e46ac2b0408b810e017c3a2807307560a4ca1795c8810f017c040c0c500e701c4a168c7300e24e2c03885af0bb601cc038942d02b250b4664407380e250b451b40718002017c11e800e80db000411e405f800233aa022c0011ae101060008c608067000468c402f80022ff2015d3af00150086196915b235100460008caa801f0004535400d800235e2005c0011a7500261db827706064ec435e40058df648fa000c00504660024206800b00660b043608011000200341fc914911ae056c1918211256d00160058001001e00cc00483f9000a0084015802f1c7222149c985710e560e1c5e8402f80be00ae005803300020024a0b80110042001400783f9290e157443b8e39102e2d6a010c00b0066483400440058016002401982c1010e010400580330002002400683f9000a38e4411849d0b8d002e9d7800b001200847fc8071005e00ac2bf83f1001600240408021015e04d428680bd199a309c67782bd003e1a144408ffb0e560f5c36d91c503f20454355402b8016002401080bd001a00aa017c00b0012008405e8005033100ae7fc8ad0804300845e2802f00e100860a5800b800a00840388a37008a048400594552452199c11a874722e9002e0108413001601b40688071008a15fc0028121005630942958583183d01b62bc804580162b3a010c021005601140a980ca808b00840058005020e04842bf8a390b6215e401c852b01ba08d4ad2402b8016063c1aa40218016004400289e714ee2d3c0908021165e0cbc31394d11b9a13e428086c50afe199c5a88f2116a90086008800b094629da005c00900163fcc038800900160d64007820300420114036802b081a332403984f9046a03043928dbb226212b2039c3f1045a445c6c985c70c621b9436e8821104620ac41d88770fbe4a5c6e5919b0c1a195c1cb402b87e2003c005812f001200ac237810900e6221444387851002192c11f4073a7261cb4a828bbc8057003c0058009177e00ac2b884f90a02332c24c8cc480db1f040048cc708de2f0c4188d93007a1b9465d404580e2003c02283bd0ae215dc51a8a3900da28ca022c021001e002400582c111024e4c395872d145e1b6c342840707564d840b883232a5601144fb407180222d4a036c5b1088e022c24c405f80222c8a022c1370c2d010609c8011808200140088121008a031c004404580820024002801102420b7c05682fb008a308c4ac863701fe08d2022c041002202b400281210b0603fc66d4041802202b424f40118082004402f806d024e01c4004800b008a003c039809109fe14045e1817d17c9024600482c11b26171c3728823177a21dc0a440738012002c02282c107fa01cc5e184ff0d7101ce118807280e3002c8608009001601140078071008a0b041fe823107462efc039c1a5073a4b9c05084d680e33fcc0028bd92b6e11c4765406d800a017c004800b008a2ffa02fc127002208bc0078009025e0bec02f948700e201b488b8d932a86171c31886dd023e208486690b7039e155c3e7865b0d1a213c19b875707d61f32036c06d001e017ca4380ea80e301b40058009001e017ca438ff319f63b2c9b0882080db017c00494ef0015017e004800b0582003c0a3800500be01b403881d30d3613fc261817d19c901c60028cc307d60244993406d828e001424e86c92a8500de16084070e36056c01b405f800a017c1d18d3c80bf003c00580091fe6001469a8d0309fe0eea01bc2c1080e1c6c88782a1006e06ac1784011816e276411880090016003c022805f002227dc860826713f21b940988d928023017c004800b001e0b041fe8359000a521c03680f11bfa004451783b70daa1dbc4908713079e0cf49f3863280db003c02f9487001208c4005806d04ce15c4522406d8ae228e202fc0090016003c0228231000a) (ReplayFast.packedGroup 6 0x18e2048b4907120e2c14d81e90136045408584f480b700740cb805e809f50ac0064009803a024c6c68009002e002a00ed4430016007400b403588b6015200ec40900e2034c314812d003a1e0426e81e900ed00761d4807101a604b4314801d03d20a4401a82b701da016c03a401d80e218a420482590b2e163400e824525420c0200ec07108120964069945f003a02c40b28169017e035403193e3172645c200ec10500e2013ca2f80d30052102408482b5003a44b40de81531c42169c032895b0316027c000410980e2102412c858d0c52034c01483010c6a092402d815301c9041602f888300e1013e069812d020638bc366858d009d04060228e83015d01ae03880870e4e017c021850d031603dc525809f00d6064204fc09502560422035c0bb00d60152021c043013d037629680408087066407b805f01ba1cec46a86af0086542414140f7876a017a076c50d020205d2042cf9f1f42043c7d2405d8b6647443a6404f8812517c21f804f00ba05d40c5808500a9031e7c09015023a405a059c5cb0c0d008e059853b0bd2031c011915081b74e8c94c9379064d031e2f58451097902e60928f94816f060c7cc40638326018c83e80ed2111018e09a811f20f1007e1f4822d0832534405b87d70fb2183441d87852956007c06381050cd206e4a15401f87d210643ec8785295608b43eb883b29a21834210866b057603dc3e6942b0d6a058a00bc11b01420fa41b5822d0172010448a800f00be04c40148883002202bc19482bb083253446e68421003e1f6433381130f9a1e1428686b51fca37ac7328045031a062406d874f02fe1ebc031801682630664006805f0142245400780b907d20dac0178421003e044c86688810e5a1cac28686310db6066c0578d9902624a5c391860d0d6619ac3be419b803e433485b81c306720e7421982cd00220f149cf852c82370284088805e816f02dc563811a8333571c02f41958bf60d149ae4193a10e41ec087909083232c2c057925d000103661e2924c817b02f406c418b8a1e017c287851302f5060e09c8f9282b7202c1e2913682af056c3cc4009801200e2067c0cf02ad05f6094900a802716ac28e93bd002616a20b9c45b020d055e26a84bc82a317a423640ad9f22083481b407980f21084056414f91364e42083c14f2112041c83e414f824a04e483c414da722052e2c7889b270a39ba0a4c5b70ace1c242c785ce827f16aca7540038922000a09cc48f000504d62458002825715ec0014129890e000a093c485000504962418002823f11fc001411d88f6000a087c4790005041e23b800281db11d400140df8936000a06ec73b02490016203800480930ff402440d3a8ba0b5a064c73b019103462fd8150813325ec3534025804a06da043c099062a1cf43799391010e226c04491fd21d902f60a680de8157501415b409d83ea04cc14f815681330b9402f40958b02000a048c6ed0a45021e2db814e8103025400140358162029401a4075845607fc000407384460642035d29b024d011e2568139000500a69d78de11ff204d40148f1f26f2000c05d816d02e6011c04b8128808f04d401480a3081a31548694029814600a47fc81351bc2216c8a68c37008e216c20681351bc23fe4051806b00e6434c2cd858d046601d41fd8ee71e5a1e041f187070ec602240b9851300a9011e46f8707008d01ce09a8ff9271e216c1da807311b604ac0758081020e03743e980e6810304d495d938f01a101ce1da938f10b601cc09a92bb017a037c06c80ed01a2021c08340738766028a023c135081a0ed40fc93c101521b3c023406b8672060a032c4a90a0a000a02ac1290005004e0698796800f16c41f8878510ee202411f8dcb0b3e1222001c00327160242001cd250122000c04c8013000e1cf40c5826919aa0ed409f40138006367c0484007812200c4001cd570132295c00380030e5622243ef81931891001e0038be702fa024404c805516f2027436d83eb045e25ec03291e903261f5c3ec8af5192a4334440806b009a094485b872d0b6e341c08e811f03861a143188327002648442b785190f8501960018c4880ab05f400189151891001e04c8a570006312404891e900ca352a001c00316f243040018b790462001c0be809100aa09dc0408d07021e1f4419c839b029251ec740819d0d8a51c4a688875065a01cc0558bae81030154048800316f202040008395076a173423140558122000c5bc8081000201540a58d0680ab05f4167809100aa06644bd8bc0829702443a283eb009a39745e0400382fa02640488195000608e41fc83b5268e3b7c2a4807d01ae53a472086670295000e0018cd282230e6c08841958a1619fc38f417d94ae02669db8090810f0e541f5817c80d736646a9400387d223843c287d90832105c1c9819306fa1e0c44080e3028e104c0ca8d070132021c001806a813322043a28098833331bc0018c1e832b4e4c21782ff00722f04000899f18dd064609b8000831f1be434a82a10c91062e5bc8be724ba295c6a5949d0f0652d464a4081a79202020c2c4592bf6115a0bec0831d064d141718c850d66195c3718794828b09dc0a240c587d60fbc062417b80da003a0bbc06d00bd05c631d846c82df453c8a8415da71a06ea0acc0f5017a039c91b8e6882af101c1c841558c02247402e95d682a7)))) (q (q (ReplayFast.packedGroup 6 0xbc37c829b071a070c0038011009621d4a6c9198802300b40144007801200bc14d802b002e00340058667000e4d1c008804501e900be0158017001a00241d4800b0cce00bc0d581450022011400380f4805f00ac00586671b9a00ac016802b002e0034028800a805b001c0658329023100a600391630fae433485b802e802f05dc007801d008500260bb800f005200ac2098008801705dc007801d0d621d1c0058007002e00ba002c6fb075200141499217067e00ec331401782ee003c00e86b10e761d1c3558685001a3dd40068007005e00b400b803300be1cb444487df02ee003c008804701ba199c08193d2806700b401940518cce011e00880459bf6543a019c685002237ec317402d8066011402383eb052600b2023c033072606a200bc01700650116003802e806700240bb800f005300740334009801602bc1f58045000f03dc02f8177001e0074004802907ee001c8958047014a02fc8c591410bd213ac0b9400782ee003c02f90c7056a02ec003800b00660e54057400782ee003c15a80bb00be0abc13b841d218e014409d80a1018a002c0bb800f003a105c04181011b8a1f64362800701e5014607c8177001e017c8638009055e09dc06282b501761074028805b00b204ac066405b82562c2a02cc6e505c604ac078405182ee003c004805f082200a4064851b04d1013e03e8062808317c40ab4033801200ca01ec08f042e02b201ac0811b4100c6a979150804b1aec62980e11701008600e8021006201c2010c0251b3e00d400e804f0042009428580010b721d0452689ef07d200f43c7878529564e34533403d9b32014201ac01d049a013c01080250a1600040a0818b010200d407d8d2f16da3dfc07184251f6500d6012850b0042000400e824d028200d4091832d200500d664e8b431eb21e0c8668d9900690086027801d010e00940c5856d008209340a0850b09f2016402d8b81193a0fa4091832d004236841c9808f007a031a02dc0250a16013c020801d010e00e402c818b0ada09340a0805b16863d643c190cd1e4a229c63f405b8a16062c27c8123065a368404783eb018e00841c9803c80b3322c697874916d901060208685004a16e43a087310e6e007428583d114c20164012801d0bee1bac0d58997146d0166027801d149a289400e89ef003a083a020c025114e0074012850b13de013c5308059022e010410f8fd680b300745268a43010e00e40e98f25146e574c3c783b3030e1e14ac7873480a3021c534404f804a4fc40438049804a142c000801d0072062c095404181d2284a01ac08700710096038801d8a2a00749cb805e803b143400e80350001007628a80410052009400e80c5008b002c019804d005d010628a850d003a044c02080110e5e002a01ac50d031600d2012c88d0a2a062c2868025008a025400040258092062c0278171031e101c18880a90a2a009400e850d00520a4c6c583a901b20f5c6f4865303860564075404f8092009400e850d031605b4ada88bd009e237c02c8054809f01bc024c4070316013c1eb8313009215d4a59404f8266101c0c5816f009305a4286818b0526016a012c5b3004a059c0cf8244804b362c2d98231004a00a4286818b0a2a0f241ef82c7059212f4027816b02ce03f485d805d053e012406d85c30a760152027c3c92a4d012604e877f0ab60232012c5150332143401282c90a2a007439d8697081e01ac39b86a90b2e1634aae4025881e1a5c0c593cf02de22ec28a806b1e1a05a4014873b2a4605e409081fb1f1a40fc094903a803b007435185d50a1a062c012803581764ffc7ee87e924220152012c01d0d42009401a818b24221434027801d0d42145415b82f30726035c08180a12b62002a01ac16b10b1009600e850d031600940b580b1112a00dc22c8106804b00d49a3801d0d4214340c582b5056209ec1d487e904f20094118810307fa54c4717824300920c6c05381950b1a47848768890804b1434000818b00aa43b40448025026d00d69a3850d003a1a8c350818b253200d4028805b809e0ac2028c515003a062c94c850d0d461a840b580b1006e0bcc22c82ab00a2002c00b805a80a3145400480bd20ed00d60819531108200dc179803505560d2200ec51503160074028816b006e14340588459059e05a4036814700ca418c8448fcf2116401c18281cb11c64154153904880db0c84153815a80cb01b4087906120fe0194802406da12e402c8338065860a004202dc1fb024240ec81f810f2071014602b851500bd013e3f48054807b062c00fc7e9056d00760c592110a2a00740b481710616004200ec18b2422479c051400992de510c00e805b001600f400480650115002601e8009009e0004005805b003a3634028800f0436028403c801f1b990146027800b00b601b407591e901cd013e01e801d0012016c0058075001e05ec04583eb08321f6403b80a101fe013c04080ae809f002402d8075003a002c007817b01160fac20c87d900ee028407f83a91b1a1024027805101264de415b8e210109024e1d485b1071a0e2c0728299067e042c12581b10155013e02d800b00ea022c36d804e80a30ea407f85b100a20e34072829900c752241454051875203fc2d8831103de2f54a4480c30496114c02883c700c619eca7f40778f0a5134075407580160074032c21b002d) (q (ReplayFast.packedGroup 5 0x7427c801507fa00b40af80d7008500b609183fd0016001c6399347009e015a00ac01d00464ebc00380110002062c04084f9005a545c01a8945002a026464e402d805a30f41968c10805b0cbc1958c8a80470074500801d004229b400e8011000a001c000818b00364ebc01b8251219a1f5c3c78877274a55b436d83931151006e025812b0045001600e8005003600b49d780210c2200bc01b803113dd00de00e8a4c806300741f88007002200040268a430062044450d403187e200746fd84d3021a1c840f690b8805f0074008801b040e2982016c01b003a280200dc01d0316001c0088001000a04ac04a8023003600a40204005800a00740a0818b1bde00446f8801900d90016002802f003a050400380110002062c0239007004a05f47bf402580d203ba002c00501ae00bc008818b005a014c22c803700490016017801d028200c400380110002062c00e8fb3012e450cab085eb019e0014023c12b14d100c600e8141000e0044000818b01023ecc2128f7e805f00740a0818b005700ac802402d8316001c0088001010200740a08f7e804f17d427e8090800f00bc0138029005a0efc38a871727460174003402d877e00a403280110e2e00b402993d0805b009c94d8106804f00b4014803b0052016c01780270c3e5722013c027005200bc02380310451011e0138007005200bc0f28046803f00a438a8143003e001a023d15124ce17d42f48715076e1b62018c3b7005a011c01d806700be088c37b803080ab01bc7cc402386a629a200dc2fd17f10066301802d0046016400d801922a20f6c2f484550a720152011c02322e101c6908846d056100ae803810f2015003610b81270426083406f90ad206639148224005805a00ac28e80050019000e05b80df000641f2037c0df017101a6016802b0dfd017686c822a804f00b40138069018202d422c845702a20172034c3bf018200a403487150ac6041a036d0050272402a032c029001d0176032851d04320172002c0b3000901ae0a5800480d30534002406782920012032d5dd0009017e0a7800480bb04fc00240138026001202dc069000901660c2800480ab0554002405182ba0012025c8190009011e72a8004807f00fc0024027804e0012022ce5d0009010e9bd800480835044002403ba71a0012019d29d000900be8fe8004805b16dc002402b8b560012014c7450009005e2dd80048023142c002400f8ba60012006c5cf0009002e2d78004801300142cd85930b9e16941f085a1031602ca003c4ab00a900160bb800f001600241d480070a220344149800508d20abc0c7861d0081001e0158017001a00241d4800b0cce) (ReplayFast.packedGroup 3 0x56003801d0316005400d80c300f6006200dc005000e00740c5813d002a380c903801980d600fa00ac0070091002e0118000800b001c0088001031600740a0800500160054010801b275e55241fe801900c601fc0158025004704ac01c4019803a006c0c58007002200040118081000a08c40a08d851f12049409c8f8500323e0a010d3af002a062c00380110002008c04084f917b6006c0b087750fb6458a00dc007002200040c58005003a006a00ac0230042005435693af000e0044000818b010213e401681611a7a32b43ba83eb0fb60df2016c023004200549d788531a7900560118007002200040c58081000a))) (q (ReplayFast.packedGroup 2 0x240778106801300140c58054800b00a400180170076062c0138005001207143549267025e547a004c0090006005c11980110316001c00e80331c9e1d4c2ba82851fd6004c2b4818100e50016001801703164d9cacd90ec8007062c00a8003000a062c00a800700221fa40008733056201c4037800d1f31) (q (ReplayFast.packedGroup 1 0x62c003801100020014040801d005200ec028806101be40aa002c0050013000c0148044800b062c0038011003a002c00180170022062c014803b000a) (ReplayFast.packedGroup 0 0xa4007818b0022001400180070002023c1da801f0079000e00180170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36475 : (runProg 6 (evenMask 217) (s36475,get4 s36475 0) p36475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h44 h46 h47 h56 h62 h64 h80 h84 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R (R Z7069 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z564,(R (R Z4776 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1581 93),Z5292,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6134,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z125 65),Z3880,(R (R Z7450 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z926,(R (R Z4913 u39 39) u103 103),Z926,Z926⟩,⟨Z1825,Z5525,Z1825,Z1825⟩,⟨Z2779,(R (R Z6314 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z286,(R Z4203 u26 26),Z286,Z286⟩,⟨Z1154,Z5023,Z1154,Z1154⟩,⟨Z2048,Z5657,Z2048,Z2048⟩,⟨Z3044,(R Z6474 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5157 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u44 Z2257 44),Z5956,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3430,(R Z6736 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R (R Z7188 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z612 u80 80),Z4816,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5434 u26 26),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3999 u26 26),(R (R Z7484 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z980,Z4952,Z980,Z980⟩,⟨Z1851,Z5553,Z1851,Z1851⟩,⟨(R u120 Z2869 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z305,Z4326,Z305,Z305⟩,⟨(R Z1197 u88 88),Z5064,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5693,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6538,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z495,Z4597,Z495,Z495⟩,⟨(R u84 Z1444 84),(R (R Z5214 u39 39) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),Z5998,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R Z6820 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R (R Z7305 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z714,Z4840,Z714,Z714⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6238,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4070 u26 26),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1070 93),(R (R Z4971 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1927,(R Z5593 u26 26),Z1927,Z1927⟩,⟨(R u113 Z2934 113),Z6390,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4386,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),Z5106,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z5733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u120 Z3298 120),(R Z6580 u116 116),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z511,Z4671,Z511,Z511⟩,⟨(R u29 Z1470 29),(R Z5237 u26 26),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),Z6048,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3550,(R Z6920 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3847,(R (R (R Z7424 u16 16) u80 80) u88 88),Z87⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4868 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z5483 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2719 113),Z6284,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z261,Z4132,Z261,Z261⟩,⟨Z1116,Z4996,Z1116,Z1116⟩,⟨Z1965,(R Z5619 u26 26),Z1965,Z1965⟩,⟨Z3016,Z6432,Z3016,Z3016⟩⟩,⟨⟨(R Z378 u16 16),(R Z4442 u26 26),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1355,(R (R Z5130 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2233,(R (R Z5791 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3351,(R Z6656 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z545,Z4751,Z545,Z545⟩,⟨(R u93 Z1498 93),Z5263,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2501 49),Z6088,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3620,(R Z6959 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R (R Z7074 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u44 Z569 44),(R Z4800 u26 26),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1591 93),Z5306,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6146 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3886,(R (R (R Z7455 u16 16) u80 80) u116 116),(R u65 Z129 65)⟩,⟨Z936,Z4920,Z936,Z936⟩,⟨(R u44 Z1829 44),Z5532,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2805,(R (R (R Z6325 u16 16) u80 80) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z290,Z4219,Z290,Z290⟩,⟨Z1164,(R (R Z5031 u39 39) u103 103),Z1164,Z1164⟩,⟨Z2069,Z5665,Z2069,Z2069⟩,⟨(R u124 Z3085 124),(R Z6484 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z460,(R (R Z4558 u39 39) u103 103),Z460,Z460⟩,⟨Z1408,(R (R Z5166 u39 39) u103 103),Z1408,Z1408⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5969 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3456,(R Z6742 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R (R Z7194 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4820,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5438 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6190,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4015,(R Z7635 u88 88),(R u84 Z175 84)⟩,⟨(R u84 Z1023 84),Z4956,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1867 u116 116),(R (R Z5560 u39 39) u103 103),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6354 u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z321,Z4334,Z321,Z321⟩,⟨Z1203,Z5068,Z1203,Z1203⟩,⟨(R u44 Z2139 44),Z5711,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6550,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4624 u39 39) u103 103),Z499,Z499⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5222 u26 26),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2328 109),Z6012,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3503,Z6840,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R (R Z7402 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z4849,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1750,(R (R Z5465 u39 39) u103 103),Z1750,Z1750⟩,⟨(R Z2626 u116 116),(R Z6248 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1083 93),Z4978,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R (R (R Z5600 u26 26) u39 39) u103 103),Z1943,Z1943⟩,⟨(R u62 Z2963 62),(R Z6402 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z354,(R (R Z4392 u39 39) u103 103),Z354,Z354⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨(R Z2188 u108 108),Z5746,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3309 124),Z6588,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z519,Z4734,Z519,Z519⟩,⟨(R u93 Z1486 93),(R Z5246 u26 26),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2469,Z6058,Z2469,Z2469⟩,⟨Z3582,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4877 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u62 Z2742 62),(R (R Z6298 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z267,Z4152,Z267,Z267⟩,⟨Z1121,Z5003,Z1121,Z1121⟩,⟨Z1969,(R (R (R Z5626 u26 26) u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z3023 u60 60),Z6440,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z386,(R Z4467 u26 26),Z386,Z386⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨(R Z2238 u108 108),Z5802,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,(R Z6666 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z550,Z4756,Z550,Z550⟩,⟨(R u29 Z1503 29),Z5270,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z6102,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R Z6973 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z14 1)⟩,⟨Z579,Z4804,Z579,Z579⟩,⟨(R u93 Z1595 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z6154,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z146,Z3983,(R (R (R Z7462 u16 16) u80 80) u116 116),Z146⟩,⟨(R Z960 u20 20),Z4926,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1833 44),Z5537,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2817 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z294,Z4229,Z294,Z294⟩,⟨(R Z1172 u31 31),Z5042,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2074,Z5675,Z2074,Z2074⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6498,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z477,Z4567,Z477,Z477⟩,⟨Z1412,Z5177,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z5976,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3464,(R (R Z6782 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4827 u26 26),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5446 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6200,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4019 u39 39) u103 103),(R Z7770 u116 116),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4960,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6366,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z331,(R (R Z4340 u39 39) u103 103),Z331,Z331⟩,⟨(R (R Z1223 u20 20) u56 56),Z5090,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2156,Z5718,Z2156,Z2156⟩,⟨Z3258,Z6558,Z3258,Z3258⟩⟩,⟨⟨Z503,(R (R Z4629 u39 39) u103 103),Z503,Z503⟩,⟨(R u124 Z1452 124),Z5226,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z6022,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3521,(R Z6857 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4854,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1755,Z5472,Z1755,Z1755⟩,⟨(R (R Z2652 u20 20) u60 60),Z6258,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4092 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,(R Z4985 u26 26),Z1098,Z1098⟩,⟨(R Z1950 u46 46),(R Z5607 u26 26),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 Z2986 124),Z6412,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z360,(R Z4430 u26 26),Z360,Z360⟩,⟨Z1344,(R Z5117 u26 26),Z1344,Z1344⟩,⟨(R u44 Z2197 44),(R (R Z5761 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3319,(R Z6606 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z530,Z4739,Z530,Z530⟩,⟨(R u93 Z1490 93),Z5251,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2485 u80 80),Z6068,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3595,(R (R Z6938 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z101 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4904,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1817 u103 103),(R Z5512 u26 26),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2754 62),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z275,(R (R Z4159 u39 39) u103 103),Z275,Z275⟩,⟨(R Z1143 u88 88),Z5007,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,(R Z5637 u26 26),Z1973,Z1973⟩,⟨(R u124 Z3030 124),(R Z6454 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4515,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨(R u44 Z2243 44),(R (R Z5818 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3382,Z6680,Z3382,Z3382⟩⟩,⟨⟨Z556,Z4767,Z556,Z556⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5278,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3645,Z6992,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7110 u88 88),(R u65 Z19 65)⟩,⟨Z593,Z4812,Z593,Z593⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5430,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2553 113),Z6164,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z163,Z3992,(R (R (R Z7477 u16 16) u80 80) u116 116),Z163⟩,⟨(R u84 Z970 84),Z4930,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z5546,Z1837,Z1837⟩,⟨Z2828,(R (R Z6340 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z298,Z4314,Z298,Z298⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨Z2083,(R (R Z5682 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6520,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z488,(R (R Z4591 u39 39) u103 103),Z488,Z488⟩,⟨Z1440,Z5210,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5990,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R (R Z7297 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z671,(R Z4831 u26 26),Z671,Z671⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6218,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4047,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1042,Z4967,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z5588 u26 26),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),Z6382,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,(R Z4369 u26 26),Z343,Z343⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R (R Z5726 u39 39) u103 103),Z2179,Z2179⟩,⟨Z3263,(R Z6568 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z507,(R (R Z4647 u39 39) u103 103),Z507,Z507⟩,⟨(R u84 Z1456 84),Z5230,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2411 109),Z6038,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3540,Z6893,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R (R Z7419 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z773 u80 80),Z4861,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u49 Z2687 49),(R Z6272 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z249,Z4117,Z249,Z249⟩,⟨Z1107,Z4992,Z1107,Z1107⟩,⟨Z1957,(R Z5611 u26 26),Z1957,Z1957⟩,⟨(R Z2997 u126 126),Z6420,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z369,(R (R (R Z4437 u26 26) u39 39) u103 103),Z369,Z369⟩,⟨Z1349,(R Z5126 u26 26),Z1349,Z1349⟩,⟨Z2209,Z5768,Z2209,Z2209⟩,⟨Z3324,Z6614,Z3324,Z3324⟩⟩,⟨⟨Z541,(R (R Z4743 u39 39) u103 103),Z541,Z541⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),(R Z6080 u116 116),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3615,(R (R Z6944 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R (R Z7444 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z4909,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,(R Z5520 u26 26),Z1821,Z1821⟩,⟨Z2770,(R (R Z6309 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z282,Z4170,Z282,Z282⟩,⟨(R Z1147 u88 88),Z5015,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u124 Z3034 124),(R Z6462 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4523 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5149 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u44 Z2249 44),(R (R Z5831 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3417,(R (R Z6716 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z560,Z4772,Z560,Z560⟩,⟨(R u93 Z1531 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6120,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3661,Z7004,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z4 1)⟩,⟨Z565,Z4777,Z565,Z565⟩,⟨(R u93 Z1582 93),Z5297,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6136,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z126 65),Z3881,(R (R Z7451 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z927,Z4914,Z927,Z927⟩,⟨(R u44 Z1826 44),Z5526,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2785 u126 126),(R (R Z6316 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z287,Z4211,Z287,Z287⟩,⟨Z1155,Z5028,Z1155,Z1155⟩,⟨(R (R Z2053 u39 39) u56 56),Z5662,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3051,(R Z6476 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),Z4551,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5159,Z1395,Z1395⟩,⟨(R u44 Z2260 44),Z5958,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3451,Z6738,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4817,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5435 u26 26) u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z4003,(R (R Z7486 u16 16) u80 80),Z172⟩,⟨Z988,(R Z4953 u26 26),Z988,Z988⟩,⟨Z1857,Z5554,Z1857,Z1857⟩,⟨(R u120 Z2874 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z308,Z4327,Z308,Z308⟩,⟨(R Z1198 u88 88),(R (R Z5065 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6540,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z496,Z4599,Z496,Z496⟩,⟨Z1445,Z5215,Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6000,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R Z6821 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),(R (R Z4841 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6240,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z189,Z4073,Z189,Z189⟩,⟨(R u93 Z1076 93),Z4972,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z5597 u26 26),Z1936,Z1936⟩,⟨Z2942,Z6392,Z2942,Z2942⟩⟩,⟨⟨(R Z351 u103 103),Z4388,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2185 u108 108),Z5737,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u120 Z3299 120),Z6582,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5238 u26 26),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R Z2433 u103 103),Z6050,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3555,(R Z6931 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3850,(R (R (R Z7425 u16 16) u80 80) u88 88),Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z4869,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R (R Z5487 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z6288,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,Z4134,Z262,Z262⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨Z1966,(R Z5620 u26 26),Z1966,Z1966⟩,⟨Z3017,Z6434,Z3017,Z3017⟩⟩,⟨⟨(R Z379 u16 16),(R Z4447 u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1356,Z5131,Z1356,Z1356⟩,⟨Z2235,(R (R Z5795 u39 39) u103 103),Z2235,Z2235⟩,⟨Z3352,(R Z6658 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z546,Z4753,Z546,Z546⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),Z6090,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3632,Z6962,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R (R (R Z7076 u16 16) u80 80) u116 116),(R u1 Z10 1)⟩,⟨Z573,Z4801,Z573,Z573⟩,⟨(R u93 Z1592 93),Z5419,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6148 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3973,(R (R Z7457 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z4922,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,(R (R Z5534 u39 39) u103 103),Z1830,Z1830⟩,⟨(R (R Z2808 u39 39) u56 56),(R (R (R Z6326 u16 16) u80 80) u116 116),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z291,(R (R Z4223 u39 39) u103 103),Z291,Z291⟩,⟨Z1167,(R (R Z5035 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u120 Z2070 120),(R (R Z5672 u39 39) u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3091 124),(R Z6486 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z466,(R (R Z4559 u39 39) u103 103),Z466,Z466⟩,⟨Z1409,(R (R Z5167 u39 39) u103 103),Z1409,Z1409⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z5970 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3458,(R (R Z6749 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R (R (R Z7196 u16 16) u80 80) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4821,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5442 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z176,Z4016,(R (R Z7661 u88 88) u116 116),Z176⟩,⟨(R u84 Z1029 84),Z4957,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5561 u39 39) u103 103),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z6358,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z323 u39 39),Z4336,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1204,Z5072,Z1204,Z1204⟩,⟨(R u44 Z2150 44),Z5712,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z6552,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4625 u39 39) u103 103),Z500,Z500⟩,⟨(R u124 Z1449 124),Z5223,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R Z6842 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3814,(R (R Z7403 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z722,Z4850,Z722,Z722⟩,⟨Z1751,Z5466,Z1751,Z1751⟩,⟨(R (R Z2649 u56 56) u60 60),Z6252,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1088 93),(R Z4981 u26 26),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u46 46),(R Z5601 u26 26),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6404 u88 88),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z356,Z4404,Z356,Z356⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨Z2189,(R (R Z5753 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u120 Z3310 120),Z6592,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z522,Z4736,Z522,Z522⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2475,Z6062,Z2475,Z2475⟩,⟨Z3585,(R (R Z6935 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4878 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z5498,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2743 62),(R (R Z6300 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z268,Z4156,Z268,Z268⟩,⟨Z1138,(R (R Z5004 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1970,(R (R (R Z5627 u26 26) u39 39) u103 103),Z1970,Z1970⟩,⟨(R u124 Z3026 124),Z6442,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z392,(R (R Z4483 u39 39) u103 103),Z392,Z392⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z5806,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,(R Z6668 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z551,Z4757,Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5271,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2507 113),Z6106,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3641,(R Z6974 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,Z7082,(R u1 Z15 1)⟩,⟨(R u44 Z580 44),(R (R Z4805 u39 39) u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6156,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z148,Z3989,(R (R Z7466 u16 16) u80 80),Z148⟩,⟨(R u84 Z967 84),Z4927,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R u120 Z2818 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z295,Z4231,Z295,Z295⟩,⟨Z1186,Z5046,Z1186,Z1186⟩,⟨(R u120 Z2075 120),Z5679,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),Z6500,(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨Z481,Z4587,Z481,Z481⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3465,(R (R Z6783 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R Z7259 u116 116),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4828 u26 26),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5447,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6202,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z180,Z4023,Z180,Z180⟩,⟨(R (R u84 Z1039 84) u116 116),Z4961,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u45 Z1879 45),Z5571,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2895 49),Z6368,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,Z4341,Z332,Z332⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5094 u39 39) u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2161 u46 46),Z5719,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3259,Z6560,Z3259,Z3259⟩⟩,⟨⟨Z504,(R (R Z4630 u39 39) u103 103),Z504,Z504⟩,⟨(R u84 Z1453 84),(R (R Z5227 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2362 109),Z6024,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3528,(R (R Z6886 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z768,Z4858,Z768,Z768⟩,⟨Z1756,(R (R Z5473 u39 39) u103 103),Z1756,Z1756⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6260,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4095,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,(R Z4986 u26 26),Z1099,Z1099⟩,⟨Z1951,(R Z5608 u26 26),Z1951,Z1951⟩,⟨(R u124 Z2987 124),Z6414,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z363,(R Z4431 u26 26),Z363,Z363⟩,⟨Z1345,(R (R (R Z5119 u26 26) u39 39) u103 103),Z1345,Z1345⟩,⟨(R u44 Z2198 44),(R (R Z5762 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3320,(R Z6608 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z531,Z4740,Z531,Z531⟩,⟨(R u93 Z1491 93),Z5252,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6070,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3596,(R (R (R Z6940 u16 16) u80 80) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R (R Z7436 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4906,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,(R (R (R Z5513 u26 26) u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2757 u56 56),(R (R Z6305 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,Z4161,Z276,Z276⟩,⟨(R Z1144 u88 88),Z5011,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,(R Z5638 u26 26),Z1974,Z1974⟩,⟨(R u124 Z3031 124),(R Z6456 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4519,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1368,Z5143,Z1368,Z1368⟩,⟨(R u44 Z2244 44),(R (R Z5822 u39 39) u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,Z6692,Z3385,Z3385⟩⟩,⟨⟨Z557,Z4769,Z557,Z557⟩,⟨(R u93 Z1527 93),Z5279,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6114,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,(R Z6995 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7136 u64 64),(R u65 Z20 65)⟩,⟨Z594,(R Z4813 u26 26),Z594,Z594⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z5431 u26 26),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2554 113),Z6170,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3994,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z971 84),Z4931,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1838 44),Z5550,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2831,(R (R Z6342 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z299,Z4315,Z299,Z299⟩,⟨Z1194,(R Z5060 u26 26),Z1194,Z1194⟩,⟨(R u45 Z2096 45),(R (R Z5686 u39 39) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6528,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z489,(R (R Z4592 u39 39) u103 103),Z489,Z489⟩,⟨(R u84 Z1441 84),Z5211,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z5992,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,(R (R Z6791 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R (R Z7298 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),(R Z4837 u26 26),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6220,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4051,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u29 Z1044 29),Z4968,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R Z5589 u26 26),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),Z6384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,(R Z4370 u26 26),Z347,Z347⟩,⟨(R u93 Z1286 93),(R Z5102 u26 26),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z5727 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6570,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z508,Z4651,Z508,Z508⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5234,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2412 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R (R Z7421 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z774 u80 80),Z4862,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1762,Z5480,Z1762,Z1762⟩,⟨(R u49 Z2693 49),Z6276,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z255,Z4119,Z255,Z255⟩,⟨Z1108,Z4993,Z1108,Z1108⟩,⟨Z1961,(R Z5616 u26 26),Z1961,Z1961⟩,⟨Z2999,(R Z6426 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z372,(R (R (R Z4438 u26 26) u39 39) u103 103),Z372,Z372⟩,⟨Z1350,Z5127,Z1350,Z1350⟩,⟨Z2229,Z5773,Z2229,Z2229⟩,⟨Z3328,Z6616,Z3328,Z3328⟩⟩,⟨⟨Z542,Z4744,Z542,Z542⟩,⟨(R u93 Z1495 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6082,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3617,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R (R Z7445 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z4910,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u120 Z2772 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z283,Z4172,Z283,Z283⟩,⟨Z1148,Z5020,Z1148,Z1148⟩,⟨Z2041,Z5654,Z2041,Z2041⟩,⟨(R u124 Z3035 124),(R Z6464 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4524 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,Z5150,Z1376,Z1376⟩,⟨(R u44 Z2251 44),Z5838,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3422,(R Z6719 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z561,Z4773,Z561,Z561⟩,⟨(R u93 Z1532 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),(R Z6122 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3668,(R Z7008 u64 64),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R (R Z7072 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z567,Z4783,Z567,Z567⟩,⟨(R u93 Z1583 93),Z5298,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6138,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3882,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z929,Z4915,Z929,Z929⟩,⟨(R u44 Z1827 44),Z5527,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2787,(R (R Z6318 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z288,Z4213,Z288,Z288⟩,⟨Z1158,(R (R Z5029 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2067,Z5663,Z2067,Z2067⟩,⟨(R u124 Z3079 124),(R Z6478 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨(R (R u44 Z2266 44) u60 60),Z5960,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3452,Z6739,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3761,(R (R Z7191 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4818 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5436 u26 26),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2574 u116 116),(R Z6186 u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u84 Z173 84),Z4011,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1017 84),Z4954,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5558,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2880 120),Z6350,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z314,Z4330,Z314,Z314⟩,⟨(R Z1199 u88 88),Z5066,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5709 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6546 u116 116),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z497,Z4619,Z497,Z497⟩,⟨(R u124 Z1446 124),Z5217,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),(R Z6008 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R (R Z6823 u88 88) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R Z7364 u116 116),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4842,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,Z5463,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z6242,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z4075,Z194,Z194⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z5598 u26 26),Z1937,Z1937⟩,⟨Z2946,Z6394,Z2946,Z2946⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4389 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,Z5108,Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z5738,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6584,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z513,Z4691,Z513,Z513⟩,⟨(R u93 Z1484 93),(R (R (R Z5239 u26 26) u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6052,Z2435,Z2435⟩,⟨Z3559,(R (R Z6932 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4875,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨Z2731,(R (R Z6294 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z263,(R Z4138 u26 26),Z263,Z263⟩,⟨Z1119,Z5001,Z1119,Z1119⟩,⟨Z1967,(R Z5624 u26 26),Z1967,Z1967⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨Z380,(R Z4449 u26 26),Z380,Z380⟩,⟨Z1357,Z5133,Z1357,Z1357⟩,⟨(R Z2236 u108 108),Z5796,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R Z6660 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z547,Z4754,Z547,Z547⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u49 Z2504 49),Z6094,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3633,Z6966,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R (R Z7078 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u44 Z574 44),Z4802,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1593 93),Z5421,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6150,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z139,Z3975,(R (R Z7459 u16 16) u80 80),Z139⟩,⟨(R Z958 u20 20),Z4923,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z292,Z4225,Z292,Z292⟩,⟨(R Z1169 u31 31),Z5036,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u120 Z2072 120),Z5673,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),(R Z6488 u88 88),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z470,(R (R Z4560 u39 39) u103 103),Z470,Z470⟩,⟨Z1410,(R (R Z5171 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R (R Z6764 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R (R Z7199 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4825,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5443,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4017 u39 39) u103 103),(R Z7699 u116 116),(R u84 Z177 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4958 u39 39) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5565 u39 39) u103 103),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6362,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z328,(R (R Z4338 u39 39) u103 103),Z328,Z328⟩,⟨Z1209,Z5088,Z1209,Z1209⟩,⟨(R u44 Z2151 44),Z5716,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z6554,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z501,(R (R Z4627 u39 39) u103 103),Z501,Z501⟩,⟨(R u84 Z1450 84),Z5224,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),Z6018,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,Z6848,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R (R Z7406 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z724,(R (R Z4851 u39 39) u103 103),Z724,Z724⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6254,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4087,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R Z4982 u26 26),Z1091,Z1091⟩,⟨(R Z1948 u46 46),(R Z5602 u26 26),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2975 124),Z6408,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z357,(R Z4422 u26 26),Z357,Z357⟩,⟨Z1342,(R Z5115 u26 26),Z1342,Z1342⟩,⟨(R u44 Z2192 44),Z5754,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3317,Z6594,Z3317,Z3317⟩⟩,⟨⟨Z524,Z4737,Z524,Z524⟩,⟨(R u93 Z1488 93),Z5248,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u108 108),Z6064,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3589,(R (R Z6936 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3856,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4882 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z5502,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2751 62),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z270,(R (R Z4157 u39 39) u103 103),Z270,Z270⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨Z1971,(R (R (R Z5631 u26 26) u39 39) u103 103),Z1971,Z1971⟩,⟨(R u124 Z3028 124),Z6444,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4491,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1362,(R (R Z5140 u39 39) u103 103),Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z5810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,Z6676,Z3373,Z3373⟩⟩,⟨⟨Z554,Z4758,Z554,Z554⟩,⟨(R u29 Z1508 29),Z5276,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6108,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,(R (R Z6976 u88 88) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R Z7108 u88 88),(R u1 Z16 1)⟩,⟨(R u44 Z581 44),Z4806,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1627 u16 16) u31 31),Z5425,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2531 49),Z6158,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z159,Z3990,(R (R (R Z7467 u16 16) u64 64) u80 80),Z159⟩,⟨(R u84 Z968 84),Z4928,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1835 44),(R (R Z5543 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2820 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z296,Z4236,Z296,Z296⟩,⟨Z1190,Z5050,Z1190,Z1190⟩,⟨(R u120 Z2076 120),(R (R Z5680 u39 39) u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),(R Z6512 u116 116),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4589 u39 39) u103 103),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1419,Z5208,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R Z5982 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3467,(R (R Z6784 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4829 u26 26),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6210 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4024,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4965,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨(R Z1894 u39 39),Z5576,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2902 49),(R Z6378 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨Z1254,Z5095,Z1254,Z1254⟩,⟨Z2170,Z5724,Z2170,Z2170⟩,⟨Z3260,Z6564,Z3260,Z3260⟩⟩,⟨⟨Z505,(R (R Z4631 u39 39) u103 103),Z505,Z505⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5228,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2364 109),Z6030,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,(R Z6889 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7414 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z771 u80 80),Z4859,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1759,Z5474,Z1759,Z1759⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6264,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z244,Z4099,Z244,Z244⟩,⟨Z1102,(R Z4990 u26 26),Z1102,Z1102⟩,⟨Z1954,(R (R (R Z5609 u26 26) u39 39) u103 103),Z1954,Z1954⟩,⟨(R u124 Z2988 124),Z6416,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z365,(R Z4433 u26 26),Z365,Z365⟩,⟨Z1347,(R Z5120 u26 26),Z1347,Z1347⟩,⟨(R u44 Z2199 44),(R (R Z5763 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3321,Z6610,Z3321,Z3321⟩⟩,⟨⟨Z536,Z4741,Z536,Z536⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6072,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3613,(R (R Z6941 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R (R Z7442 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z4907,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1819,(R Z5514 u26 26),Z1819,Z1819⟩,⟨(R u120 Z2763 120),(R (R Z6306 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z277,Z4163,Z277,Z277⟩,⟨(R Z1145 u88 88),(R (R Z5013 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,(R Z5642 u26 26),Z1975,Z1975⟩,⟨(R u124 Z3032 124),(R Z6458 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4521 u39 39) u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R u44 Z2246 44),(R (R Z5823 u39 39) u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3395,Z6696,Z3395,Z3395⟩⟩,⟨⟨Z558,Z4770,Z558,Z558⟩,⟨(R u93 Z1528 93),Z5280,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6116,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,Z6996,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7162 u64 64) u116 116),(R u65 Z21 65)⟩,⟨Z599,Z4814,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5432 u26 26),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3995,(R (R Z7481 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R u84 Z972 84),Z4932,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1845,(R (R Z5551 u39 39) u103 103),Z1845,Z1845⟩,⟨(R Z2839 u103 103),(R (R Z6344 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z300,(R Z4318 u26 26),Z300,Z300⟩,⟨(R Z1195 u88 88),Z5061,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z5687,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6534,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨Z1442,Z5212,Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z5994,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R (R Z7299 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4838,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1733,(R (R Z5456 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z185,Z4055,Z185,Z185⟩,⟨(R u29 Z1057 29),Z4969,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),(R (R (R Z5590 u26 26) u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2928 113),Z6386,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4373,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5731 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u124 Z3296 124),Z6572,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z509,Z4656,Z509,Z509⟩,⟨(R u124 Z1458 124),(R Z5235 u26 26),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2420 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3546,(R (R Z6902 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z776,Z4863,Z776,Z776⟩,⟨Z1763,(R (R Z5481 u39 39) u103 103),Z1763,Z1763⟩,⟨(R Z2705 u61 61),Z6280,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z256,Z4121,Z256,Z256⟩,⟨Z1111,(R (R Z4994 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1962,(R (R (R Z5617 u26 26) u39 39) u103 103),Z1962,Z1962⟩,⟨Z3011,(R Z6428 u116 116),Z3011,Z3011⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4439 u26 26) u39 39) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1353,Z5128,Z1353,Z1353⟩,⟨Z2230,(R (R Z5789 u39 39) u103 103),Z2230,Z2230⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩,⟨⟨Z543,Z4745,Z543,Z543⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),Z6084,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3618,Z6950,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z4911,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1823 44),Z5523,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2773 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z284,Z4188,Z284,Z284⟩,⟨Z1149,(R (R Z5021 u39 39) u103 103),Z1149,Z1149⟩,⟨Z2043,(R (R Z5655 u39 39) u103 103),Z2043,Z2043⟩,⟨Z3037,(R (R Z6470 u88 88) u116 116),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),Z4525,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5151,Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z5842,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3424,Z6723,Z3424,Z3424⟩⟩,⟨⟨Z562,Z4774,Z562,Z562⟩,⟨(R u93 Z1534 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3671,(R Z7030 u64 64),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R (R Z7073 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z568,Z4799,Z568,Z568⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3885,(R (R Z7453 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z934,Z4916,Z934,Z934⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨Z2802,(R (R Z6320 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z289,Z4215,Z289,Z289⟩,⟨Z1160,(R (R Z5030 u39 39) u103 103),Z1160,Z1160⟩,⟨(R u120 Z2068 120),(R (R Z5664 u39 39) u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3082 124),(R Z6482 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1407,(R (R Z5165 u39 39) u103 103),Z1407,Z1407⟩,⟨(R (R u44 Z2267 44) u60 60),Z5962,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3455,Z6740,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R (R Z7192 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z615 u108 108),Z4819,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5437 u26 26),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R Z6188 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z174,Z4014,(R Z7570 u88 88),Z174⟩,⟨(R u84 Z1018 84),Z4955,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1866 u108 108),(R (R Z5559 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6352,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z317,Z4332,Z317,Z317⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z3211,(R Z6548 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z498,(R (R Z4623 u39 39) u103 103),Z498,Z498⟩,⟨(R u84 Z1447 84),Z5221,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2326 109),Z6010,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,Z6839,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4848,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1749,Z5464,Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z6246 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4079,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z5599 u26 26),Z1940,Z1940⟩,⟨(R u62 Z2952 62),Z6396,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z353,(R (R Z4390 u39 39) u103 103),Z353,Z353⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨Z2187,Z5742,Z2187,Z2187⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6586,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z518,Z4733,Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z5242 u26 26),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6054 u88 88),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3581,(R (R Z6933 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3853,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4876 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z5493,Z1800,Z1800⟩,⟨Z2734,(R (R Z6296 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z264,Z4151,Z264,Z264⟩,⟨Z1120,Z5002,Z1120,Z1120⟩,⟨Z1968,(R (R (R Z5625 u26 26) u39 39) u103 103),Z1968,Z1968⟩,⟨(R Z3020 u60 60),Z6438,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z383,(R Z4450 u26 26),Z383,Z383⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z5801,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3357,(R Z6662 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z548,(R Z4755 u26 26),Z548,Z548⟩,⟨(R u29 Z1502 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6096,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R Z6970 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R (R Z7080 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u44 Z575 44),Z4803,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1594 93),Z5422,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6152,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z141,Z3979,(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨(R Z959 u20 20),Z4925,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1832 44),Z5536,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2815 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z293,Z4227,Z293,Z293⟩,⟨(R Z1170 u31 31),Z5041,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u120 Z2073 120),Z5674,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6494,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z472,Z4563,Z472,Z472⟩,⟨Z1411,Z5172,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z5974,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4826 u26 26),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6198,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,(R (R Z4018 u39 39) u103 103),(R Z7742 u116 116),Z178⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4959,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5566,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6364,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z329,(R (R Z4339 u39 39) u103 103),Z329,Z329⟩,⟨Z1215,(R Z5089 u26 26),Z1215,Z1215⟩,⟨(R u44 Z2152 44),(R (R Z5717 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3242,Z6556,Z3242,Z3242⟩⟩,⟨⟨Z502,(R (R Z4628 u39 39) u103 103),Z502,Z502⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6020,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3519,(R Z6850 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R (R Z7409 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4852,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨(R (R Z2651 u20 20) u56 56),Z6256,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4091 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R (R (R Z4983 u26 26) u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1949 u46 46),(R Z5603 u26 26),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 Z2976 124),Z6410,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z359,(R Z4427 u26 26),Z359,Z359⟩,⟨Z1343,(R Z5116 u26 26),Z1343,Z1343⟩,⟨(R u44 Z2193 44),Z5760,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3318,Z6596,Z3318,Z3318⟩⟩,⟨⟨Z525,(R Z4738 u26 26),Z525,Z525⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6066,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3591,(R (R Z6937 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z883,Z4888,Z883,Z883⟩,⟨Z1815,(R Z5511 u26 26),Z1815,Z1815⟩,⟨(R u62 Z2752 62),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z272,(R (R Z4158 u39 39) u103 103),Z272,Z272⟩,⟨(R Z1142 u88 88),Z5006,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,(R Z5632 u26 26),Z1972,Z1972⟩,⟨(R u124 Z3029 124),(R Z6452 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4496,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1363,Z5141,Z1363,Z1363⟩,⟨Z2241,(R (R Z5817 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3375,Z6678,Z3375,Z3375⟩⟩,⟨⟨Z555,(R (R Z4760 u39 39) u103 103),Z555,Z555⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5277 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2509 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3644,(R Z6977 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7109 u88 88),(R u1 Z18 1)⟩,⟨(R u44 Z585 44),Z4808,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5426,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2532 49),Z6162,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3991,(R (R (R Z7475 u16 16) u80 80) u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z969 84),(R (R Z4929 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1836 44),Z5545,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2822 120),(R (R Z6337 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z297,Z4251,Z297,Z297⟩,⟨Z1191,Z5058,Z1191,Z1191⟩,⟨(R Z2078 u103 103),(R (R Z5681 u39 39) u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),Z6518,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨Z486,(R (R Z4590 u39 39) u103 103),Z486,Z486⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R Z5209 u26 26),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨(R u109 Z2318 109),Z5986,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3488,(R (R Z6785 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R (R Z7296 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4830 u26 26) u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6214,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z182,Z4027,Z182,Z182⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R Z4966 u26 26),(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2908 49),(R Z6380 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z340,Z4367,Z340,Z340⟩,⟨(R Z1278 u26 26),Z5096,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2171,(R (R Z5725 u39 39) u103 103),Z2171,Z2171⟩,⟨Z3261,(R Z6566 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z506,(R (R Z4632 u39 39) u103 103),Z506,Z506⟩,⟨(R u124 Z1455 124),Z5229,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z6892,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R (R Z7415 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R (R Z4860 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨(R u49 Z2682 49),(R Z6270 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z1956,(R Z5610 u26 26),Z1956,Z1956⟩,⟨Z2992,Z6418,Z2992,Z2992⟩⟩,⟨⟨Z366,(R Z4435 u26 26),Z366,Z366⟩,⟨Z1348,(R Z5122 u26 26),Z1348,Z1348⟩,⟨Z2205,(R (R Z5767 u39 39) u103 103),Z2205,Z2205⟩,⟨Z3323,Z6612,Z3323,Z3323⟩⟩,⟨⟨Z539,Z4742,Z539,Z539⟩,⟨(R u93 Z1493 93),Z5258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6078 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R (R Z6942 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),(R Z4908 u26 26),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1820 44),(R Z5515 u26 26),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2764 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨Z1146,Z5014,Z1146,Z1146⟩,⟨Z1976,(R Z5646 u26 26),Z1976,Z1976⟩,⟨(R u124 Z3033 124),(R Z6460 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4522 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5148,Z1370,Z1370⟩,⟨(R u44 Z2247 44),(R (R Z5827 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3413,Z6713,Z3413,Z3413⟩⟩,⟨⟨Z559,(R Z4771 u26 26),Z559,Z559⟩,⟨(R u93 Z1529 93),Z5284,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6118,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3651,(R Z7000 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7173 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z605,Z4815,Z605,Z605⟩,⟨(R Z1654 u88 88),(R Z5433 u26 26),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),Z6178,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3998 u26 26),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z166 u20 20)⟩,⟨Z979,Z4936,Z979,Z979⟩,⟨Z1848,Z5552,Z1848,Z1848⟩,⟨(R u120 Z2868 120),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z302,(R Z4319 u26 26),Z302,Z302⟩,⟨(R Z1196 u88 88),Z5062,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5692,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6536,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z492,Z4596,Z492,Z492⟩,⟨(R u124 Z1443 124),Z5213,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z5996,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z6819 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R (R Z7301 u16 16) u80 80) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4839,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨(R u113 Z2613 113),(R Z6232 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4065,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1065,Z4970,Z1065,Z1065⟩,⟨Z1924,(R Z5592 u26 26),Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z6388,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4385,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),Z5105,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5732,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3297 124),(R Z6578 u116 116),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z510,Z4669,Z510,Z510⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5236 u26 26),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2421 109),Z6046,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3547,(R Z6916 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3845,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4867,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R (R Z5482 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),Z6282,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,Z4123,Z258,Z258⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨Z1963,(R Z5618 u26 26),Z1963,Z1963⟩,⟨Z3012,Z6430,Z3012,Z3012⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4440 u26 26) u39 39) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1354,Z5129,Z1354,Z1354⟩,⟨Z2232,(R (R Z5790 u39 39) u103 103),Z2232,Z2232⟩,⟨Z3339,(R Z6654 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z544,Z4750,Z544,Z544⟩,⟨(R u93 Z1497 93),Z5262,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2500 49),Z6086,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3619,Z6954,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R (R Z7449 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),Z4912,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R (R Z5524 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u120 Z2776 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z285,Z4195,Z285,Z285⟩,⟨Z1151,Z5022,Z1151,Z1151⟩,⟨Z2045,Z5656,Z2045,Z2045⟩,⟨Z3042,(R (R Z6472 u88 88) u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z440 65),Z4527,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5156,Z1391,Z1391⟩,⟨(R u44 Z2255 44),Z5954,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3427,(R (R Z6733 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z563,Z4775,Z563,Z563⟩,⟨(R u93 Z1580 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6132,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3675,(R Z7067 u64 64),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36475 ok36475)
