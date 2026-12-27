import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 12080021534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 9002983963562884136974) (lf 7449976939) (lf 7449976939))) (node (node (lf 13355901063) (lf 13422362659) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 98967589650476) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 1130531060959739942) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663525096) (lf 9002902910864219226148) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95667176464518) (lf 94567664025616) (lf 95667176464518) (lf 95667176464518)) (node (lf 65424767508519) (lf 7379562415175108132908) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 15973179502) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 134152767569976) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819738705199775878) (lf 98966247473176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499765) (lf 8265096220299510841420) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 17180983304) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 1153056759033544792) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1080958476085461022) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1044920335634071572) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 7305793440084505690132) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110511187435657) (lf 1135001675037114412) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446957) (lf 138550143057966) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771093) (lf 138005084799024) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 108862791794726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731948684) (lf 774698305979777040) (lf 9731948684) (lf 9731948684)) (node (lf 135802505322663) (lf 8265060175009817395246) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 8264916047727113371672) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1044912086343614476) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1080962874132037662) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1098963531296833558) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 9003056024455457079316) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155085) (lf 1080976068271767619) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 12885540928) (lf 1482805) (lf 1482805)) (node (lf 14564253847) (lf 1130512371275055172) (lf 14564253847) (lf 14564253847)) (node (lf 135805928259766) (lf 1107986671322202160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 46732801155093) (lf 819734302253563920) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710617616408) (lf 1135006070466002996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14832804045) (lf 5534689829625983565832) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 130855172161606) (lf 3195157) (lf 3195157))) (node (node (lf 972861642219094152) (lf 8264952076524132401176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 698139315498287116) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 8560262104693537964044) (lf 7986815079) (lf 7986815079)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 100060054863902) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674252) (lf 918844280247222302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 1130533259848810532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 129752439291926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891648401540) (lf 684626313432203280) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103916265447573) (lf 16912449614) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972287513) (lf 972886381565771846) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056435) (lf 1108013059601662000) (lf 2056435) (lf 2056435))) (node (node (lf 17044108140563) (lf 9298113855443775946768) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056381) (lf 900825483825446976) (lf 2056381) (lf 2056381)) (node (lf 123709958095064) (lf 1098953083654111240) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326245) (lf 134155988795496) (lf 3326245) (lf 3326245))) (node (node (lf 6510092319) (lf 9298059816646293913624) (lf 6510092319) (lf 6510092319)) (node (lf 125907840311429) (lf 1098963530625744908) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 9002839848374808018958) (lf 16577781959) (lf 16577781959)) (lf 3539297)))) (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 13690830878) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745223) (lf 698140415546802196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 9076842997451894620174) (lf 16040943819) (lf 16040943819))) (node (node (lf 9739988966106397196292) (lf 14228676692) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 112161729380396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 1098969578946330662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 130852890460196) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 105562780467216) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 9298077842039919706156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 210014103650366) (lf 8707836081472738623544) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301653) (lf 112160387203096) (lf 31337759301653) (lf 31337759301653)) (node (lf 1024061) (lf 1008922871206674510) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 1153049057083326472) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 1153056760107286632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 864786790262095902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 1130537656821645332) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 108861583835156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900803497552822404) (lf 1135006073083625524) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91882494649641645491191824) (lf 123157382692916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 1130512370469748792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 127554489745446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 9297933711458680799248) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8265096203806836424750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 140753461534830) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 7084333434206809341976) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 16845438984) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 7969822179145682452492) (lf 15906709733) (lf 15906709733)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 100060793061406) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 90170355744804) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856700463) (lf 90170020102166) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5167751181) (lf 138546787237955) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 138551351017536) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577716423) (lf 1130522266879852612) (lf 16577716423) (lf 16577716423)) (node (lf 7986815065) (lf 13288128560) (lf 7986815065) (lf 7986815065))) (node (node (lf 117108257235091) (lf 864770298527350800) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288703129) (lf 9298167918430513791028) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 8707529810309797806088) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 8560262136579375169606) (lf 3391773) (lf 3391773))) (node (node (lf 972878684850651272) (lf 819738700300075032) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1614019) (lf 747682759690207244) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 9003056020057410568204) (lf 7449927751) (lf 7449927751)) (lf 3178841))) (node (node (node (lf 4764852231) (lf 5235040286) (lf 4764852231) (lf 4764852231)) (node (lf 26941189349415) (lf 1080976068271767582) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423038629232654) (lf 1130537657895387172) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856913457) (lf 8781623039076013375510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43433863553039) (lf 9297843639466133225488) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210304249880) (lf 1130533262130511942) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436585663037500) (lf 140753863868464) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10256524826167014998022) (lf 774702701744472088) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2056383) (lf 918839882334961728) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 7305793433487435923464) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260711) (lf 135255768875116) (lf 3260711) (lf 3260711))) (node (node (lf 532497) (lf 9298077831044803428376) (lf 532497) (lf 532497)) (node (lf 8412670170696942895236) (lf 698139315632504846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258185) (lf 7969876223440722624526) (lf 7047258185) (lf 7047258185)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 16107044894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 85222083657748) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722712141) (lf 9002686729286012026900) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9740205143287027277830) (lf 15033983072) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1071961176664227982) (lf 138550008840236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726246480931749908) (lf 138001057775664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 8707836070477622345764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288473615) (lf 123154966773776) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1044953871208480856) (lf 1827027) (lf 1827027)) (node (lf 141304224555201) (lf 9076843020541638803512) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5972893719) (lf 138548666662936) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8559928838321111941132) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1153056760912593012) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 107212047630352) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 1080959575597105182) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 882790749182656534) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057627309) (lf 127553281785876) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739467) (lf 105558351306816) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 17181229094) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013723795) (lf 9297942718657935556624) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8855256909476329340980) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 140754334695542) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 8264925054926368129048) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 1071941932593037320) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 8560172032700990390284) (lf 16443613413) (lf 16443613413)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 954846689523949592) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1135007169977434142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 1130511269615927332) (lf 130305886871693) (lf 130305886871693)) (node (lf 110620845065368920025317422) (lf 101165136543766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95117487743109) (lf 684626310210977808) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025196665124454420) (lf 123158724870216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878626533526) (lf 1071964473856475204) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7852597305) (lf 15570108464) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136316053) (lf 9298023783451228373008) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532897432) (lf 900819986267308086) (lf 105565532897432) (lf 105565532897432)) (node (lf 6375989279) (lf 8781325793804024987656) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 127557845188696) (lf 3522845) (lf 3522845))) (node (node (lf 1279072875734794252) (lf 864774696573861912) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 46734412161093) (lf 891797947766325260) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 91268994875406) (lf 6912794663) (lf 6912794663)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 131948912164894) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745107) (lf 91269867372582) (lf 1745107) (lf 1745107)) (node (lf 1657386792662138928) (lf 972867685371478052) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81604190059559036492267526) (lf 819734300642754576) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 783720898397323308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272265) (lf 1107994370387132486) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719085) (lf 108863999754296) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256632915856606773254) (lf 864774695634059288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 954868679756595264) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 108860778528776) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 17181884534) (lf 3457327) (lf 3457327))) (node (node (lf 303139) (lf 1134990677303214104) (lf 303139) (lf 303139)) (node (lf 12027628456416746422278) (lf 85221681004558) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132506789388489) (lf 8560181040999756775438) (lf 132506789388489) (lf 132506789388489)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 864785690750451742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 891797948303196180) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 1098959680723877908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110511187370119) (lf 16913031292) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622097) (lf 11677581358) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 138003205521456) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 9002839861568947552294) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473609) (lf 6641602564839673528336) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1130538760896692312) (lf 1728715) (lf 1728715)) (node (lf 141304157438144) (lf 9076897063737167347768) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1677893641) (lf 7379472332187444281368) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 738675560167014408) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 7969732107153134878732) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 918833285130780702) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1130531059885998102) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 17181081620) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 954873077803057219) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 14967054535) (lf 1130537659237564472) (lf 14967054535) (lf 14967054535)) (node (lf 7986896951) (lf 1044936275599491120) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 7822230214356251344912) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 9298023803242437673012) (lf 3825655833) (lf 3825655833)) (node (lf 1024093) (lf 78074452492296) (lf 1024093) (lf 1024093)) (node (lf 3195149) (lf 1153055658179723332) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 7379508360984463310872) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 1107970729612066824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 1597470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 954868679756480542) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 16845668388) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 7969885235038023893014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774698310208405636) (lf 6641512492847125954576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 123158993305676) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568218308758) (lf 1130538759554515012) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1693418338862825528) (lf 1044953867785797680) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7822230218758660702340) (lf 9298077826646756917264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1008906378532208694) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 891787497708060680) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 135254426697816) (lf 3178789) (lf 3178789))) (node (node (lf 253969) (lf 900803493592891416) (lf 253969) (lf 253969)) (node (lf 97926681115943859833552900) (lf 1130531059214909452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 140747018207246) (lf 15638257831) (lf 15638257831)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 1135023662652096542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 107763145932836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783705509597364358) (lf 954842291477135376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493337) (lf 15570526312) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224653501) (lf 1153030368606601272) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893319) (lf 954846689523646488) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 9298167925027583557696) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 1153049062452035672) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 9298167903037351002136) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 16845488142) (lf 15503794375) (lf 15503794375)) (node (lf 128108541542600) (lf 130851414065166) (lf 128108541542600) (lf 128108541542600)) (lf 3309933))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 12214255646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 1130534357884059662) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 9076770939857856561166) (lf 16040960235) (lf 16040960235))) (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 100067101294636) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610181) (lf 1062940781927301158) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 118758262374436) (lf 7986913395) (lf 7986913395))) (node (node (lf 95667109314694) (lf 95667175669776) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508503) (lf 7527136367765052981292) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 16846274670) (lf 778315) (lf 778315)) (node (lf 210014640652382) (lf 135252279214136) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8855392030659290234956) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 8560262102494514708488) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 1153052362060709992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 1135001672419213342) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906181) (lf 1130531059751780372) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 107762072190996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 684626317392527492) (lf 819754099167117364) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62125695672337) (lf 105565196386356) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 882806692436803640) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 7969885243834116915238) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731948680) (lf 7822194185559232315408) (lf 9731948680) (lf 9731948680)) (node (lf 135801968320663) (lf 1008901980485697582) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 1130537662727225452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935))) (node (node (lf 3825410057) (lf 8855211858086892765208) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 882790748243132424) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1098955282677366796) (lf 7315693605) (lf 7315693605)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1135006070465789982) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 140747891458070) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1153049057888632852) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 1135019264605519939) (lf 5167489035) (lf 5167489035)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667223) (lf 13154607172) (lf 16577667223) (lf 16577667223)) (node (lf 7986913385) (lf 891820483057057840) (lf 7986913385) (lf 7986913385))) (node (node (lf 5704687637) (lf 8855256889685120040976) (lf 5704687637) (lf 5704687637)) (node (lf 106115288719541) (lf 8265096207105371308084) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 6789068426640514777096) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 134153707094086) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667668) (lf 8855247886883911794712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 698140415009931276) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 8707836057283482812428) (lf 7047274567) (lf 7047274567)) (lf 3375445))) (node (node (node (lf 4764803079) (lf 105557613084702) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 112155421147166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 1071946881670430756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 130851950936086) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 123159530176596) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385241) (lf 1130522267014070342) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 140753058463792) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 8855446040869469945872) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 7822320312737077985344) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 1107960283043069960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 135255500439656) (lf 3162407) (lf 3162407))) (node (node (lf 204817) (lf 918817892102406168) (lf 204817) (lf 204817)) (node (lf 8412670172896167502018) (lf 1130537656284774412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 9076626824669780443150) (lf 16577781927) (lf 16577781927)) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 1026919682631049378) (lf 639006) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 738675560972320788) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1153055654555844622) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760533807327459983364) (lf 15033172003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176664260774) (lf 116559775957036) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 1130537658029604902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 134151425392676) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 109960827043856) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 8265096202707324796972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 9002983986652628320312) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346069) (lf 10201186328) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 1080987063388209230) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 9003074032256896827400) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 9003083094431732973676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 95662746484766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874296258756) (lf 738675561106538518) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 8560181044298291658772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900803498022609030) (lf 1008906383028650038) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11216124835161333678096) (lf 138550545711156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8117540287063797563540) (lf 16845832248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 129753513033766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 8855446057362144362542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1130538762775740532) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 7379481339386699038744) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 1130522262853320712) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 8560117989505461846028) (lf 16443580645) (lf 16443580645)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 918817891968114712) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 954863182198259742) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 828752501791981604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076637231) (lf 91269531746326) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81000834017446539126980612) (lf 1080980466318344259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 112163608428616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907031) (lf 1044942876092203076) (lf 14966907031) (lf 14966907031)) (node (lf 7986815033) (lf 972886377069330480) (lf 7986815033) (lf 7986815033))) (node (node (lf 117110136283283) (lf 7822284257551779889168) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532897460) (lf 9298239976024551850036) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 82472499068936) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 9002983994349209714758) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 8264961083723387158552) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 85221546786828) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 9003074034455920082956) (lf 7449927719) (lf 7449927719)) (lf 3211609))) (node (node (node (lf 2617434119) (lf 116553870237726) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 1135019264605519902) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 1107975678689460260) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722695729) (lf 91270471270436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 25840603750411) (lf 9663922192) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460757) (lf 138553498501216) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 1071965573368102982) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585662906428) (lf 7305793459875714990136) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10256632915856673923090) (lf 783709901133430808) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1466539) (lf 7822338327135587500096) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 17181802604) (lf 3309863) (lf 3309863))) (node (node (lf 794641) (lf 954846689524039704) (lf 794641) (lf 794641)) (node (lf 8412670172895966150788) (lf 698140415144149006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 8560172033800502018062) (lf 7584161865) (lf 7584161865)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 16912449566) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 828747553519894548) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 90169885884436) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9740205143287027277828) (lf 16107462768) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 35737416622125) (lf 100067235512366) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 138001997414448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 1153055656032239652) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 131951059927056) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 9297978763947629002798) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 1130533263338471512) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 1153049060304551992) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31337759301641) (lf 6420241640352802766872) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 698139315229851656) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 8707502790911056789516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 10939924496) (lf 1409359877) (lf 1409359877)) (node (lf 3020251147) (lf 1135002771930857502) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296258696) (lf 891797948437413910) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 129752305074196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 954868679756505152) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 12214452278) (lf 12282405043) (lf 12282405043)) (node (lf 14564352199) (lf 1071957876786708536) (lf 14564352199) (lf 14564352199)) (node (lf 1135041811574325428) (lf 9003074048749571244070) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161207443) (lf 7084360451406527102992) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 7379562419573154644020) (lf 31339772813337) (lf 31339772813337)) (node (lf 761941) (lf 5239505895649074839560) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 8707836088069808390212) (lf 3260681) (lf 3260681))) (node (node (lf 119307280507017) (lf 8855220865286147522584) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 1130534357481406472) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 108861046964236) (lf 15906676933) (lf 15906676933)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 1080947480969371672) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 900825483422728222) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 891802896575283236) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 7305793441184017317910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112709673787525) (lf 83572547584016) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593222676) (lf 131954818023496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621060246) (lf 1098986071620747332) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7852466233) (lf 15838576688) (lf 7852466233) (lf 7852466233))) (node (node (lf 810731505810817156) (lf 7822338300747308433424) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 8855337975369133785142) (lf 105565532881048) (lf 105565532881048)) (node (lf 778271) (lf 90169080578056) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 129756868477016) (lf 3359007) (lf 3359007))) (node (node (lf 2080563215) (lf 7822284261949826400280) (lf 2080563215) (lf 2080563215)) (node (lf 97926090784102505085681668) (lf 10403020812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 9529851918) (lf 16040927463) (lf 16040927463)) (lf 3473755))) (node (node (node (lf 10134560903) (lf 13087637548) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 138546787237918) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 1130504672680280102) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1107975676205858852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81605370723237347941498886) (lf 864770297587548176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272217) (lf 140750777180230) (lf 15101272217) (lf 15101272217)) (node (lf 141304224719069) (lf 7969885253729721565240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 100615582834835) (lf 900803493189894168) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056363) (lf 1008911876090347584) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 7969885227341442498568) (lf 843811) (lf 843811)) (node (lf 3522863) (lf 8781695132953935151192) (lf 3522863) (lf 3522863))) (node (node (lf 319523) (lf 8265096191712208519192) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 882790748645785614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 118756785979406) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 918828887084204062) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 10403086356) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84122371432581) (lf 918828892922937388) (lf 84122371432581) (lf 84122371432581)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237781) (lf 127553751547952) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 7305793449980110340134) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724190736521) (lf 6715389541134645952528) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 900815588220796974) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1099005862830047336) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 108864805060676) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3825410069) (lf 7527046284777389129752) (lf 3825410069) (lf 3825410069)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 828739301008605196) (lf 7047258181) (lf 7047258181)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 954842291477176336) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 98961281417246) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130533258909286422) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 8560262109091584475156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 1080973869248479299) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 16577716441) (lf 1130538758749208632) (lf 16577716441) (lf 16577716441)) (node (lf 974903) (lf 1062950674377408560) (lf 974903) (lf 974903))) (node (node (lf 1677893651) (lf 9297969740255699828752) (lf 1677893651) (lf 1677893651)) (node (lf 4362543157) (lf 7527172400960118521908) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 8707502788712033533960) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 118760544075846) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 7527082313574408159256) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922748) (lf 1130538755527983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 1105927) (lf 94562496643102) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 1008911876090232862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 1130522264732368932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913796782) (lf 8560181045397803286550) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918813498284261508) (lf 6715299469142098378768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 140750642962500) (lf 1777753) (lf 1777753)) (node (lf 1693418338862694456) (lf 1062968266563715120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954862087049461892) (lf 1080943082922950672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 8265096208204882935862) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 9127198728) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 17181638744) (lf 3195173) (lf 3195173))) (node (node (lf 532511) (lf 7822320290746845429784) (lf 532511) (lf 532511)) (node (lf 117111747322053) (lf 1062934733606715404) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 101164599672846) (lf 16577847527) (lf 16577847527)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 1135030259721961502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610195) (lf 11141341222) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507124990184) (lf 108862657576996) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79174434898054) (lf 1008885487810887696) (lf 79174434898054) (lf 79174434898054)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 119311307448473) (lf 16846225512) (lf 119311307448473) (lf 119311307448473)) (node (lf 9445872513900345131196) (lf 118759604551736) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282175639) (lf 1008889885857398808) (lf 12282175639) (lf 12282175639)) (node (lf 532541) (lf 8855392028460266979400) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 9003074076237361938520) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 9298239960631389061144) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 972862741193359374) (lf 13490512007) (lf 13490512007)) (node (lf 131957033582792) (lf 134149948997646) (lf 131957033582792) (lf 131957033582792)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 12885426206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 1098963530759962638) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8781695092272004923406) (lf 15906726091) (lf 15906726091))) (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 1130533259983028262) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 127554355527716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 98965710602256) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 8265006130714777223212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154291384394) (lf 16375832692) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 210014640652350) (lf 17181376568) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1677910037) (lf 105563317338136) (lf 1677910037) (lf 1677910037)) (node (lf 499757) (lf 8855446073854818779212) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 8781623031379431981064) (lf 1892547) (lf 1892547)) (node (lf 3522869) (lf 9076897090125446414440) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 810743593928343582) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 1071941933398343700) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 8560172037099036901396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379382255801213173892) (lf 98966985883700) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446929) (lf 109963242962996) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206549) (lf 1130511270958104632) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 8560181054193896308774) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731932296) (lf 8264916043329066860560) (lf 9731932296) (lf 9731932296)) (node (lf 7010591510958326464662) (lf 1080959575597367342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1099009161364930670) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 127556503011396) (lf 3449251) (lf 3449251))) (node (node (lf 5972893705) (lf 9297933715856727310360) (lf 5972893705) (lf 5972893705)) (node (lf 516127) (lf 891797947497889800) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 1107962482066325516) (lf 7852564549) (lf 7852564549)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 819744752580083736) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 864791188308672542) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285601153092) (lf 747687708499165220) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211023) (lf 9076897043945958047764) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020038157) (lf 116553870327875) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864357) (lf 123158187999296) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577618119) (lf 16845930564) (lf 16577618119) (lf 16577618119)) (node (lf 7986913369) (lf 13153894448) (lf 7986913369) (lf 7986913369))) (node (node (lf 83418980840614172431630340) (lf 9297978747454954586128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 8855392017465150701620) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 81372987424776) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 135253218738246) (lf 3277079) (lf 3277079))) (node (node (lf 7969822186296669536392) (lf 9297969744653746339864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 9002983962463372509196) (lf 7047274535) (lf 7047274535)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 107215269134366) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 954875276826345502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 1130534359360454692) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946281) (lf 134150485868566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603766799) (lf 8264825971336519286800) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 131955623329876) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 1044943975603830854) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 1099008059235991600) (lf 2072701) (lf 2072701))) (node (node (lf 30238650327059) (lf 9298239956233342550032) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 8265042170506912530496) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 101164197019656) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211559) (lf 17181769832) (lf 3211559) (lf 3211559))) (node (node (lf 532505) (lf 7822338305145354944536) (lf 532505) (lf 532505)) (node (lf 7822338331541218279556) (lf 1107970729880502284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7305793436785970806798) (lf 15503777959) (lf 15503777959)) (lf 3195235)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 14227767326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1130493676355878932) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 7969669061156398088212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205138888510980100) (lf 15033720928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 1107976778201088038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 135250937036836) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 112159850332176) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 8264952088618760306734) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 2097307) (lf 2056413) (lf 2056413)) (node (lf 141304224686305) (lf 9076770962947600744504) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 9298167936022699835476) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1153051256106614792) (lf 1925283) (lf 1925283)) (node (lf 3178809) (lf 1153052362329145452) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 954858784151683102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972888033719779464) (lf 1130493676490096662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091597) (lf 9002902902068126203924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900803498022609028) (lf 1135007172595253302) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11216124835161333661712) (lf 105565330604086) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9003002018649834406036) (lf 1130522266074546232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 130853024677926) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013707411) (lf 783705505234534416) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 9298167915131978907694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 140753864188020) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 783709903281045528) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 1044920334828765192) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8707691942095406694412) (lf 15638241477) (lf 15638241477)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 89620398850072) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 1008906378532012062) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1130504672546062372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 9076545764274534137878) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743115) (lf 1135023662652096579) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 13422411848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577519767) (lf 1130531062973005892) (lf 16577519767) (lf 16577519767)) (node (lf 7986683961) (lf 1044943972181000240) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516071190661) (lf 8265006115321614434320) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 864791189248278582) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 7969669054559328321544) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 9003056051943247773766) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 8855256894083166552088) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 828747552983023628) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1153055654421626892) (lf 7986798663) (lf 7986798663)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 131948912074782) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 116553870327838) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 1130538757407031332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171752) (lf 828752495148138532) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 43432789794827) (lf 774698303697960976) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322458773) (lf 138554572243056) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1130534361642156102) (lf 14564368585) (lf 14564368585)) (node (lf 1711436585126035516) (lf 107764488110136) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10256632912558071889926) (lf 810731499300306968) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466523) (lf 8265060184905422045248) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 7969876220142187741192) (lf 827459) (lf 827459)) (node (lf 3326247) (lf 134156391448686) (lf 3326247) (lf 3326247))) (node (node (lf 794689) (lf 1008889885857792024) (lf 794689) (lf 794689)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 108861181181966) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3228009)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 30239724199943) (lf 783720896249823262) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745161) (lf 1130504671472320532) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564993069) (lf 91269397528596) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84122371432583) (lf 16107724912) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 1269808) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329415253) (lf 11140464678) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 7527136368864564609070) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1071975468972752984) (lf 2056415) (lf 2056415)) (node (lf 141304157569248) (lf 9003074058645175894072) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 48929945346057) (lf 6641602569237720039448) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 698140414741495816) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 774698305241579536) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 819754091852234782) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 10403102742) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127393965) (lf 130851816718356) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 1080969471201927232) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 16577667283) (lf 1130534360702631992) (lf 16577667283) (lf 16577667283)) (node (lf 2023543) (lf 12348489776) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 7379508356586416799760) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 7822284277342989189172) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 9002983993249698086980) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007063) (lf 9297942723055982067736) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 1098963530357309448) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 8560181039900245147660) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 1134990677303123992) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 918839882200645662) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 1130512369127571492) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 107762206408726) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 138551887888456) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004269683425430) (lf 1130537660042870852) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7047159865) (lf 15972810800) (lf 7047159865) (lf 7047159865))) (node (node (lf 954846693886673028) (lf 8265060158517142978576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 417835) (lf 8265060179407863906358) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 130856380121176) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777367054) (lf 8265006119719660945432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1044913185855242254) (lf 16577798375) (lf 16577798375)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1008922871206674462) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 882796796832153638) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 101166076067876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387275) (lf 918813493921300496) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 7527082324569524437036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564270233) (lf 14496784472) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719037) (lf 8560181064089500958776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893331) (lf 918817891967811608) (lf 10268893331) (lf 10268893331)) (node (lf 2056347) (lf 8265096213702441074752) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 9003056061838852423768) (lf 3178801) (lf 3178801))) (node (node (lf 1351843) (lf 8855392002071987912728) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 891797947900542990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582820) (lf 127552879132686) (lf 131957033582820) (lf 131957033582820)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 94563234840606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 16845537300) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 7969822183543728963604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110510650499205) (lf 918841537910636588) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695688721) (lf 123156980039726) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771141) (lf 138004279394352) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 107763280150566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724123619464) (lf 7084324422609508073488) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 7822320302841473335342) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 1130537662458789992) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 774702704026288152) (lf 5972893717) (lf 5972893717)) (node (lf 4228309023) (lf 85221278351368) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 9395634188) (lf 7047258149) (lf 7047258149)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 83567380250648) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 954862082686615582) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1071941933532561430) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368015970476) (lf 9002983966861419020308) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13624500363) (lf 112155421147203) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 109964048269376) (lf 16308920467) (lf 16308920467)) (node (lf 14967054487) (lf 140749837656120) (lf 14967054487) (lf 14967054487)) (node (lf 16577880247) (lf 1071957873766367280) (lf 16577880247) (lf 16577880247))) (node (node (lf 3556974613) (lf 7084369458605781860368) (lf 3556974613) (lf 3556974613)) (node (lf 3825639449) (lf 8855337974269622157364) (lf 3825639449) (lf 3825639449)) (node (lf 15101305037) (lf 9002650693891923230728) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 127556637229126) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 810731501045317656) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 140747891343368) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 95662008287262) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674276) (lf 1080969471201902622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 1044925283906158628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436268718) (lf 118757322850326) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 918828891648401546) (lf 7084234350616960499728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 15033172046) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 13288824902) (lf 6510288981) (lf 6510288981)) (node (lf 1693417238545760312) (lf 1108004263508508720) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954862087250813060) (lf 1134986279256702992) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548459) (lf 9298167919530025418806) (lf 1548459) (lf 1548459)) (node (lf 141302345474265) (lf 972852292208689160) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227941) (lf 129757942218856) (lf 3227941) (lf 3227941))) (node (node (lf 794655) (lf 8265042148516679974936) (lf 794655) (lf 794655)) (node (lf 125908377247941) (lf 1130533258238197772) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 7969822180245194080270) (lf 16040911047) (lf 16040911047)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 1135039055815114782) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 16845684774) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541484) (lf 7969885242734605287460) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 783705509597364358) (lf 1080943082922557456) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 9297969755648862617644) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622395033) (lf 15838961772) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513900345000124) (lf 127555697705016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 1080947480969068568) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9298113886230101524552) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 130851011411976) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 9076897081329353392216) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 11543085086) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1130531059349127182) (lf 15503777927) (lf 15503777927)) (node (lf 131957033566408) (lf 17181032462) (lf 131957033566408) (lf 131957033566408)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 13422362654) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1107970730014720014) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 9003056021156922195982) (lf 15906726059) (lf 15906726059))) (node (node (lf 40133852274697) (lf 1335374) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458745999) (lf 109962706092076) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1071947981182058534) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 129753378816036) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 100065222246416) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 918828887218683948) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 16846323828) (lf 1827037) (lf 1827037)) (node (lf 210014640521278) (lf 8560262128882793775160) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 13745439023113) (lf 109961363914776) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 9003056017858387312648) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1153055660595642472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 819750793317302302) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 1098963531162615828) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 9002893894868871446548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900799099506311300) (lf 1008905283517022260) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134704470204565) (lf 891813891691561016) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 118758396592166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 8855211853688846254096) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1135002771931119662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1108016360619688046) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 129755526299716) (lf 3482023) (lf 3482023))) (node (node (lf 5973155865) (lf 6715398552731947221016) (lf 5973155865) (lf 5973155865)) (node (lf 12953575607) (lf 10402988040) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 101164465455116) (lf 6778560549) (lf 6778560549)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 864774695835664408) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 918834384642424862) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052438445024641036) (lf 1130494776941264932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 1153055654958497812) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 131948912164931) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864341) (lf 131954281152576) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577618071) (lf 972885282054144068) (lf 16577618071) (lf 16577618071)) (node (lf 7986913337) (lf 972885277557686320) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516071190675) (lf 7527136352371890192400) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 8855446060660679245876) (lf 106115288719513) (lf 106115288719513)) (node (lf 1135030266232471756) (lf 7969660047360073564168) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3375389) (lf 17181491270) (lf 3375389) (lf 3375389))) (node (node (lf 972878684850667656) (lf 7379517368183718068248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 680003) (lf 1130493675819008012) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 9076770938758344933388) (lf 7986864231) (lf 7986864231)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 112155286855710) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1008918473160097822) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 1098968479434702884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856946225) (lf 17181098006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43432789811215) (lf 8855121781696298680336) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 138552693194836) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 1062958374113345606) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585663037532) (lf 140753461166128) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84022336846697872777953286) (lf 10200793112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564827) (lf 9298059838636526469184) (lf 1564827) (lf 1564827)) (node (lf 140752589668568) (lf 7969822176946659196936) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227943) (lf 130857722298476) (lf 3227943) (lf 3227943))) (node (node (lf 794649) (lf 8855355973274968883224) (lf 794649) (lf 794649)) (node (lf 8412634141899923931268) (lf 140747891376140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841)) (lf 3342691)))) (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 15033171998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 747682760227078164) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 8707538824106122330132) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143286557491204) (lf 15033172035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974708232082422267924) (lf 140748629696550) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16309182643) (lf 17181212708) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 9664315408) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 7379517380278345973806) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 2097403) (lf 1810587) (lf 1810587)) (node (lf 141304224686273) (lf 9003056044246666379320) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3825410071) (lf 123155503644696) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 698134917183275016) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 78074720927756) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 1153056760509939822) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 79169333739536) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1008901980485435422) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 747682760361295894) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091565) (lf 118757188632596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1138699) (lf 918839882200670272) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1130531062167699512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 134151559610406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 8855220860888101011472) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 140753998405750) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 17181474884) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 7822203197156533583896) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543153) (lf 1130533257969762312) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 9002839847275296391180) (lf 15638241445) (lf 15638241445)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 83568118751256) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1080963973643681822) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 882795697320525860) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1107967979624464406) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 1135039055815114819) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 116561655005256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621060294) (lf 1062957274601717828) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7852597337) (lf 14496235568) (lf 7852597337) (lf 7852597337))) (node (node (lf 117108257235077) (lf 8855301925681393827856) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717040857240) (lf 8265006136212335362102) (lf 101717040857240) (lf 101717040857240)) (node (lf 778319) (lf 8707538817509052563464) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 1153049061244076102) (lf 3490077) (lf 3490077))) (node (node (lf 172045) (lf 7379562404179991855128) (lf 172045) (lf 172045)) (node (lf 1613893) (lf 882790748511567884) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 90169483231246) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 138546787147806) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 123151745400862) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 140748495478820) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 11006246948) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 43433863667727) (lf 783705503086919696) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368537) (lf 1098987171132375110) (lf 14564368537) (lf 14564368537)) (node (lf 14020088509751603462204) (lf 1153029269094957112) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10256632915856673923078) (lf 819738698689265688) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2056371) (lf 8855355995265201438784) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 8560172030501967134728) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 17181868148) (lf 3375405) (lf 3375405))) (node (node (lf 4362280977) (lf 1080947480969461784) (lf 4362280977) (lf 4362280977)) (node (lf 43435608825863) (lf 747682759824424974) (lf 43435608825863) (lf 43435608825863)) (node (lf 132506789404873) (lf 7969885230639977381902) (lf 132506789404873) (lf 132506789404873)) (lf 3260777)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 810742494416699422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 882790749048438804) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 9932505108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695688749) (lf 109962840309806) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319301) (lf 2056240) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 1107976775717486630) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473613) (lf 6420241635954756255760) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1130537661385048152) (lf 1826971) (lf 1826971)) (node (lf 141304157569216) (lf 9003083065844430651448) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 48932092846103) (lf 7084324427007554584600) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 90169349013516) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 810727101253836816) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 864790088797028382) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 16845553686) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 134150351650836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 1135012667535679552) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 123157516910646) (lf 16308936883) (lf 16308936883)) (node (lf 14564352151) (lf 1098979474550980664) (lf 14564352151) (lf 14564352151)) (node (lf 974963) (lf 972878680487821360) (lf 974963) (lf 974963))) (node (node (lf 7748434236364146507923) (lf 7527082309176361648144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 8855301945472603127860) (lf 4362543159) (lf 4362543159)) (node (lf 761933) (lf 8707493781512778776584) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1130537656016338952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 118756651761676) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 1335326) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 105558351282206) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 108861718052886) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112711552835717) (lf 6420151563962208682000) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 116561923440716) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568620961942) (lf 1107993270875504708) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693418338862825560) (lf 2097200) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 954862087250813074) (lf 8855355968876922372112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1414164371881738282) (lf 8855355989767643299894) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 134154915053656) (lf 3490079) (lf 3490079))) (node (node (lf 253977) (lf 8855301930079440338968) (lf 253977) (lf 253977)) (node (lf 97926681115941660810297348) (lf 972862741059141644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1098956382188994574) (lf 15638257863) (lf 15638257863)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 1080980466318344222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 891803996086911014) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 8707691955289546227748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387271) (lf 79170071937040) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 810742496161595436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 16846094424) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224653533) (lf 9002902921859335503928) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615582834823) (lf 83568118448152) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 9298113881832055013440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 118756383326216) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 9076843038133824847960) (lf 3211569) (lf 3211569))) (node (node (lf 1368227) (lf 9298113859841822457880) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 10403037198) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080992019110461640) (lf 129751902421006) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 1008900880973791262) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 972862741596012564) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 9002839851673342902292) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110511187370117) (lf 1008900885470511148) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605713) (lf 131953073193006) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 138004682096688) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576181) (lf 8560172046994641551398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 7527046280379342618640) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418967) (lf 918829986730311726) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1130538761970434152) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 7822194189957278826520) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 828747552714588168) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 972854491231944716) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 107212584501272) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 1008905279020367902) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 1130534358420930582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 8781695095570539806740) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 954875276826345539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577667271) (lf 891820488761327684) (lf 16577667271) (lf 16577667271)) (node (lf 16577781943) (lf 1098979471933243440) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 7527091316375616405520) (lf 5704458261) (lf 5704458261)) (node (lf 4362543129) (lf 8265060178308352278580) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 1152999579059339272) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 129755660517446) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 7822230218754297856024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 698136016963354636) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 17181016076) (lf 7449944167) (lf 7449944167)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 98960543219742) (lf 1543577607) (lf 1543577607)) (node (lf 1062944631225090188) (lf 1135012667535654942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 1062939682415673380) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235950) (lf 127553416003606) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891447050372) (lf 7526956208386795044880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 16107044942) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 16845946950) (lf 5973385289) (lf 5973385289)) (node (lf 2072827) (lf 1099005860212703280) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 8855391997673941401616) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 7527172407557188288576) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 1044909887320358920) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 130857453863016) (lf 3309861) (lf 3309861))) (node (node (lf 4362330129) (lf 8855337958876459368472) (lf 4362330129) (lf 4362330129)) (node (lf 117111747289221) (lf 1071941932861472780) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 8560117990604973473806) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 95669054717996) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 972868789379727398) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541480) (lf 8560181053094384680996) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95667176464522) (lf 1134986279256309776) (lf 95667176464522) (lf 95667176464522)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627771322520) (lf 16846258284) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513899808129212) (lf 129754720993336) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159239) (lf 1134990677302820888) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 9298239987019668127816) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 1153055659521900632) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338053) (lf 11677319198) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 1062934733740933134) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8560262105793049591822) (lf 1925227) (lf 1925227)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p29750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c86cc16d0ed2435e3fe8744a1ab10a405542f980fa0ffa17ac2f906b60bd2869c53b21a315542b047a181061e82867c1f5009e0822359c12b02a51ab629d84f70ac11906359857b0d5918f632085790c79433629f870d0ac92dde34c869b16ed432e38b8566842316ec10844998932148a864c6030cb1381e05980d89c031a143554de18d0a16dc3554ddf8cc219ea6eec53f0e2d37161d583249b5f16440164dab9c0237726d4cdc51b5236bc6d54ddd9bba377c3678de09c03381c36a86d11c01381e6ff86d31c0d431e3da88170f79431607486491bf1430e0d3819d1c3537263cc87f29b8b37246e286d11b81372636a86d31b9136be3678dae9e033c047b08f510da63bf2860c5c30b8a3a82100c1f10076093c1004f019e023d5c3688efa9e031b543678f00a17f1a147ef50bd82560562851d0a31b1e045c6e950bb816603e285cc6df0e3142de34286aea16b3b4c76a86651da141661d183891f7e0ac41ab9059102542ce0f181d912f942c61d49008a15b0f2429d853d07d515a60f590ac8acf15a42838566905b20b43cbc3570f361e5a857c30b104e1e2e406878aa15b078c0ec897aa15715dc32c50a98d820c8c26850a7863213421dfc1eb077d42960f481e303b225c2851c11102123672850c0b301b5427e0e680da9dbb02cc07d4eb79d6e3b7283ec06320f94276180821aa1370ea41da509984ce196a7bec0250b253c661e183f29e1b3c6436886cf1e193c6678c86d51ef9425e1598376a07706cc81d4f078d8e1b14783509586be0dc412d509380aa0552848c1f70bbe164a847c1f3031a0c1c044908d8436422e32e872c9277422c49d86971271422e34c869b12c1422624a906aa10f02343adc75b210b2044397477990121de2841c5ed0432420632e87e8a0ff203c3ba5079a0c641e4046507d87860fcc046907b8f4e41e6407872ca0ef07744755075804600a407d50739a0e1b0c6855071846a0a22837ccb9058630a2836c48b10321f1e40687c6a0d70f24212906980960fa2833c94f20cb076c47e468b8b261b843458522a0c70f0c830c7a707e9417e48481db11d5417621185f2a0b7174c2fa505990461e42405c8190db61c96392880aa0af0f041ea5055901e1e9a829c1f10401414603980a4a09f044c08c8d9ca09b23440ed88dca097074c47550498512196a5cad049172a06145c9504983320634604504787061ba2822c5d30be5410e82186750b621bc438a8fe709d61aa2821c6750b621bc431c86370e2e1c541c6853d2086158412a85150a2e04047f38f9d1fa21aac16c8376a0871c5c1c681011fce3e747e882350d560b9412d50418d4a1bf281fc12b02a9038621c8529088d037606e801b01c140f62a083db08b51bfe1c3861d0dd90efe0f181e913a905762a286fe82af055c00e815c877b07d402485b905ca083a056c3bf06b20ef2055c0ad003202aa81dc073015540e602a83e48e43005c390871e9dc33e543ec4edd9db23ae43668ee09d6f40e475b86cb1db940e636a86c91d8140de2d683e2a06b07dc18a822aa067167410050318652134c159847102b540be2ec822aa05b16ac2fa502b85760dda814c54108bd3c0e15983269c1301540ac4e039c063bec77e86c91e05380e7018f510d9a3d8a701c6d50d963d626f1d0291c12380c36a8de2a05340a46ff86cb1bb940a636686c91bbd409e1e481f500ae00b2812c5b308a60faa601c23504b530066018c010a45408e80e87eaa04316ec02b83e6a03f1f5c3d1501d90221d6a80dc5d720291d8609683768e471c8c3b040bf839a02fa80cc0bb01f540561e583fe9f5317742f2828a8d630f2c80a42dd85ba16e434486b08f7f3ea43df50178c06195a80ac5e507fd404e2f1822aa02307dc116500f82620602806c12b0301402e0a4814f0059402611a828ea00f1504255473b90121cea802c38f07751eee41187ba8fef20243fb50038d0a1aa23c2c53d08b51cae3958784a00314fc1c98fff8dbe1bfa7fec8110f3d1e862f2822a801f003c00085a10c3e0f543fb88090f411c9e39387be9ff720543ed4ff98f461f5c3af4ff7871a3f2a3e5c79f10221f2a3a5c783101a1d2a7fac79f10221faa7f9c1cd01f53fc634c83830dd53fbe30186389fdb1e0c40688189fd7176c32b4fe9846a0a2a2fec5770d8117ee2fd85770bf93f9e2c185890cad3f962bb85790cad3f8e2a78f9e9fc31ca440e4fdf8bb61b02410c6711042208c4004fdd8ba617ea402c72710093ede1c28fb69fb71c1c7eccf9510253f5e4128fd5902a3efa7e9c54f0c8a1c0a7e8c38d07693efe1c08fbe9f9f0d247c94fcd83f207ec1bb4fcb846a09827e4c43b0a453f1e36f83950c6a1c027e2c071014e3f0e00d80fa9f8301e407d4fbf8a721a643754749902e1d223c0c8170f013ef634286ac9f770f7c0164fb981020ffa7dbc5390c321bb27dac2b31f6708d41c883769f6314e43754faf82a207227d6c5b707d1197e3ac865d901e1d8a080c65d0b02197a07fc0ff004204023b9c72b0ee53eae32386bb0e093ea640388289f4f1c247d2c27910521dc640387709f47191c7d0c5530e113e7e32287089f3b0ea438b4f9b825600b27ccc4710959205640b88148ea7208c3a94f9790561d5e3ef87569f2b208c4104f9387160ed23f1c39104b91d3e2ba87e9101e1f8a394c7290e9d) (ReplayFast.packedGroup 6 0x1df602281f70bb208ac3be8e4906463a348ce84292331467687691998d9a3a0a3bec5d903ee08a4133806d233210a474186d31d1616ac2fa8e6f075e0f0c33182ab0efa1e643d883f5233717248a551999216046c6e781d3140d465e2ec9195884e45c288cc041090a04a41eb816d0f3a203c3a14015a23200528c9c2ff043545ee1e4805122f51ade24f84a10d6e39e28c8c2e706a5463e895909d83e642728c6c6010c3d462e1738156a31317d42fd91878b5a10b28c2c12902d9460e2c28587005946061e1830721e24564895d12b0f5d45fe0868dcea2fb0f2c2d48051083245ee22b83e6a2f311542278522a2bb16b48ae44c5898a148a8b4c5d107860bec8b0d10d22b1167e2448e8a802b3a142cf8014a2b71074743510f82f6071a35bc5a51d15167e2cf91690ad639ec031910f0d6d446e80b8e88a19319cc86446b78b3e165435b459f9d0e168473c83c90b3e175c8b0459f8b3e39ea887c5d522b6446a2cfc0631d0e168473c859f1d1616548bc8e83221e0694048510f8ada15ac88751798792108c24e911507d2384c0289177839e365a8b6c1950b9a45b28bac1f7045545ce2eb841922e316b42fc516f894e0b9c357516d80c60f0c1fa87a70f5a203c3fe872d0e8a022c8b5c00502d941ee01480de802b3a1400a907b22d3175c2d486b6a13b173c84e51678d9a3a32049cf9d06ed024604880010125457620c85f2a28b0c5c115513f878200dc1eb513d8ce6405a83dce8520f6005288ac3c9228941ee73d806320f639ac0f985d1222a456410c82fb227e453c88d85d51d1e19e489e915ca27f018c89f808ca2cb19cc32d511580c642f61e1910ca0f716a42ec86b7883a17d22e3d1150c6d132e34286f10d51107633c8e8e802b3a14743907b083a3a0c00a8e6b00c2171c73a84cb0e5e20443cf86b72036106473c83c1006e0f5c1ea9113090a185423c84431d16384c7468d9705ce0c1c0268e49035a42f28aece89216f09b4737461587821852265c3cb18b2315c048808d032a0684017803721ee39247098e79083216b41f483e708e2128c22784cb0a451ade03081f30e5e1cd440887d70f3e1dac10d85710b9e3a3480d84191cf2185601b83d72226121485b8e8b05ce384a2e3c41d1d0601840d480910e6a1f5c3b580610d9a3a3c74685c705fe133472445c783e6086c10b85cb04ce3a2433b8100802b3a1c20e8e830bae07dc8ae8e75206a3924115822900be065417d831704ce0244746872f0e6a1cb440887d7101e1f943cf877b0e8605b400a8013000a175c3628e8b1d1e16ac87585f5083239bc33186771cf20a9c74483d50c2a171c35b515d83ee45743d05163847a0dda8b0c41907fd4216842879ea2bf00dc88950b7806e0f5c88984791d1616ac85b515d85f6107474181a903ee175c1e586cd0da63a3c7468e8b06460c7419085ab0d0a39242c9805f01221cb4407874302da1a1462c8c570252384c25284c50992148c305837705d61bd435544a5894a1bcc354514383e6173c183821a883b175c1e5841d07fd1ade35b8574a0f73a1473d907b1d0a018c8a7808d0e6a1f5c3b5914305f6456473585d922ba17247448e8f0cee3f942fa515d80c63a148add14f20f1451602a9144a27715d433b913aa2b307cc2e8821aa287018c8a7808d0e6e1e643d883c321e2450c74651578bb240d28aac479093e0f5c73c40af82ce005c05780ed0206373a8a1ce8f2286454c2e48e890cee3f9a8a9c3c307e9453e01780370066453a8a8c091011a061c0178037229f384c73c849f229b0f242d6914588460fa2846c1f303260bfc8468090a0f739ec0318e83228a39d48a68e6b03ee176481a822b1c920c5c0ca8e8d012241ec89b514d9d0639ec03181a5227e02428a5ce89229319dc747514784d608628a2c063078606a436686d301223a3c7468e8b0e6e17542d587990f620fd42e48e890cee17d28a1c3c31fbe3a242e483f4a283099c081513f8ba20f0c887511b9cf63a0c0318e8d226e1e9c407872d223544f62e881f307863f7c2c4865907ea099c3d7912b043144ee3008e88a273013481f5137878643c289ac019004e16dc24e83e8a267127c0aa51319ffa1ea2897c7990f6144b625082e702b144ae3eb876aa253060c0db8e13025243d2893c405078217b433186651d124434892c1f3043643ec10c82fb1d1a099c891c5db1fbe162432c5121806e0f5288fc5890cc112f625e84b70a45002682a87e8800f01fc73580811cf6174403c8dcf0002001c004826b223b0864886d10d0ed9446e0d28090a2330464737511784da086288ac5890d51444e1e085a509060f5a888c091221f1cdc886c7990f620fd2885c2c7028941a676e8dce89af0f2c20d906889ab135428884d6a21301540df510781061ac2882c47109a5440e34285b70b25440624283d6a1ff0f04036840521e243cc0b650fd8b6e12748354fad87923eb287dc30721c943e636a86cf1cea0b9c74550f7806a00c46cb50f587860fd40b490f3a1ae1eb2878c5cd07e943be3eb8734a1db06cc196c07301510cae19583630659019603281d302d112be23884aea1d716ac2fc50e980ca02c400b50e78d520adc32050e583e643723b3c1f304d60864078876721c7202439f50e1803a00640c050df83e60864845808ea1bb1714035821aa1b707cc094818905fe)) (q (ReplayFast.packedGroup 6 0x467a002ce751cf6016c6a9877d02d23a0c0d480051cd6458472480791b9e043473d85d11aa60f0c02d9110800b354c03d8dcf021a39ec6a9877d02d23a0c03f8e4900f6373c73a81a900b6423400281d321ea1724834508d9cf6354c3be81691d0601ec6e78e750352016c04587370f321ec42b990699d1217648a4918882d339d402d816900fe01e47358dcf229e068c2e8908c82d3453c73a805b1c9241a40b48e6aa0d3064c83441699cea39240c9914f0786016c00c802300f6373c086808b0e5e05a4408879f02aa1adc8aa45738b92119478c41699c2604a403d8dcf00b603b6396880f0e861cdc3cc87b10e5e204438f83c307ea05a41f8857301da005a3bec1790ef9423686f826b1cdd1df66a98e7b1c921df484651618786459a846ce7b1cea392402d8d53205e39ac03d8e491b9e074c09188ea8efb071c0c18e7500b6453c3be8e6b20d3023c8458014a05f1744846477d80f645fa00ac2ff22b1004e74280151aa646b400943d38372011c05240138026041400a8d53205e3a1400a8d5300261df40828183036206f483480a7084e0f4a834c0151aa63a14009877d036206f40c1810500960f4e1e98e788efb04143be902fa372028a3ffc6850d811df673d91bd0852109c3ff81ab1cea3a0c73c8e1320d239ac2e8806f090a01041e183f50f5220443cf877d07ad1ffe73a8e7b237a3924817842900da0f0c3ff8e6b0ba245823ffce751c9239ec74185d903ee08a413381050ffe46da817c2fb05fe40ba3bec5950ef946f608280a7237301148dbcd97022e39ba009c0151aa63a1400991ad8796175c21083fea25f07dc3d05129835602a2817ce6b0f9307dc81747ad808e028a39fc0f500590aa60e98dce802739ec00a8d531d0a0aa400981830e7e39248ab8e6b0f5a10a42138e831cf21f240518047033a384a3e4c5d100de060c1e1809d033a384c09583f50f5220443cf87c91b2e00f48898e8b05ce1aca3e4c06f023639bc6e7826b225e06023d6c183236d1cfe39f842903223a0a39fc1830152011c0a2c1851c25004e74280151aa60aa473d80130852109c7418e79028a0f4c0d880a3008e01147098d97090a238c25784710b5612ac2838541099e237c2ea844322b617d21e9ce83002a354c73d83c31c9201b439f81f30ba20fd43d488110f3e1c7c3d680a3005e011c0228e131b2e04a4242801701860f4a3d6c3c300da0fd43d3880f0f9206dc8948e13090a077427441459d0a00546a98e7b0552004c2138e7908523a0c05081450f5a39bc8ab8e6b0ba201bc6cb803d078646e41a791ad05ce3a2c1fa9131222546e60378319225e3a3413691371d121ea4408879f22263a2c74791a98b5619dc82d47ad9d0a00546a98e7b0552004c2138e79028a365c01e809d014210a474183c31c9201b439f85d107ea1ea43d688110ffa1e7c3a291131d16073c70982e7069e0bec0b6812702a51cfe7428e6b03ee17648d441459cf60aa400980a1084e39e42148e83023639bc6e78069237239ac2e8826b23763924897834f058205148068e12828b01a41e18041090a0fd43d487a70f56204440788090e821f2439f814509d200440ee80f0a25f17440f982fb06320874746876d225e44da830c80f20c146ee03483c303a60fd487a87ab0022202439f80f0a37307dc2ec9035235308ac18b84d48027004c8d480a68027004c72481b1236f02a48d4c047008a46b289dc24d1d0d004e0098e6b0ba201bc89d8d97235202a402391ada2ee384a8d4c1b7235146ae1e483e8a277011408d80a91b9e074c89440138bf60f0c0fb85d9206a08ac2fc90eb1c920bec18b85950b523a2c0368e8d1d0e1a0c2e690f10f521eb440887fd0fca1d140b6801322763a3a154ce75055246ac8d651b58ce63a1a8d6c1830152011c0cd8e12a35710a40d38e82a33b4274252c4c31d190aa673a82a90b2a129421484271d0639e43bec5a10efa3a1a079c0f321c7438c3d5477d8d9a3a3c74686792361129673a85f90bb217547358e8d0602467425242a99cea39ec1e1877d055239248ce8429084e3a0c73c8e6f1b2e46ac8d651b38b5646c62ea85f4a35b210c42086d30d9a3a3c7458e8d0b561a142ea91ad0bea164c3d186630cf217fc3eb8e870ff20934221861ea0d307dc2ec9069045546768ce890b0136261a8d7c6c71d1546b601e83d507ae110c23c84cb1d0d46ae0d591a9839e384a154ce751cf60f0c03682a91cd6459e2e8919ea23317548b344a59cea39bc1d78aaf23322af2154ce7b00da1df46cb8e75078607dc2ec9197045608a473c82fb055210a474191191c2610a474191971cf217646cb86d30d9a3a2c7468e8f0b561a1425285f50cf239bc7438463049a110c544823504bd0aa68cb8e79007a17640fb822904ce0f0c2fd85f90cc616a4743844307aa1e8c3eb877b1cde09341d782a88efb1df473d50698646459a3ffc06d07861b4c7458e8f0b5617d433186790cee3a1c74485c90c020fd43d787d70ffe19442329068a3431b1c746477d808a39d43be8e6b03e601bc2e891a11c9246742148e830d9a1b4c7468e8f1d1617542d585f50cc619dc7378e89075e09b48d3c219055641fe83f8762a33b43b48ce8e831d1a1b4c2ea90eb1d1546967ef8e88a3470d7414451a19cd617440378e750786467e17f9160a3330e9c192835b0769) (ReplayFast.packedGroup 6 0x1cb408c873f8332022224dc063030e04a424d46b79aa60fbe74280050802101c1f74615a0fe0a9a24dc30721b24562008ce7b002239d47418e85223200142008e851d06100c1f7d1711cf10c760f991a68023004473d422d837205c602380a8811716b43be40158b5a39e42ca808b00820f62008ce85002a16ac74580111cea130c8d04015845a0c746a98011036639ac73a8e6f0ba201bc0f983c3000a100474280151b9e09ac10c876d0ec61e6440787b10eea05c435b85f30ba63a241e9c46507ed05c6082810b014a01146cb4015845a0c746a98011036639ac73a8e6f000a10047428c5918ae0054095804707a605c43b1880f0eea18542f985850b0e00b405d84bd09363a3c2ae84fe82e301bc8ce4015845a0c746a98011036639ac73a8e6f00de00142008e851c26130c7468301213a1d8c40787750f1a005408286150be60ebc0cd85830ba60d0474486c7058209b47478e8b0d560aac37886671d0d0056052804522ed004e08d9176802308b418e8d531cd639d473785d100de0f0c00284011d0a392417f80150eca1d8c3b48811101e1ff43cf87410f1a1d141f785950b5a16ac2d48e791d163a1c0098e1307a6041439f8dcf03a61d9c00881708f23093422180ca8e7f046c6cb818f075e00f422183410d360f62009c5ab1d1616b473c81890116010400943ef845a39ac0378e751cde392400a87690ffa1d143b1880f0eea1db43cc87b1063a354c2e883c3000a100474283ef0656436c1fb8e130372011c1e981050e7e373c13584650d6e4114744473f85fe00142008e850c2a17cc2c285870ba6063c744816d04da049c39f89a687df08b4735806f1cea39bc72480150ec6203c3ba800508023a142ea85f307de373c13581110d6f198c1d782aa87df392473a822d063a354c00284011d0a39ac737806f002a1d8c40787750baa17cc30a83d307dd185633181050236365c1d782ab055a09b412691b51d110fbe1168e6b00de39d472485d121b6384a18ece6b1cea39bc037800508023a142038e790bf60f242d686630bf2174c2ea8e891d1a09b484e8763101e1dd418e83e9075e014415581151b2d08b673a800508023a140fb85d905ae3a0c116806300da01a41f78d531c92373c87685f9045243ac02380451cde16a413e8e8b1c260bd46cb8e8704be0b1c1268af685af0014742840b0806354c8cb8e78845b39d474287911d0a176473a800508021adc724822d1d0a176473a800508020b5c6a991970bf243ac73c85a91d163a1c41b80a9008e011470982f51b2e022c1638443031226fc30a89ba906f3a2c7248dcf1cea06e470982f503a6022c16384ef14790b5e6e78e6f1d0a17640fb8e75078600142008085080e453c08781931cf202241e485ad20ba1cbc408871f0e721d0416b83e9206e445402884411c26365c08f8129016243a4065883b049a050c74388370c42440c17a422d9d0a39d4116879189863a343c885ab235d1e4674285d9000a10042fc477d893e4452399c8230f220d5a18ec31d1ce908b674285d91cea0014200822d0d6f3a3487591ae883b1d143fe8732863b12748d7422d9cde3a142ec81f71cea0014200822d232e17e4114822b21d639e42d4827d063a3a2c743841d008e011470982f51b2e097c04582c70886093457a8af90c2b1504231441d9d0a16a47438e8b0afa39bc73a80050802315c05380a9023603d40dc8d9704be00b470982f5049a04dc04582c708e62be2116ce491d0a17640fb8e75000a10046a98407229e064c73c83c90b5a4174331811901121cbc39a872d10221f5c40787410ef61d0c16b83e9222a01446cb861505f608b4133841d22760a9a30ace491c2604a473a8d53032605b216bc479093e12747098e8b002704a488540059d0a004c00286b700fa373c03b8d53010239240418e6b00b639bc3be8e83032a043c16b8091060e1cbc39a8e8d10221f5c3cf876b044e15ac2e586151d1239e48a4859e8efb39bc08791510e6a1f5c3b582270b9e12fc74646b7810201dc0418d5300b601f46e78e6b1cea39240c982ff05ae39ba2cfc5d722b90b5e0f9810f04d602448458216800b004c7428e7b000a01d473580711b9e39bc13585d100e6392402d811105ae3a0c0c891ba85af39bc6e78e4904d617440f98429217a087417d83071d1a09fe2ea81698bf215ec36040078d6e41ac73c40059d0a004c6a980051cd639ec2e881691cde01e46e7805b021e089c3b1880f0e5a001c046422783e6451a0b4cd531c9206340028e7b1cd617441e1805b07ea1e9c407872d1cde354c076c1190121022e2d685ab0b3e39e2002cd53000a016c012807f00f605a403f8e490efa3a0c03d8dcf000a176473d805b004a04340ca8c5918ae022c07680031c2641a41a78351044e0b5c17083a904ce0ddc13f8e8908ca03cc2b9506985f60c5c8b68e8c8efb01fc724818d000a453c03d8dcf00fe39242ec8e7b00b60094086808b8786316462b808b0e6e1e643d890f10ae63a347448317069e0d44113838b075209fc1bb82d701da384a0b4cdcf1c9217646a98e7b02d246240868e491aa6373c0b48e8303061764091877d05f6089c133919b23751df67248dcf03a645b4746831711e103b601980ec82d3060c8a781bb1c260434076c12901da022a002ce7b000a01d473585d11cea01cc72483c300b6))) (q (q (ReplayFast.packedGroup 6 0xc8e0fb832320250c8673a8e131cf603b48178e6b00ea384c0948e7501da0014737902f1cd607dc85f8987084a39e42cd8fb91d1a178c3f7822b0ffa0bec19087450f1e059c1d7898506820ed41c7838b058e3a2c0ee8fbd09ee263a85fce131cea00148178e6b0d963a3427a80051cea39bc1d78abd03ee178c115832109de1b441da8fcf1d160e3c320502f800a170c1e180ed23021e843688e8d0eca1db474588110f3243f43cf87f31cf2166c020912707ae3a1c23c818b1d1d3ee618190fe8fdf00142e187ef101320242f64dc98d923a0a6a9c1f71f711f1640b87c48c230f042cd9100894737247414499894612622ffc1f304ea0862262c0050782166c1ea85750bda11042ff86630c223a1c2d884c48f570f041eb47a183e617148c943e9820e0232076c0ed1cdd062e2d884ca81db354c1f4902f01da3924002818b1cf61cd6266908e81db00140c58e7b0f4239ac3d58415032a03b400285c503e61cd43eb876b21ca086487d82fb04da3a3474486cf217e3a2a85bd08f00091ffe00286cf0ffe3a2a6e4cdc90009062e00284150786170c03183f5034a062a84ec1f721391e8600281f70f420c5c847c6c91d1941fe01981a1011d40be00283e91b931b5473a441783e6445a1f4cdc91d06354c00284170802104c73c902f097e13047468e49031a1eac1e583e91c2600cc09480050b82046484780891cd61cb40fb87a1101e0bec3a1816c87d3001424f805507d216dc85e502f800a372474188371ce9220e883832a8b9f1b4474544179b923a0c6a98005082e384c019902f1cea1eac25f84c11d1a39240c38129011e1cd439685cf0fae203c441876b0e8643ec0b68e6b05f61e823d5c061216e07dc73545cf8e5e1cdc40887990f3e1fcc2e744179b923a0c6a9907f1cea1304724818d0982392402f8005097e3a342e081bb130e1b0c20b84ed1d163a3c73c82e70b361eac32085ed0de219ac74350bd8d863a2a2e7c005082e173c73c84410782166c89050b780c2017c7358e49213b0c543d0508d8b8a089a83fcdc9205f3a0c0028837897e20da742c59b0b7e19a42f64dc99d06354c73d8063000a10342e183c31b923a14735902f1cea0fd43d787a703161f5c407876b0e5a456417d834f031a39242618e8d0d863a2c1738e1300661942834c6850b6e45ba817ce851cd6354c73d8063000a10342e183c3205e39242618e8d231e0fd2817c063000a103408c902e9d0b39ec6e48d5300c6001420685c3078607dc7428e7507ea1ebc3eb877b20d2392403f831504560d4411285df075a099c08c8e890cd20aaa834c0051cf6170c1e18d53081a018c1fa818d03153ee62f191449d0b39ec6a98063000a10342e183c307ea068c0c54dc99aa6018c002840d0b860f0c0c1818b07e9269e002883b8b86454a41bc6cb1d19202600286630cd619a488d8e868ff7181429147f980aa40fa3d5c0370fe21f5c39a8651823202322e7c005082e39e42cd84010b8217b436186630cd619a47478e8b1d0e3a242cfc5b10993180c262c6f10c6d0ffe39b8dc90bd90fbe6e487368317001420687a7101e1cb407640158cd617b2008c129031605b2002ce850022175c1e58005080200541ff8d5282e306dc0b840159d0a00442eb83cb000a100400a85ce8437422c0444015843600540308e8500220f2c002840118b2315c1838e8d0ca23a0c20881951cf216b42cf86631cde0fbc00c807d07d20f9c6e78541021e09ac3d584c909891eae227844d1b2e43dc7438089049a1cd415387d70ef51e8e2eb82d78802405210dce6f1d0a00442eb83cb000a10043d58e8d05ae3a0c10d85cf9f72392210dc01503e601842e7821b0ed21ff43a28763101e1cb43d142d7802a07cc03087ab1d1a173c10d8011098239240c68e85229e1d8c407872d002a018416b47ab8022005403081f3099a39243288e8307de01f46e7826b042e1d8c3b4880f0ffa1cb43a2801500c21e8e008819507de01f46e7810f22d6022200ace850022175c1e5800508020054735478d80d6436a3bec54109591d9e2eb873f87960ffe03b83fe8ca312fc00843ef80220014200901b1d09005604183fe8023004402d8e7b07863a141f78d5300e601d40388e491cd6373c0f985d10ca2174c2ea8e891d1a09d423283070029194673783ef1aa63a140028e7b080217e42d48e870bf600440388dcf00ea39ac02d914b04d617441e184650ca21fec40487ab07ed194623286010cce19421f7c01100b639ec0028e850816101c7418e79229e022c70983ef0b7a17642e985d51cd63a2474681f31cde09b424d82191c921d8c03c880f1b9e1cb4087873e87df0fbc73d473d90221fd216bc1190111005610e912b07ed004673d800508023a1400880151d06102c20182d71aa639e4735804b232a07cc03785d10152174c2ea8183036206dc7448e8d1c92384c094830702da1d143fe8769216e087235bc80f0e7900561e1800508023a1473786b7037a17ec11680a90cc6384c02580451cf2365c00a85bd0bb2174c2ea8e6b1d123a340f9826d00de1aec10e876510221fd48ad8741849a1684221918c802b00142008e850bf6198c2fc85950b523a1c1268443002a1e8c3eb87f90c3e18048a546b79cde00147428d5300c6101c8a78e790116384c35b85bd0bb2174c7358e8903e609b410c8763101e) (ReplayFast.packedGroup 6 0xd3473a80ed1c9200440368e7b083e173a008c34d01da0b6403a80070022179416b425f84be0d74132434d87aa03b41a68e8305b201d4724806d07a639ea1eac0ed069a3a0c16c8075000e0f4e2f2841f20290d3607682d9064242da16cce491cd60b640358007000a17140f980ed07a6100420d8e790b360d3473783f321ba3a243b685dd0f3213121a6ce491cd60b640358007069a3a0c17d83071d1a17843ff43d380d6001c1a68e8301da01dc80a80050bc2423a1a6c0ed00d6001c00284bf037a3a341a686c31d1606143258e12869b03b40358007097e3a3418381bd000a43943b487fd0e8a05b409381291c26011c89690bc85b3001473a85cf1c9239ac73a800500d620dc00340118022128a154c111209503ae0208610802303b4003800501d612fc74685c105523a240088e6b07e639ba154c41f028b01dc032c5dd2029004620f80770d61001e07680051cf6001c0088409080a3a0c73c90fd094900460038e7b01da00140a28e7500223a0c36486cf1d1a3a2c19083190d0a019473540119cde001c0a28e75069a384c07580051cf6170c1e180ed07a63a343618e8f1d1643f473c8041002239ac1f990631d12203c3ce87e907aa00542f684411d0e198c2cf422b8c0618da008c007028a39d41a68e1301da00143618e8b21fa39e40208e8f01d601cc00881831cf60f0c62c8c5703ee0aa418a87a906a20d3c112822b10220ec41d982d90b0616142bb85810f3e0ddc1eb83d5047611e422086a9087e1bcc25e43d38986001a0a2c0070013001436a878f1d05001e0088e49028a39bc07680471c9200440c18e7b000a316462b80070802102420285e90bd63a0c73c83c921fa127c745906b07ca13fc36886c30aee15e42d984410aaa14f473a8e8d1d0e0c8425a8e6b0a46113c1e98d96800f392473d8005001239ac8c08e8d07ea16542cc859b000e3a2c73c8e83094e1a1487c86ae87eb39ec00291811d1a170c1e183f50f5e1f5c3f884ca801303b40088183000a002473a83211d1a1b0c3648e8b1d06192e250918a8013001473d85c30daa3a0c154800901d6001436886cb002a3a2c7468e8f1d0e12840c5461f8b6645ea1fbc3ab1f690aae3bc82aa8553001441d8e7a81d703b400285990b363a2c87e8e78802339ec076800500223a0c20486d50d921b3c73a8e8d1d160c843428e6b22d20192008c0111cf603b40028c5918ae06e400382a9080210142f58e79079243f424f906b20723a2c27f85770af216cc22080eb0a7a1b4436185551d0e392473a8e8d096a148c2278d97064239ac73783d3800a170c1e1824d022e0f4c3b2876d0ec620443cc880f0fea1ec43ba861f07ee0a9c32582670cc23a221e9c00521ca0bec38f432180ea354a154c011000e39ec1548e6b064239d41a68e4923023a341e9880f0fd239bc265c0050b860fcc2f68e890cc6176c89284cb0d731e643b643d3800a170c831434d81da06e40238005025644b42524321800a170c1e186cb1d1a130c724910d0f410aa607680110372011c73d800500ea0aa472483211cea354c1168e8d084a1b0c73c8e8b09420b9c1a7815905f6049c87f43218022001c0028e7b0b861b443658e8b1d1a3a3c25089a70f5e1f5c3f8818b1d0e005473742a9800a1fbc3c78e7481d7011c81f40af8876117a009c30d06ed001e07680050b2a166c0034011800a39ec7098321055239ac00984090d921b3c7468e8b0d0a019400284090b860f0c17d83191c92004487983f480cb00147ef8e891cde07cc2e183c304da4472009c2a91cd60c8473d80051d0602bc20084051cf217ac737800501da43f47458e8f0d863a3470984c31c9204a400982fb01d5004e00285c30e3e1db43b187690f32203c3fe87b10eea1d1435c8e13025203b40de80050b86019408282ab075a0d343a18e8907a6004c6e743d387860f4a3a1d0fd1fbe15ec346906b05ee13ac1c9871880cb03b402581bd014a01c40328dce8e3f07cc10c86b984ce09b474485db223e3f7a075d0d921c902be07683211d0606f41548e6b1c2639ec0758e49015e3a2c4c384251cf21224276898c815f02bc73744cb800a170c262c7f3101102be8c08e8d025200142e180ed21fa1a1473c859b008202bc17d91a507e707cc1f940af800a166c8c08e8d0b860f0c87280af0eca449c4088e870f3e16c474783d708f2132a075ce83000a03ac252ce8b0d861292075ce1301da3a0c6e48e79008200140f985c307860fd43d487af10221f5c3f2879f0ed61fc48ac80ed1b9239e42618e8d0d7203aa1f9c26d0cd2420a0b3d0810bd903ae2628e8e815f07cc00285c3078603b43f587e91022203c38f87430ec61e9c00b8167043a0fcc0758267015e01c46e74dc98096109487642a98642001407680751aa63a346e480ed064201d473d8005037a0aa420084050152012c73c42a981da0c840de80751aa63a340fb8e13000a39ec2e18c5918ae1b0c74590fd1cf21fbc724812921ea43fc17d8225069e0d441c582d907520ddc13e82a88fdf001407680751aa63a343618e8b037a07dc73d8c5918ae0c54112822b069e0d442ef838b05b20ea4744837704fa373c23286bb13910c8619084a28b9f1b5474143219cea001473d80ed0642101473c90fd0b9d0c8673a8005064239243c7c6cb09490d061e190610fd103f6051801b01f9)) (q (ReplayFast.packedGroup 6 0x467e0608825102a1d241c683b506c646b48d080d5071207641a68fbf0a720744349919f126946b629a8617234f0e2437651a582a20bca8d0c8150e920d347df83890a7207443498b3b233f04e4179519d80f600b258dc6470c8a2c6a87dc57b21f5466e0eb898684d309a4184519780e2040a8cac62f1ffd1f0629d87c0a31f1a5c8c749dd83ba27728c9c81d0e3a15628c7c6bb22a244b28c6c3390d7644b434b84e322a1447e038911ea31318c48c0c0d504c145fe2988ff094a70b9c32049cf810240324b9c9cf03ca076c4b949cf939e075c529517b83ba076c5b25177871e451a3dfc7bf08cd45c62a7916f8872182a8b6c64f0e1145ae34c91698286391a2f9c5810be5459e4129161902a3fc28aecadf0c9e2a7a305c7090f7e11aa05ec0bd0c160f328adc0c103a1456629886970dd5455e34b834c9f1f1aec7c7515593ea075c53b51518db6453e39288268e031c04415514b8b9e20aa8a4c7c70915451e1d483baa28b0ea4147513b8a9e44b61cf912b8d761c1a168c24705a11f062aa87c0a24f0dfc29780c9224b050c0e847c189d6158a3b9c7730f8144863928818a23f0124054511d83ae29a288dc1d7144144662f0873ea22f1c0440e51158b72082a36ec8190e4a1b72888c1d713f544361e68522a217206c3798448a207096c11c8636a20312b425490ff80aa1e5287dc5890c6d3e4e1d383431f2543e60298208a1eb0e940ea870702be1ad419450f3874e0d1c1dc50f191c2235c07788d0a1d301241064fc780ba043c044475b833e3f1c3ad80909f3701e47cd50e58ba2086286fc03b022a421a86ec0b30249436e01a8115210e420286cc285020543560898090a1a701f403247f389121fca306c7270c191dd603d8774a17f406c04084d29d0f00cc2088e86a17b013c106504b8b76412a85bc76b080243bc046503980a640e2854c24102460372847c04d02b540d603f9034a11b014c2dc82ed041d420e02883e4a103167401d50638b76015c1f35061874e3f3a82ec5c3081a00d482dc59d07fd41462ce85bf0cd23a2401d43e9806201741f4504b80ae46aa1ffc3ff011912e625c84b30a45410e24f84a48f6f01543db504188921bcc30644178b96105a81cc5af206f0b8c10750338102406a817c5a720ad40961598328a04316b421185f8a02702348458218a02306cc8284ff58092029a7e8d0571fea17b201dc03b0492414a7e3c0410586080a7e1c429009243b27dec5b9041d3ee615983ab06513ed628384d29f6315dc80a4f0787223f2a747c1511f313a360ba81369d1701cc0d880a89d1340743f585ec8a2314442b04e87890a1eaa741c4011d051f562e987d49d07169c8298ff90f5539ee2ec85af22ea08a410783f7041939e62dd820e82c3058400b4e75871a0ed41b282609cdf20b43824e6b8b760832724c0730362028a709c0490411373e03b8421014d118e03b91ac88bb117428584629b2f0a142ef90108eeb0a143ba4c59868e0ed21dbc3a7076d03ce03484ff04de03ca62bc2b305dd27562f18228934f08f42c9497b826e00b237ac6f50c8120de25383e69047160431b48179fca416a408c5d32279203e2d485f4901b16cc1f3480987520ee2403c53b09551ffe29e84588ffb011409047f5829604da3f9c5a50f551fbe1ac832e8fcf012c2d683228fcb144c2b247df80ea02a23eec5d50bf11f5e0ee8ad08fab19dc2f947d380ea029a3e8c5d523291f3e29e845b0f9b144c2b047b986460f942db84ac807304a401c80b10e411ede2538fac8f6b314c62a85228bef16a433985f68f5f1e6c2cd80410fd63ff43d547a78b863c623d0c06721191e7e2e282188f37166c2f64799a25612d23cac5b306451e4e3c385fa8f1f19dc2fd47878e2602b23c1c825102a3eda3bac5df04511db64ea81db12f51d8e2f190a887e717141f940158b2e00523a8c60320851d1602e908c8e83199c3a047438d863c1a39cc1f120651cde36f90408e6b16b482e420583e20812101c1f104050f661e083d8843b07cc10e421783e6085a10cc1f304310fc61e183f081d7103c075471f8f361d422e7c7df0b9d1c763ef87dc8e031f7c3dc46fd8f321cda37dc7d70f5d1bce40387b68d6320343c1459f902e167a2b9c8170ae51a4640b87b48bd3208c2f4464b90461e1a308c8110e71005e40780168aeb1f9c2ba45058fa21412306c7d30a0917a63e685048b9f1f54282459f8f9e14121abc79506ad15ce3c98356802f1c7400b44ff80d215ca265c4eb21a513160de90d4896b01bc8ac42f987960be2108c1f5042108062d1820082bb1b7c0ae44a5879240e2251c3a91fa110fe1e4902487eb0f2481b4137839604da1f5c6e10d2108a60fb8228879b0f3421f420f83ea083a105c1f5041508360fa820c844b07dc11243e587920f921f3c3c907d50f8e371860c87af1b7c37e43d58dbe1bea15fc1fb057d08260fa820887a71b7c380434d87123ec2191c3c907cd0a0e1e483e284cb01fc191401180fe455a004c3c92041001e2a28fc6800b09940028e7b000e01bc73581f700d2373c076801100e6315c62c80091cea0c54112828304fa403c1bb834f07160d42004c00900210b667e180a285af11c42674265802203b40d880091ce90016008800509823a0a002c0110e6a0012008c0ed05b201d4724801100da39ec2f29015000a) (ReplayFast.packedGroup 6 0x226c62f8bdb1801165e17c87b487ff16f42f285d918a631740318597081a0ffa1f7c3ef011930060e68a7f04de040c5f647f798020d7c1b8826111362bbc62f8bdb0cce08043ae87f70ef245043a081cd230a040c5f95185913601540e68103039e2fa2600c35f06e2098444d8aef18be2f6c600517b80be061c8c24c0186be0dc413081cd180229fa8a0c26f02160a9a62fcbdb18bd404e025901298bf2f7c290850f18be309402a901388c233447f6c4431511317e0e78bde95df226c0298aef17be073c6124b078bb208a2577c50f0a4207340e5902708c20d7c1b8826117a60934661844315de193c5834c0184de040c5df4bdb98023fb45ed4c018492093462f4bff97fe09bc1358c8697ff148428b850f0a3a2fbc1368c00913b0734081489b992a2ffc1af837104c2072c0e6889b0496093444e8bc499cf07340818ff304ce04148094c83a116023244dcbff06be0dc413085210a1e320c2308ccf1135227610681f50afa00b244dc1cb039a226c44e802c999f464c5e9487390e221cc0164c8386be0dc413081cb039a0f24438802c97ff0d7c1b88261039607345ed8bff005a07d462f824910e12ffe1af837104c245ec6418bdb039a0f241e58ccf19ce00f42e8806f2282317c12485a720a62ffc3ac51418afa08325ffc65d044e08648a08bfea2f7072c0e681f7005a33f42878521079211848cf917a9d133a2439c519f8a1e14841e48461049622745e983c9232545ee2be83c922f6093444e91938886330a8bdc20d17893fb61258bc48e6f04147f946298a860e4c39b46218c4218a42c94f978b6616c42544b678dc618242914b6383f207dc1444b618a9614b42cf4b5f88e213b42554b3384760a3a351c52923d51a7e34f86a30b252b4e11880e915a52c062c185770d5d2b4e14a83a30c9e3e9a4f0c5ef13330fe4215497383ba23ca3ebcf251af2101c79e42378fae08dc4b946ff8c0a0f3223fc535221647c2169c3a51f2d08de3eb8a07046e45ea148cfed05a50a3614883650519112e29491930dfd08de3eb8a07046e076c58091bf0a4a14f45af853f16ce14ec5b1861d01920e144cc881310362074379872903a22d842a884390bd211fc22549998a720e140ed86eb13323fc48e48b329333076c27c915716c51f5e503899913c21f5c8cf8ad296fb1a6434d8b7ca33f1c4c5bd49d98a7e27628c7c64304260ea4145516b8d3a0b3a7ffc477026d3e9602380a69f470e3c38890f29f430e3c7ff4b51871e2c6e38883ba961f14942b049e19332281c11b89e1150d2abe03d822493c327845a890f3228e2abc58d839d07422c3a557c77110522aba58dd1471636451c54b8acd052e08c4077827896a31f5c5a88711104a20547db8ad496a33e841a385531f3e44b45a84fa193c2426c557cb1b154b0e947d049e193c20e3c1ac835b15aa3edc1d2855310263e54896870723fa2aba4f0c38b071e1f5c198834707662b545528aaf0a721a64158919f02862b3c4efc4f90acd277638a80ac8ee70e847d1446b84f21dcc23549db87523f3a38fc385224e1a7438f881f23e127663888ffe938f14d437649b985ce1aaa416c6bb056220b438342cb84860b2a4d5c31500fe40324ccc9b9140e08dc4ee81d7133226ac4f08fb710263e547cf89d893570e941c78711228e276458d89ab1fc608c414b80ef1f4926e650389b903ae277a4dcca070aa6277438985670f0e136c19892030a7e14ec4dc8343138e075c4f0918f13b526e64dc81570c82075c4f0916b13b5480e50389dd0e2647a2405c80b0699453e36d914f0e0d48063858f979f2e07528ffc5b5041527760eb89dc938f075c4e349b983ae26e21abc78b06ad47f635a817b065147ee8f88fe103a147e638780aca3ef149c26e8558a3eb0d2405651f382023e0a8f8c61d0a6a1bba8f7cf951fc547b629a86fe859b0d5412182cca3d710e422451e98aaa15928f3c21f1b8918ae31586230b25479604d8124a3c71a4c1a651e187321c1a62cc3a718b108de11b8a06a3bf152c89651dd8d761b6a7edcfdb22ad46561ca9194a3b714f42b051d781a2475a7cfc551074a3e7a8ecc6470e11475e066802c8a27144c22f51d58ea607528e2c6b52389474e2d991aaa3a3204c7ca91cf8aa644b2890c5310db6448437551cd8a32117a88bd1170889472e21c8444a3934724349869716c6054428884aca39314ec29f8b630d2e2d9a8cfc383233d465629f9194a38f16dc19146d98d761c1c8a786d8a38b05ec2694237846e076c55e51c388e604da8e0c21f01ee0a228dfc4f321a146563869194a37b1c342b351bb90263fc28dcc55101de07528dbc25b236b16d4107519f859e1ac440c86eaa3370e348a34b7f88e2134211bc7d7233608dc5bdc4f30acd2cf629f8b3b8aaa13cc2b1493589b6159a11bc553074a466c388871316f60d1c1a48b3d046e1c2438386450d762d4211bc825102a154c388871323362dec1a38349167a0e340ec8ad5071214e47df86ed126a183c30b8b3b01aa3f2c1308121024a08dc5a9c09502052cf65bf8b53167a3f5c8964b7b8e261c442a9838d233e2dfc1da8363074e2d4c8968825102a0d347df86930d2e2cf4179815116f5467e2518553074a467c58d8708a35f3f3c0a8836305e5467e388919f15a9468621c846aa33f209440a919f071214e4376860f1ce9)))) (q (q (q (ReplayFast.packedGroup 6 0x19d42ed901680773254005837103960d7c0e6813b00762e3c5d185b3204e096c5cc90511762180c3678bb5177a1bc433a86388077325426d800b06e2072c1af81cd0daa1b3c36482e7204e096c0d0803b17c232dc63390db20a2018402e8d251912301418b8d9683432f9463590db20a2018402e8d27191a0804603403b839a072c81383c90076062c5f38c6f21b641440308790807707340e59027094e132465e8be718de068401d90808993129c34281cd0396409c2d9835f06da1bc435582ef0992198c33a873d0e821fdc0d0c1cb030606540d08c09063206023fbd0d517a51d062df90ef0fe217b42ce80048e7b2f7c6318c252102068401d44c98b660f240e581cd0c7218f42c68fba85cf143c28e8ca319a6336c1738cd68277136c00583cf0daa1b3c364813b0a1e14745cf8bb5177a2ee4173c5b103161a1437889b9095504ee0058c950d921b3c36a84db006e132409d879d1ffa197482a87eb1d0a0b9c3cd86630e821cf43fb889b19dd1cf639e85dd0bc2349a3a0c06104320a7404642e7992a002c36a84c902763ff43f58e850d921b3c1e784db0a1e14742de85c30b8a1d042548f970956226c39e82e71a4e34a465986850de226e244dc5170a3a33c463b86850ec51d0600589ab0e821cf4173c6751a5e133417344c9806e1b24367859b0e5e43bc7fe87f10f563a1423c89ab113616f42e185c50e820f2c26486751a5e1e4469644c9806e166c3d584790e820f2c264489ba1de1fc474280370b361cbc7fe87ab08f226ac39690550f361fdc331889b0e8126ae6938d290316349244dc5dd0c060f2c87787f11d0a1cb432e872f1ffa166c2648061213208623fbc06322a51cf60e6873d191a349c5f290d907d2301a39ec4cd202e2f7c39e8c3c85cf310c39e8be6827700dc2cd80eb0f56444c23c82e702762f32173c2e7022a435404681830fee0184644918b181d1fde3fb82e797822f841738157030606b4047805f17851fde08a90d5011a060c0ca80630fee26ac0ab82e718811fde60c909d1811132601b915f20ae1eac22084790992405c69244c98b621e4469384c91a5d1e462d88685031634a4647877b8c0642423a0ccf119e6062c677473d832a435239dc3170d81165e103825a8b1f072c0e6858f1b5d0ffe0e581cd230507f62c0863e8277069486a40cb8b5217e2005cc95001633f2007c05f030e0222005c35f06e2098444d800b174e2f4c0258047001e073c60b400f8a1e148402584610b2d002e5e9800b022a0934042889b005e0d7c1b882610a42143c22f800f199e33e402b866b000a07c484087590eba1d7c3bc90ef054e099c44e811f17ee017439d8fc6801f1484287845f022a0934042835f06e20984007403b8ebe43bc86a400f824a247a005c115049a003c44d802f06be0dc413085210a1e0db41ff81fd03e2168c01d87590ebe43bc3a0845f00160f0c03190df0112101c6618d0500aa0bdc60d82c915ea030c09d801680171484287845f0e82168c01d875f21de1d640f885d3022a0934042802f06be0dc4130800b0802032c044873b023e434c3bd867719e51cee017891f106a333c0618055002e04ec60d40cb80ba1cf2005c5a300761d7c877875d0e76045412690df07d2002c0658ccf17ee337420c90d28ef7143c1af83d30b4600ec3af901f049a00bc1b8826119de1dec290850f0e6a118465f844307b21a5c584477b99de07f41af850f06da14746708411197e015417b8c19095a0b242438af88e83168c01d875d0e760454126802f0e82032c00590df080216ac3ea8d0c8eef33742058cf48e83168c0178ccf00aa1d04200841921be018c66e47418882168c01d875f21de0fd424e8c1b19ea068486a8fc708161cf65fb90d319b91846842808c87ff0014126835f06e2098429081cb0a1e07348138461199e2a22100c1cd21b1003e1b883670fee0a3c133889b06be09840e6800f0c2200bc1ff866704022e3c0258049179e2f6c5e285a1054e414c39bd01d0eed0806333824d054e1ddc39e901d0e82080439b805700962e6239bcba30092313a1ffc5210a1e2f7c5d8824d2025003e1b883670fee0a2c1478267113600bc0078bdb07fe168c829875d0ef21cdc15386671a011cde1b883670e6e0a3a007c37106ce1fdc145828f11360d7c13085210396143c0e6902708c2003c308c10501f5003e02981cd0396409c133802f001e184433387911802093415387770ef61cf487787410112305c0c18187033e30c46518c2b862a4382600cbcf080e30aa3c8c667039a072c813808d0e5e1cc47fe8779180118465ef8cd10b2f09347f6400f839a072c813800b0b2e003c048872f0e623ff4308877918962f7c3c88cd09897199c600c2a7049a2f3c2d08ccf20ad003e02f8063039a072c81381831802003c0c08c4b062a30640cf8ca69897017c007909d189613040cf81a9183d003e33386011786003c6184c4b8cce18045e68ca3001f0934221800e9803017c0318c2519d630f40cf909d1965165e0318401185630042cb8cea985710042cb8bd09803199c12682a70eee1cf43a08cbf0b2f179417c43ff805e148428b850f0a3a2f6c5e28c63022a199c1ff82a70eee1dec39e90ef0e82313c02a8c0b15de4354044840100c6165a577c1cb0306067c0c38c4b18560c540c047f795de1fdc1af837104c2) (ReplayFast.packedGroup 6 0x2fcc6478bec98e331c464a4c8f88ae096406f4c7198e2196c6478d00994708dc22b842e991f018467e81cd0cd2105c1f986150ed6166c12090ef011a00bc06f8c8d88ae330a638c65b19fa31c463b8c870cd21d046338c4497a3002c1b8836700f60a2c0428bd08cb7196c66e8cf9191a00c45e94c8d8016170c206805b171e41e25e1c59b20ad244e30186750cb120ee046872d20aa20ea1f4c46520f902c648082971225005e5fb8c3517a631ec1f48031016209ac00b43e981220fa45e1465b801601f45c78085023e243c1b3800b00fa0dc4041828919fa180c2ee865b023e2efa644cc7b04d62fda173c2e718e1319e0278c66913716a444d4bc580aa2f125e1c18d178531fe6728407199531be0bd81c298d706ac0514c678b6a09641064c5f8236002a625c1d711ed310e00c804500153106852904c9763072c0e68bb08b17072c0e6858b0b1a00b261ec7dd09b130c60d88c2b1c9130be842907e802f005c3964c2586e20d7c0e680db01ba013c12e4c1f839607340fb808300591ade2d38043210e414a2b8c5210a1e073406e80d900a2116210bc2e30959005e0f986b70cba086410b80f10ae2059400b4c1387fe40524e8cc1314ae075c4e84c1383ca076c4bb4c078032040a602cbdb049e3122600c1dd14a92fee5628beb83b6283a5f3c1d711f52f9664a8d01082e31ea5efc539234d2f4609280fe979f2b3454b80ef140d2f260ed8908978b072c8994bbf971e23ac5df86750a2e143c2b2490f91d60dc41b3828f121e240c0778bf6977f07744884bbda1021cde39b82a68c2b09b430a8416977303dc32d4bad864a0bfc5494b9d82c22eb25c7c00b171e2f2c0898109173a01c45f84b8f8232045c0888b8f00e22efa41cc83103b620e25dac1d711a92e8e5da8ba3080a103c6704bb5997e332c2048cc697472e8c6724bb18afa15fc0164ba5833a12144c64ba3880634425cfc04702b52c260a18202921b21640ee8890913719e42fa487f83ae2102439c90d01922402421c8410fef075c42b47a386e20d9c44d473d814200ee42c81d71085002e01d800b03960d9c0e6873d03ea16d4024802d041e21640eb81db10863f3c43f473d97a600ec64a837103960d7c0e6825b000a09244398047039e306a01dcc9506e20d9c0e687a3174e33743fb8b091a0200ec1458c7b020609b408f8bf708ca24b201dc03b19f21764584837106ce08a439e828e9733354c89b8d089613002c01d881119f126e62d48673208926ae619818718311e8e01d8cf900161e8c33c8d0c8f471e8c2f2880f0015242e12d863c913b307c0d48c12838b05ec0e247a3974e2f4c44e87a31215086e030821b082d242e64a87f7113a002c408803118f60184046872d0cba105c680489d807633e2173cbc9190e31dc1738bee91370a2c44e4835806200dc5e747918bb217d23bacb0503ba28622f9c3af19790fbe2d485f30c7507c601a8031178905865d28405174500ee5d3835f06e207340e5803b0ada409c12d83ef0802325420a840d0fee33d45e990f7000a33740f882492102434c3ac875f023e2fdc26090ef106a23b4058805d186a05847e343ef8076072c0e683ef204e15b65d3841319850fbe01d8c95174e072c0e68415082610343fb8cc319ea2f4c87b8d01000a33741e48669049242043ae875f0ef243bc153826d18f607dc260802d186a01540d0c00f183504a6397808880772f4c2f381cb039a0684813803b085e08da01dc5210a1e07340e581a1204e116c00585b5174e00c464a87f7025200ec1e583ef0c0618dc67a889b0e5e3ff44d58cc31a1a1fcc3788d0487df325401d8ba70fee06840e681cb204e33d46808cc30cd22c220d0cc95174e1fdc01d81a10eea001484090510ada1d7c877889b1a01068603190db000904a664a8ba70076002c33187f7034204a41f787750e8200123bac5210a2e143c28e87b521b64144030805d19d631dc3ba8bf48adf32fc3a08c4e87df1fdc0e581cd204e330c0188cdd0b86018c1f74129807604a467a456da1b64144030805d1a2a31fc1008bfa8253002c64a803b174e06843fb86630f2200142f3800b192a2e9c01d81a1137219fc33187f7079600c429081cb0a1e07340fa9027005a116c0298b0919a2305c2df8b990bda15b42b7859919a61304618818700be003c094872f0e42242c06189889217002c37881cd0396409c64a8ba70fee12fc66b86cb19460b94320812509f6242a5ccc0310fe243bc5cc4b09879600c458487f121de26ac5ccc00f098230d2584ce850f36170425f8d269373198c3fb8791079600c40e581cd0c0619d42ee889b0e5e43bc7fe87f118de07d42da90271356164c66d879b0fe6170468286851a1126ae0e581cd03ea00b40298c1a913700c41f4808d00c2017c2608c2f04022faa3c8c2492102436c3ae805d00be1de41538267098222745f541a18fee198c5eb879111362f142ce8035135643bc3f885ed0b8212fc0d049ab811a017c4d5489b8f220f2c0e581cd03ea16d4813802d179e00bc0298bc11136003c4d5c4c11785226e39790ef1ffa1fc43f98e850f362f845ef85c10b8a180c5f28bc90d0a42423c8c1cb039a2f443c885c300c6409c5e7803707df0fbc3cd47f7822a2f4a3c8cbc517a21d06031905c8e7b04947f944c980de0fca173c0b1021603ce23280f28277)) (q (ReplayFast.packedGroup 6 0x110406c82411986166c00280f9808603e2173c11b0142025c5d8858f0b160ffc1738c950cd23404079803b21210b9e0e581cd112a224c016411f80062e9c173811f19fa002c5c7809700e22efc487411f99fa0dc41b38045002e046c04b8289023e0d066448c9485cf33f40e581cd03ee0aac03a800b008a005c39e802c8557000c5d34091800602442148ba6840316a43c84091812217ea0f8ccfd039a036412c80051986068431d87588343010c2d39052812302442ea85d919fa19cc00181a1174e145c28e807309b1068664a87a306e20d9c145800b174e2ffc022811f8396073443a8877005902460658cfc802f073406c863101b5000e67e81cb039a02140018091002e1004100811f03ee17640d083410792187c0168b8f00f607c20d0c4010bed047e67e8003002e10044dc801704021ddc63d8c951a0209b467e8017040234041b883670516100400180850682187c045800b171e016c155811f00f22f943b590ef034200c40198bc08343068461a42ab81fe24b45fb846519b907c608f890e802f07c400b8cdc81e70dc41b39048802f005c048800319fa0f2c60f917d094e0aac7f9810505ce330c1e58c1f039a072c01681f501e600dc046872f1ffa339c2b590570882037c12086b7000903ce0798c7485cf018463d42ab8796024460f82ab00c201745f742ab86ce0f2c0488c1f06e20a2464a84a70b16005c0018cfd22fa175c8b282e681e7073462282ab01e61ada253c017000633f48be83cb0122307c64a837106ce016c03e828905ce175c86442e78ade330c5f2803719050aae6228c75006a18448174017812232540f8800b171e016c0138cdd183e020403e801683e3024400181cb055600c401982e7106a07c45e0808b20722f5c5e684a702b60bb427f44a780060b9c155803100662f0441a808b17ae07c481c8bcd094e13fe3698be085cf0aac01a800518ce33f2155c56d0556018c64a82e70b9215bc046872d20aa2fdc27f8d008b9301ec76e810500c6023439690551a0217248a942e780c60dc41b3828b05ce17cc07f810520f117ce5fb865118f515b600185d30cb50fa60138f7c855733f4001881100c62e3c046872d0cba325467e80030b522f4415585d907d217242fa86791a510fa683e8d0108ca2fda173c5c90ba2321a155c3ed05ce2ffc87240f9a0ae3fe482940f3888203ca048cc950032000c1b8836707d2176439180f919fa000c10083e90ada00640e68ff30206041413387450cf2198c0178cf300c6024404685f305561cc2048c0630032002c026802f00220244396905517310246046809100c626aa3a2c5d9101e33f2391c00307d2176432dd13d19f90fa632d820119fa000c40880190016014463a8c77080e00bc64387a30b922fbc08783e88cb7080467e80030ada2044109802f00321e8c5fb865180c2084c087808d0e5a18ee32e8be48adb006400580510683330c2038cdc8403000c2eb8cfd113634320a0c143027e236207cc28f0451000e0428cfd0cb6000c200861f0ada33e2076c1f5009e00b2001ccf90cb6021467e81cd000600bc01b803501d9000e001865b01f2050410083cb183e0144661414180b6020c0a040f9800603e41a0805b028301f464a814118f50d0607c820198f6018464a85c519ce05065fb810f19061d1207cc0030796196c0418c1f009a05040828201021e03e47f98be8840304140418ff3021a2fc207cc201020a0f2c60f804f0106166c68086510b7e19a43f587f10f5e407487780f9011e3fcc1a042018106080464a856f821e2fda0a0c65b00060f2c60f804d1836000c1e58c1f0cb60134027859b0282020c0428cfd0c761cbc7fe901d0ade1eac3918201000a42a439c47238796307c027859b0e462c2462447239d0a3402328cd011d0a325231dc19901210d0602e8bf6828300643f587f11ffa407487787ab011a024402f818301f2302461584c1113903e657781410405000e32d808519fa000c64a80f9005e00dc01a80331946073406f8259189e302c2d9861f07ce127c21940ed991a037c12c80ec81f3021467e81cd01f218ec08280db01b215bc12082590f4a0d04076463b907633722b7c4410ca103e667e8603003218ec2b7844101a603e47fe86519786323231dc04f0032148428b850f0a3a090406880f9203a1ce43da8119107503e607c872f0ca103e60e6806300c2017463b8bf5050a03e22b7c04f009a014406e81050ade1cbc046809100c6018402f8183197e30646298c771866166c3ad8c2b194d15be67e901d0e46305c2b78c4f0cc61674101863b059216c46694723a03a3ff467e859b0f5611e441d8c1918a61fcc1018cef058205042d880910d5e18ec87786850cc61fc467885c10f350d0639187388007196c0018c95020a33741a08d0097db00647f943418b8633f43348341191a427c06e802f00a2013c1208c4f0b3a3a221a0c5c300c60d0474240038cb6072c63881f7192a000c41d8ceb0b7e19a45f68e850b361fac3f88ffd21de1eac046809108f2016c02f81831866060418a8ca7033e44e460c4bed99fa072c0e68cbf079201440168c6300b6416a41dc063107503ce12080de800707dc67e81cb039a00bc0018037006a2fcc63180f317da01ec01683c91985318e29085170a1e14740e687b5191e32fa5f9c1cd19a2323c6314bed839a) (ReplayFast.packedGroup 6 0x3fb6011801902b53f862e391ff219e11724d0ca1f03ae26827eac6511fb219ca7e3cfd90dd93eee1588d249cf30ddc1868288968716e4355468996861a245a44b438d322d0a18fc31f1cf13eae8278d35022e356a7becda70226359216cc07105b13c3600d801901f53c2e02480a29cf304c4737c68d057d39b61c08533224934a669491ba9cd707a40ec8a5a9c93153c322916e9b5f47448bf4d9783b2283a6afc1d9145d34be1a380ac9a5b05e403881c688c301fc8074211a22a47fc867821121f211825a1c69716851ba630c86e89a530e0c0b54d279aba357c2048d588d1717843454d2584620dfc2b94d158a6a3fc2374c6990dd11bae15883330dd5344609c82ce9a133fbc30190aa884b0e542124b8d88e23412347c39506ed1a2634d8b8c857b1a2435542738d1e11dc15f416f8dc20af41bb416b856209ca006c16f001a05aa682c4ef09592cae2bc86608e97050c3a54aef95de2cac680c64516452bbe3238aee99fb011406d4cf985720ca267ac38d077509ce35d827299e7050c34d82ce99e3175c2c94cef843e0a223dac7b5103533ae15c837699cf08d47e58ce584ba013c2fb4ce18092083a66dc8131f7d335e2d585f50b061aaa669c5af04bd33467ea8754999f050c8b547458bb21d12665c6b509a5331e2bb86aa998714e465fd167239d32f602b8e78996f16ac355474b8e960b3a659c26104ba329e0278fbc99472fa438d4c95809e01341774c8f875213fa646c3991fc532267ca91e0990f00640aa428f851e0a2c03d8edc99070e4c352854307a511862a084610a3212c263dc04b08b93116622804905dd31de200863a98eb16ac35485830be931c61c5909a98c70fe42194c5f8b5e16ac17a47c980ea1f22629c5b10c71313e0fc81f70515312675d8e6d049e366a622c2ef17e60832621c6e322c530d62d485f51867160431c4c2b97c20a3260fcc1700fe0a2239ec6e10e793066026804f05e9305e14782891827177c8ba4c0b9ab6374c0838d9c98131a142fe86a889db11c425884ad09da187a5ffc4770a452fde5f990bd05dd2fd67c9871897e70bbc2dc82f288d70e8c074864f0a9e10e42354bf185e216d43cd4bef808e05525f4c5450c5a0f4a1cdc079030109ce1cd8f950c9609cc3994be58a662f9213cc3a30c8e09e25f2c13f09c6124a5f0c5e30d812f5e28d850d095526e65d380451371182e2a7860a97a701c403a828897a305dc8f347a38f462b125e7c39b1f552f361f3906300a2096a584c5d516121b025e1c39f23dd2f062028d70977f0acc1924ba7808a028a5ccc6a905e10bf6039818084e30bf41384b8b8baa1b02584c57b0be92bbe3278b8a84e30e6c18082711cdd03f603880fc95a701d44ea49d9851e0a242ef89c780ea45d24dcc02101b51bae0b1830a86fb0df4375427384e61c124d5c34518dd269e318825e82bb18b40ae49138a9e45b2487c07100f20702486c4431dd9144e2838512913b1b8c11c8376912b01c405348778392070c03980a684e70d5413983089077072c15a8fb2906f13d40e348358d2e138c89047f39fc20d323f3c6a905e51ed606386f323d51cb62a0872c8f470cfc4c7479f86d60d7417843eb856e0faa3cdc2f105e6014c1064791856a00b23bbc28b0e8a0a3a290c50f0a4215c422f476b80a210d23adcfcd134e0dda3a2c07b22e91cf615b837684c7098c17b472387221c8a398c05107cd1cbe03a82248e5b0f6c22c472384ba0b5616a83768db30b8c12f46b78a321162339c617138d098e1b582628ca7194c32a85928cb70e7c36c42cd86fe0b32328c3a323b107c62a78ad2801f00cc007416183e20582113c067044d15b62a9856c8c77010c81746278bb6244a308c06f21c917de2d7820e8be701b489b45c99e1a1b0c36586c91e150b9e2db82e68b8f015c735458f871e27622c5c4270fcd084602b82108adf002430f825a8adb0e94383456b86ca0d6412e44ff8e1e4012253c28b051e02cc8ce445386fa4562212c63502b90fce22684530a450d06030879e85cf015441b42ab8086169c3d540ed8396073407642198b62171a0f8c40d082632fa0b3d1352029047e0b3821881f301e408140f383b62db200bc59b081e0fca001c003002e2e9a01cc07118bd005e67e8039002e03e42008c4300160ffc30f901519ba330c2018cf4802f005c01c85170a1e03cc2b082371886072c0e680a110862434016401781f2002c6218cfd094e005c200909f08ae073406c82410882330c058800481f300e4079c5170a3a03ca00bc0390a2e147400b80f30015005e62180390a2e147400b83ff01e701dc03984d0802f33f4621861f002e029a058c5a701f1005e621909f19fa073406c86270482005c02d807500e203cc0f84039855600e403b841f1886304a048c0d50c6d00e60018ba7012202c467e80390016187c11b8cdd080a330a01cccdd00e22fdc0588091192a0d9c03a837100e20a24039805b179e0f0c67e8405198631ec61a85b320d6187c0f987a1093e2f4c3b28039183502460488cf88163024408f82ab084a310c67c8cfd06e20d9c05882e7094e002c03a807105120d02253c1cd094d0b9e04b82e700150d0667e81cd0682129e12c80d88683002c5c780710682240a058c37106ce129c0058b8f192a425404b807500e202c41448902894f100417381cd01b6))) (q (q (ReplayFast.packedGroup 6 0x340a1fec33105fe0c944838a0301ce2aca10bc36106de085c0de81b9194a43f4179421780b61004286851b198234ac82583bd042d0b7e1b4837305122ff464e8c81187209ac16f834903a6409a16fcc3919020da41b78bad195d020e024805b080202a416f83c90afa1614107840106c20dbc26b9193010643ac67d42df88020124054836106de0b7c2de857519790b7e2008049014e0b7c01480a900b60d841b781f509ae08b40de83fd23ae2fdc10443fd80921004054805b0a3e0dcc05382df09ae06f411690ed2326041437186e106c20da428686df06de07d405f845b01ea0ff45578c4517e6090413085930c6e198c67d8c9718fa462c2e986151a050b7e024840106de146c0fa802d05be16f62008049014e016c1b9836109ae171c00491890bf633dc66f840919f5135e6628cf70806337a1fec37306c2082410785b504c10b7e876822d026d016e200805b07fa2ea416f804900ee02a426b8973037a12fc4a644d788020ff45d4804900ee02a468b83cb0dc6147c1ba83610a2a14341b7851b03ea16ec65e84d70d1605442ba84ad077a380a2bad0fd01050b7e024807701520b7c68b8ccd0b8e16ec65e84d70012054406a8bd887fb474402d841507fa460c2ba86cb0d8646145a18d068aeb14541e581f50a1a1b8c28f83750b761a2c68543fd99920ff425f8cd887fb1b2c3618ca51686335202dc3cb0dc61b840fa805b0b260ff48e8841300b610042078ba903ea1b8437183cb0b2616f43988049015233dc876822d037a31f461b8c1d0f1a32aa10ec66900ce1852041c22d037a0bca02dd1d1081e104c20085b90b6a15dc2cd83c105f23ec402d8081010601dc5cb8b9b17562ebc5db8b910b8a308c5d9860104ea07cc25f8bba83e707cc34183070aea1ae410e51d984de2bca8e8ccfb1a2f07d42d78cf09973345c65c86cf19591cc637186e107961cc23d0cc970f42105c6818cdf21a62fe25a1c6e10dbe0b945a14c238dc60dcc1b485dd21a60a243304bd99846073c5ec42d38aa60b4a678c6e30dc20f2c6784d178daa1b4468b51c98dc21b7c35451bb8da2341a8cfc5bb0dc21b7c8cf51858dbe1b0c8c28cb9093a40ba6c1cd832095469e2219056a33f1274354519d86c20da436f905b876a1c5a5c5c6e1171525ce4b98cf69a5732b42048ca89a3312843544cbb9a3232ec3688d2a9a331b2c68c4973881e33124a6ccd90d96329247dc9731cd623ec0ed894c8edb416c3b6917d83ae079452d465fa2fa197a8c9ccdf080a3312671cd0b0d9632aa32fc65f19593306660840508123322660cce3081e33028c5cc7d00de337a8c2c6cb0d9232b28c1c6e30dc207d41e485bb0b25005600a86d11a4545f636a86c9197534663618cb88cbf1b2c68c42278ba2089c32f81a09ff70e3c7fd50538496414a6ccc24b1b31255e8be89650c3a255a8bec61b0c32256208fc5c5023d329e1728ca6a25301cc0239128a2df0db41b38324890f121c553516d80e20292102c043040945ae7ec91e09ab319144f84d579aae100c6ac51658aaa2dfa643c023190d458e30d8a909ff71c441eb4f998a7613ac7cc4f978a7215647fd834c8ff73e5c31b86e30ff5457e1a489dca2830acc1a291a48d430e3462c415d871e1c3c0ae46338c661a841e9513d8aae1c6c2125139874a0752489c3a3122544ce1b880030c1e0d7c13050f5806a0012627c55321e9129e62784a6905b0e7c416416f839605ba892c1dd03ce259a88ad11501bd43561e581f721a9448617887b705dd44560148154a2270d641944207840e016287bc0210032037a746c1471d193cc62d68f30a08b16dc1f34d83893a0bca69acc0b021e042c69a40d98042006406c47318bca164a1f1c4570e61099613284ce847f08fc1f1405780ae0f926b9d0451be535b678e8d6d1ae6360a843d087096143be1c983d2825f04bc0aa50db83ea436a872c4fb0865306660c90a09b7338c40e78db88feb11cc3fa50df88263c8a84fc26d213d3cc602891aa9e3b3c7479884071e91436e0fc825c9ae710146b94f1d881a104c78e50d9a0961172746c4771d1941de0f59076a1ab17943104aaf955e275481250c9849609246dd44a580120a0c25285b705e91e6e3cd85830d5142f62d585af05e142a60af84d0a13f172c18e50998b5a46aa131d06305e1015e02b8262a12b07742ab856903ce234234fc3930d3e0f4a843c00905e9421664a80dea0ff034c01647f5856a1fd283ec57f0b1a18fa746c2b51d1907f62bb81fca0f316cc33d4eff83da41e2486c90d1dfd41e60ee8a04a0bb3cec7a8840d1aed30060f68c00a0b707740f681e712e141462d982828e6316cc398504f86c60d6417b4ff5856a0bda02cc14d00b125ee0db81b112f525464a5869712a10b7e03b8ff485ab0b7c16a501383820b8c0e3498393060cdc4c242638722014402a826291df23bc809500586d60d7417b4bbf80f201ec5df497383d607b44b94903920640123c8cfcd0f220dda826c077024541160878d76a0272864514829511e5401654a90131509240e8028902a05f160c2bb86a8973307d40fd8b98a04f23ac502829913fd2e662c8857f173123be4778a15053223b2477c293053e23ba738cd9f049e39c2809c29512113fce26e8a648fcf2fcc3f349039fe6240a802c29f053229fa23fc61d070e11fa7f9c2931201) (ReplayFast.packedGroup 6 0x2f661e591de97af0d0c8124bc19dc247da5ddc6991f2d2ede12782491da52ece0008c5b18a2120c6344baf800200141258c96959f0dcc5674bad868e1e1a5d5c0d508b52e7629e91e897370d1c2514b979a320bba1dbc38b076d2e461e88f389687166c0218fd095af0e1c56acfc715492b46060812090b3077442c4acb82c22b2a337c2a30cdd2b3e000825c959731fc5ce4abf80020dcc1b0825c956710346b54aaf8142048a432c55922c21f6a258c5410961212621c910a87ab0e5431783d48db31b6473a483f8e2a0eea1dbc343076d20e67eb856c906302840e447e985660d0c2bec3a70649101e203823687973b842ac43c98fd20f2c1e4857d085a159c389883103b220fc0508838907f076c0eb88489063219441881e5014220fa4a6c109021a34da2c2cd3b0226364a2bec94d0afa16142fa4aa18aaa133a3f4c7e9046d25363f483cb079210ac11b48898aaa13423f6c3a920e10f6622083d88fd3253420087ed0fd222224a6c7ed081e100c20085850afa0f2c2fc8f3c91cb073c715483183d2076c41848998b46414a444c3cb07923c6c2048f248343092c0d048858496089a3f6c3cb1e7610042c2857d0bf20f243f648818492370a3f6cf23080a3d423f4c5850afa17e23d7cec7080e3b2a3d3cf1d081610542088f1e8f4b100c2048d6e8f1b103c6ba476b88262f023a7cf9512251cee29c911717bd1bf6402866c8d2b1a5c7cb468b87160eea341c0450ed5184e6db800504923b3a2f9ca690623076c5b740138622004a2f1caa7027e26022efc07502e1041e08380888b8f3e4c3b645bd8b621bc470045a583b607944b345998bd628422bac4ab238e12b2264c4c903a637d46f984091bd9132672f8e5708123972244c53b0ac10dd677f8bfa855b180c855863685532ba42f58ad0833f010c3d540278a7e3fea000c02719ee00048c18cbd055232ac1728d070d9e1b140cf42a98d9a1b540cfcd0b0baa33ea013c027033e33ea013c027000232f41b0836f0846022c6c1419f804e32ac8dd919f0001009e0009183197a0b9401385e320e600048c180270bb233ea013c001004e067c67d8423046d067e0cf80011a1632f417286c31a0d067e0008cbd05ca00048c185db0baa17840138c9719be341c63e8cfb1a061664264411f9a261b54658410f8a2a146c0cf408f837a02a2046c07318d5018e030811e8003000466f8d1719f6018c0008cdf1a2e33ec1e586e30a3e0dd428a850d03ea16e43458b4319c5018e68380538d861b3c68584bf19ed00f6371837306d2195c08085df0511005608d8ba68003331400a85af007a16840008041027215d401381f500a6472423c8bd70f562d0c3ce87a51956415437e80631752012421490ed0fba30dc2f98d0a80c7018c047405382721b8c370850d0dbe146c2588d070e9e12243418ae71112185c2c985ef15c9005601e8001027215d4013850d0dbe146c00a85b9096233ec2e18d0709122b9c56b86170f5d005667d85c3007a000401386e10dbe325c3358014807b00042ba80270dc61b8436f8cff0b6a18dc33185bd19f6170c00ac7af08f212243548d0680033074846851b0a1a0ab4254847900a615d401381f51a0e16940008cfb0b5e40e42fb878d19fe00f42218bd5192e00545d48063006e44fc3d286fd011a04140878c1917f100f637186e10dbe2b2c44284f70b26343c2f7871480033074846851b0a1a0ab42548575192e11e42e38cff0b86423468385a500a6009c33585ed0fd61fa43f68ffd20aa1de489f803d0f562ea45ea8001037200543d382a905c6041408d90f917f2090411b9125054e13dc0778a0e855b3074846857507da009c36f8d07055a184c5ea873b085e1a5239dd08d1a0e1b7c3c6873b19fd1e362d786e30dbe16f431b4613a11a341c2d28575004e1b8c1b986e106d21b7c0fa8c6719fe325c30985af20721d3c3c688990b2617642e98c7d0516340c1368aa08f1b1b8c3708d0f233a17bc2c9869711111d3e36f8695959e1a5c56a461387da0f0c36f8cfb085e170c3358acf11022b5456585ed0d2a184c3a742ad983a0ab464b473b88861a0e56d869715ad0ab615682e3036e055a156c575211a341c65580150da633da00ac5c7211a014c01381b9002a33ec2148236802b32ac67f836106d21b7c2e180150cd61fb43bc82a9020a0ed41d78ac9157e187415642a9814601c40398bf9055230da01ec03d234d171e8468d070dc61b7c2da863707fa32ac2de86d119f516f633c8d0e833f1754267408f833e023a26bc6e10bc61cea1fec053206d016e1368a96804f1004013805b0012135c16fcba9080e331202dc2df004e016c20085752306412c2ec85d307fa127c5d48033983a31f46818c970066066408c821a8aeb147c286845b18ce11621feccdf1752102c67b42df99f6016c0138216843b15a484a8be711c9085e5d4840d19bd009e0138cbd009217dc02d8083a32633ea013c08300b6085c8c98073004e100437186e10a2a146c0fa8cfb0b5e164c2bb8c3c842f325c041807518fa01c45fc84d70802016c04185c70b76460c004821d01560f3c1b4837300e201d4144807306de09ac61b8a9908ca340c2e982df07fa085a26bc05b19bd0876120837300e201d40398361020a46241b4837305120404200821d0a2a146c61e8cfa843b325c5fc8c7d043a)) (q (ReplayFast.packedGroup 6 0x1d8c08781e1006a043c019800103c21b7c687836106d20dbc32f8cb9023e005c82d41a19fb215b208fc7b705de378200bc663002e1b5467b40178cbe00046568c4d19222e846398ca50b3a018c2e28061002e06841338cb50c4e047a0f0c033021e0784894836906c20ed415681f319560ebc36a8c9883e700041b7836105de0da428686df0a362ab45518327054e07ca156c36100020dbc01982ef06d20ed416382ad15450b1e19b8caa83c30da41b083b506de0c940f08cab18fa0bfc61b41e18a2a14345568a0303c2158455b42ad855a07ca162d11909a10ab6370850d0dbe146c35586410b6e12aa153c6411bc212aa087ccfb0066343c00086e10dbe043c65b919d0cf20a9c0028cab058a341a153c00106e60d8412e819f1501043e01d80010dc61b841b0836f05e242f45cb82a719e2043c2c942a78b0e17e20f9c00103e6313463482c7181907ce83782c50592305202dc5a900b502c603a822c80b719e431c405383ae239a01ec859134100d65d4841519ed00ce64b80331a1e1b8c370851506d2143436f851b007a014c01a804b00b616cc30f91d30c72198c33a80b100ea177c05481bd0ac212b43558fcf217102c65ea80011a06001467d8c3d18f9016e11b8033007a00d4029837306d202c403a807118fa0a2402d8bf904d6067c578891701ce285202dc07700ea31f428a80730a36134404a837300ea0da4038828900e6012c02980010dc60d841b7913500b619842bb85db23560cbc24f82f7069d02c66878033007a00d405882ac80b70dcc1b4867b051633ec15381f30236016a156c04b0a3e14341b7851b1d1605c405480a7026e06f4156845f1832046c2648856855b143428d87b88163012c02983730dc20d8428a83690a1a146c74580a9037a158467d82ad18fa02c414482a709a63f7c62c90b8855b145428d832109a50a9e33d81f3033e340c8ec8bf881630dcc1b490d30cf60a2c058805b03e719ac67f40b1823642ea02dc05b15e609b46814035807a014c0198035016233ec10b8a86816300040cf861f000a09245ea40359a1e00cc01e80b1006a067e5d78cfe806b0fb40008cfb000a2ea401a819f0e71016e00081f300b631820f9c24b04922f720cfc7590cba067c63e81f70e6216dc22d419f80c21e82058c05300021b8c37086df0b66187c31c863f0cc619d486a8cfb000a2ea45ea8d0318fa04541368bbc80a700041b9836104b6187c567403d806633ec0f98d0f00021b8c36f8005198a010c2d3803d1a0616fc33480b100a63a145a187eb08823ff480e863f033e080c2d8847916fa341a029c001000a00f468180b1198a464c4b98413175201dc0de805321021312029c001000a169c02186e30dc21b7c3af901f00a6341c2d886a90c7e11e41ec40b18cd200040028cc500860dcc1b0824104b61ce43ae901d0ef21fac742919312e6104c5d4804500ee06f416f80a518fa041413682a6807b331400080050dc61b7c33a803d1752104c05882410c7a3424629844104ce341c31d879d0cba0d0422c40b1882619d4000800500861b8c36f80b10e7211043ac82ad0c6e197413385b10682116e68384598d86116201ec45b0dc60da436f8101007a15fc5b18fef0c6e434c1208441232602c222dc00106e6147c1b0850d0dbe116c485403d89ae00f401d804506de146c08d80b312f6029226bc07100790b7e01d804506de146c0fb85df00ea1f4c745813723ad07ce6628cff05be07cc2e085c508b3342c26b8c7c85bf00cc67d41f38a1a147c22c800106e60d8412e81f3232625cc2098ba900ee06f416f8443098b2f5425ac04501510b7e5d78a8883e7000400281a18cd61684021824b1d11016e1268bc6806700cc8838c5a8067343c371837306d200cc02d85d721a619dc824405b8bae068444d90eb192e45cc3b3837306d20a2c000836104ba3314681805b19ee10445d4405b950e07cc125805b190907ce28d850d095200046238bb304da2c720d0c4bf06de0da4260832f0bae00041b9836122e6226c87585f90eee09742ca8c97034231946238c6118da30b46288c6904da172c300806b078207ca0d0c36f06d20cbc63e81a105be0c1c68542df987e12d461d41a195262a0c1368b8a8067343c53f81a10bf6198c33b8679006613140828c7f192e340c63e806f0c2a092c67f403380020dcc1b0825d06d20a2c5d48033152e2b34543864f1716327a019c2df011600ca0d0cd0f034231aa5c5c00118ca092c6904a7f98f2000462a837306c20da42fd8c930cee19e41458ced04ba33a425ac26d049629fa0d0c5150a362e2c18c84d119be2e2c17d85d518fa12d43b2901d1136408464b8c7f198a068467f4c7f80020012635c5150a36133a62dc5150a36004426b84d8987b09b408b8bbc972f000437083610dbe0dbc2d58b97196d1d8e88386e10a2a146c3b184ce977f00ec1d5823505660fdc41d81cd226632540168bbf19dd30e61c480c923f52ef61248bbc98471dd40ed8a1e983b18f42d9845a983300ec067907e930b30644c2833b1301306619e833f1545178e09e85e297fb259c0ed89848ef700ec2da877a81db00ec076800a91233d4c6db84431e4503ce60080f314cd21660ee81e712d10f261a28fb88077216444883c909e600ea328c3cb0ca12fde1c481d097af0e9c5eb4bf38a9619425f3c3a91fd1) (q (ReplayFast.packedGroup 6 0x94e00f82a6844b007c1124217803e085a087c01f021d00b600f802c841b094c106477980d6450a3b3c9470ec7076c47a462789ea17e20fbc52b09ca152443241f587463e9a0cfc4f90911007e0cf8857003e0764419401f8c4e007c0fb838d03ea1fdc3898b7b108109e6077823104f1099689782648a8b15141e9475d8cfe180c340475b89e243423acc6f104311d3e15c8ffe8e8316ec1fe4739837a1f7a39bc89904961cda398c1cb042e44ca2d2ccbd08b9116e5fe81d70b4a281210fc3ab046a0a2410f86df072a116c10b81cb19d5116e1ca86df075608d4899902b08b51cbe5db8d9c84a70004129461589de1852377c53718711bae20587a48dd3000473d469f80c2105a2efc0c10bbd0236023808c85af13ac16b468f871a2022058c429016118ce2a28632840b169c102465f8b56380232cc55322710dce228837284eb16bc670427184ea09c2315c3ab1cf1015e82880568b8b0dfc37445918712333a16ac00105a916360f58e6a8b0f0e74375457f874e13fa1b0c47309550c0e15c81731b8907ee1ca8635230107de0fd839503ed0bc606a89a6806b00d47df41f98dbe1a3a0fac58d0afe07e40fa825b0122436a0fdc1fb033f067c43e426f89fa159a0fdc1fb0e22189a0fdc38f0776224c8bb858d0b0e19641d3859110ea21ec32386c11f1d07de31790da836b06d41a8419f83b6215a015c27504de3a52012c54b0e11007e2c8801f074e161c3608361033e0ea41cb81f7004a00ac0fd834903020bc442b855310ea210435d81631c9a09ac136920085e3215c42086bb02c6393a0fdc591003e0e9c2c386c106c2067c1ac81fb03ea0bc4177862b0b0e15fc0fb86bb1d820c0c19c8e4f108206bc75b80ad0bea1c3c2e288568c5707d400f8359033e07ec17782f10752215c43a8871052e224c8fc85c58afe1644354815110fd0d8600f83a710f5067e00f83a710f60d8400f83a910ea215c43888790aa60e1c0cf436186c2215a167c3330e661dfc1674361803e0ea41b08874859f04f4167436186c2007c1d383970c561a7c2e285910afe197a34fc57f0b2222a432fc0270e221f04357462b8c560774453462b803e0e9c1cb887b0562349443845c591423eec45643618aa6007c1d38397104a0d8445186bb0e16193c4524361803e0e9c1cb83610b8a18ac0eb88448c571e2441285530d761c2c375864f1099171600f83a70b8a20942a9801f072e44aa2e2c57f0b2222b4013871113be1aba1b0c55303ba227c1b088aa8afb0dfc41644a1892a45e21b0c37f033f08c4416401f8afa007c2bf85910dbe1aac43883610776067c38a866309421b7c31544a1802e100436f858d03ee07d46348c8b194209241258be31a4641f402d844108ae347466a85c51685067e2be8361077621c42bf857d0dbe16343898639033d007e2be8361076a007c2c3857f0bea15f41a1869e803f15f400f8f9306c21b7c2c3859103f607d4360887b0d761a7c68f82f105de2e64250865e8d3f21ec2c885870d821aec1a488411a621c4c0f3888c803f15f41b081fb03ea1a7c17882f7069215f436f83610a2a007c01583bb0e2a005c35681548d3f15f41b083bb002e145436f857f0b221aa435687148afb15f40fc81fb071e0ddc001860f0b1e189a34ac1eb1b2d19766d181cf1c3115f62be865d0d2a0e2c315857f0b2207d435588711dd2092c7494695877619762be8857112e21c40ee8619111a1c4c4494627911a077442b457d80063f341c58627076615f2313c38b06f2210c43c8627015a0d1c44b887b0a721bbc4098f952276221a329c4f10acd18fe73b8ebb049236b22bec57d015a16342bf81f703f2164443c88970d561a6474c8ebf1e2a18e433a828b1e2e09b443a457d90f20cf419a884110f605ec2be41a3834606740d281a71a85068e0d18d670336351a0d1c1a30332387231dc63b0c7e06340cc8e0c8c7f18ec6a381851a9918ee0ce81a5032235022c2c94d0b0915f60fb81fb0af918ae43c86278d32225a310c359064918563528e8e822b302c69a8d39022a363a302c6051e121b1478a46058d8e1b347bd460192ae247c49386171251177e001860f1809170626e86948b7f0e7c4b745a18f4a35a22c9c10f00ba174c21540db8042006406d451f8a760f6c3c284f70a3212aa26bc1511f311326159834505e51316298859e895b0284092422384460a32253c5ab2005116e11a900905123f2c3bd825a88b3004484e842a84af0c54397425384a6095c1bb430386060bfc74b4107813e0264016403b8166013401d405d8c061774087403180ba00c408342d78aaa0b5a1ecc53d0ac90dce30280b7079900ee01d8f9a86df00ec34f434180761e4219bc03b0eb50b7e01d84a6858f00ec31542ad8076194a153c03b2015089601d8620842f00ec8eb41ef80764242087c03b0b2500b601d802c810740542c083cc806730bc74340179a1e00cc087801703de08dc04184bf19c507ce24f8e0881070dbc1b082170bce020c87e86e106d20ed46e490b9064a32ec3608577099641aa0f7c10f220e07cc10b81f3220e043c01980011a1e005c8ce866306c20da41da90b9157a13cc4c3833f189a32a45d081ef0e8107ce6878033002e043c11b910706d20d841da90b90bce020c025807509e602a20f0c04b07c9047e4ea8329044900d63a78812802f) (ReplayFast.packedGroup 6 0x15e14185b700ad21ae23884cf0102441214cc2a505322a7a234c549087211a2434c04b0f2919967b286651ed5219e0e58bfe90cb071c5cf81c282830504471813d1271218e219842d0b5a0f9a430d1071d4d1826304885f81760f320bfc17f02fa00b22a6c54d14c521765bb8b390d2e2cd242dc3391559216615f858322e921562848fb488a723e4479845311fd214e159832e87d31afc35e83e890a317dc65e84308faf11d426c476b8fae1dac5598f1a909f441c8698fe89097477c5a6484782f60f223fbc1790fed21163178fca90830ae40fc45278a4e14a453241eb83d623aa41fd1231d7920f627f862f0e1e0f541b2825d015a0b946594833855a2afa3fbc17500591fae34d87c3a3be1aec19a91508f7f03bc24547bd9782244a3dac4d12232134a3d0c6bb215e477a009c0130b9a0a9c1454159804600640ac473b9fce0afa397c54b17b11c8606d8edc8e0713f48ed46dd8c823732337cfd91f3d19361c485390c2e1ed4339444787a2111a264c3910991003686b800c8b9f3f648bf45cd8dc240aa280c13700590f061e0872089bf193438185cd08cd12461d4883e891b138c34b86dd22ad122e3279170888b45647ec91de878f1a5c5c843c58b6e0a0a1e0c3c103ce07b40ee852d078e0f14431883d0a962d842e78825103a477c430844510de0e247df834d22b2217c349886b07164502222c3c103ba079c41e81ed10c60f1c1e28b61104a477c4308347074e0e3c1dc909b0e1e21745f9886c87830f0444743eb88ea0faa1e1c0b30382243c022802c8783111427984db07820f0c245813f09bd0f0e22284f309d60f0a1e0c44509e613ac1e083c390a2075c43543c1878614dc22284db07820f1c24687c309161244422886e89bf211442a448b8916155429f856489230f0c29b83c70921109638884248787111427984eb09b615541e083c7078a0f0c1ec88bf109614cc09f848d0f861e8445e4491878a20ca1e1c4df088a13ac389848b119621ac1e188c48917111427584df0e22124426d83c7078a211424587c30bd2153c464448b8a66137c22284f309b60f041e3848d091604fc349802710a9137e26f8863088a13cc26f81d7108d0f0e2a983c3078a1faa222c5550a021ef426f83c7078a1cbc22288b1116a153c3fb85e9116e132c409866e888b1cbc222856709961c4438988cb119e214c422472f8aaa140426f872f1162198c28085550e76158e29f87110ac51cbe39787bd8a4a1efc2b1472f8c8a153c1e183c50e5e1ef423347bf89be1efc3888537115d1efe29c8537118514062aa91da89bf137c29e85550ac215543df84db09e6140443247a18a9e17a226fc7bf10b61e84460855510b21fdc46184df099622fa3dfc7bf108214fc0f291bf109d210642d886709be2102433c663075a1c5c3e087bf1189141634d848e89bf137c28248598f4213cc42c486583ca132c428485b888a08da42cc1e510952136129802d07be12aa420c7bf119120be0288fac8f7f153c1e183c50f7d1e8626587a08fef14fc42647a19082216443587a1119620bc22288b909ce21442a991bd237e233429287f690b3111442bc4df046d214e26f88ba90831e8442081db10d9210642081db10d52106282882f108121363868562908346f40ed886e905f136c27984eb105e0794428482f8aaa1e84280c82f219a141428048338aa617a2417c1e510a51e860ed8537073221a41e383c50a9e1e823d2c4f10eb637742b3450183ca2152222c50110d220cc280886f0a9e111428083c7078a14e42e7881d08a6132c435460d8746182a248c5390a662332222c501106621bc29c87a5088a20bc1e083c7099621ac34b9157108a206426d84e30f8e20f424880a10272050c0e4834910bd1116421860d0f4a210428084450e26159c27e81e310a9211629c83c1078e455c34b906c908714f43ad48418a7214041e383c5099621ac8ab88130bd2153c43448018e2633d23d2c50110c519be8ab88b28c1b1404431850110d218348ca815d10b6219c14a8c8f10b9183628088690a0221b42c7860f0e220f0c1e2860d0a9e19144338467084a1eec42d88010cdd18362a787a4888b0f1c1e183c50e76111446188c10a9e191423385390c1911161e083c3078a21bc43685350c2e19142a78445218e119a39dc3c1078a232445e873b118d140628088338a7e1d6a404c6450c151efe3df8c8c8fd73e7c3dfc6450f7d1e961e383c50a6e031c82045018a021e942a983c7078a14e42f4859f102620943f5834c8fef0f1c1e285e90b3e204c412837d0fd71b142b647d381c6048a3dcc3310391140628087a58aaa13c458781db116e194c4648551078e0f1438988cf074a1e868a58fe28f3b0bfc751450183b6132c32983c7078a140445987130eb6232c292853d0aa6173c45f881d235914062a985008e77185c39d450587820f1c34b853120da114a280c53107820f1c1e2869722921412249c38b212d123e247850109251e463c880e901ca29c23c8cb2501ce28c2397c3c5078e167a295d0c90e5d0aae0378403226e44c4155446b8a56459c8ef429584620a5423546fd847602fa289c0d50a25087e37e881a803f007c10f4731803e1cc201dc01f0075041e00f810680bb007c02e4593803e164a3bdc01f177d0dbe00f8c18858f007c1b742ad803e0b1a153c01f0559)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc0ec864d12ed14be46888e1071214ba2f4c3351a51164e39d89ad01ce25aa2b7c3a511950a560ec896b12ee0a544b4452f8c8a2b5223fc8e903b225fa237c8df03b225d21e3c97903b2238a1c3d0b311cd0c3646981d912cd032e22d898f061a1c4c2b384f1046e262438985550f82159c2788a7f219a032c400919b072e264423783c713d62ab44d740cb8e2615543e0856709e229fc86680cb228e0e2c320838713ee0f444fb864102ae271434d81431c4d11be81790eb10f50e1e23789eb133e0e1c4df446f8d2e0f447954387819210e423f431b959a0492186c45b131e0c342aa8ad113f6279c26589f50a5e25f42a989ef08720e1c8ab88131f2a17a44898aa50ada44ec23789b30c861ad44e683a909462f9c858831b109e23021c3c9fb1346247c4098f95227627347c9871f13850c3622d898f061a25d456b89e913c63e7c4128749102a0e1c4cd8bdf0c1e0d3434983890a721a5c7f889e513763e643db86d8870f2b5c4f48f9f104a205430c83870dda14c4559430d931e116c4858ad70c5608d41c684cb063608dc2b7830d0c1e185c7e589f112fe27dc0608f9f0e02111a186c017046e18ac2518331046a466c1d4838d0006182c1bb85930c8619145f3897713d60c342a985eb0d2e269a2c9c60b0a6a08dc462862f1fca25e43ea90e70bd61a5c7b0431b899608d425183a9071a1554278875b0a121434287837706362f9c7f28fe7179a164c7e5872304ba0344107431b861a0c6c52884d292172b5c48584cb0c1614d44d08535071219cc409881b103a3e54379872913ae3e7c2b6899d0d76449c4e48f93137926864bc89eb157a267a305c9a113e225fc4fb84391f3e0e9429788250c161a440718aa295af1554568c53f0e221592462c5351e520f444bc862f87122b52315c62b12fe25dc4b583890a9e3f52315c8ad0aa60e945528825102a2314315862e959f14d456a4a938a6e2a4a566d0f70166040a55ec64515ad2ace26589e4955b10e43278f2f0c160f4407789789457154c5154aa388722b442244a9783b625aa549c0c923d5275e4b480c923d625da419c83312f9111e2978439088d265e0ed897e918f265c46389d6932f0a6c14b89968c5710e43154a2b8c9e03bc0fa483383b6275a182c3050cb11ede09c915a859720b415882ca8c5703bc30542698d760cd451582b104d1000645a823507520e3400085cd0e420a3c31586551065032e3db80cb0cfa174c0fecb2b0bf1032e0fe80ca950f085c12f4a8399121d1a540cf0d22d929fe82883f50d0129463468be094570e044164a218e2245da23ac4d109aa11d47ef8c2a87a70e541e98c83196528567928f51082235e24efd01505f24132420c235075621022d0cd6d0f4e16824dbc9d3028626da4e7c5dd220e0a324dac4350bae10b24d3c65b1391269606380c911a922b632388ac8c1b10e430649a19ab227ea4c6cb1512262da24c3c04d222925ee1a18c5692e716043bb495b8476256a351c61b0d4515362a4854c908b0e1c2224803879e10b23d9c21710891a8e2a585290c8a1a8c3d986911f2a1f6c4018fd30ab21b24336496f9442187453e48758c8a21d24adc3ab212d255e06488ec929b1cbc52848bd81ea03dc016487581c622f2009c1210246011406f4001846a300c89988750002004a23fc69908fd24e61cf8e488c5f27bc4f883891fa9079e0f381dd12d50f56387838f07aa18bc1308ca704b91ede3db8680925b0e8c7dd492786ca13fa3dbc1fd10f509b63978a2680571edc0158dd304da374248fc9a323da27ea485c6170c362692467c6170c36288a466c98d02862602465c3a312d521663228a2a8f6f3b54756826b1bf11e8602a87b68b6b006442c448b8746122a249c39f0f4109e614b8278841b16d41064461874e124a18dc31b08c121161ca8844802b01c400a48b7820a22da457c4a3046a0ea4899838d115d164e30185928e472afc39145e38306178a019c41100651dee1c8877a919337f4758826b1dad231e14989a2918b26d48d689b28e1304fc59a43cb8746193c1e58708887b256c323892c847f10f411f48b5800622d489948c38b923dd2460c31509b122fe02583e68adf00242b7825c87bb15041ee84aa830f360473381871c7121c635e86bf10e1228645084d4917b15248d048bb8d863dba2e6c3a70b9922e6539846b1491216600e88588c4b1bdc312910c916f000c5c788b58c1e3092459c69b14f122c60748a0a915f0b5412d48ad8c8a26b2438c30f10e122ae0c98e5c915316a466948a787f2175426a48a58a12141c268410b9bb6042c6d348a388ea0fca2fec57b0bf9228623a86c0814b11c444f889d01491ede3ca87b707a5227e025804709552276039807716fd1d3e8839119065505f60be874e90ff039443f489999ca098228dc3770a3639bc2694897885610cc449c04b2089223e11a838d236e3fda411c5771045223628e851a910f42d44438f5d0cd23d9a443c6670cd63d7a43fc0e7164d1d860e5876090fb440c12f487b8cfe1d74330473b81ca03a44bb41ef87520e3485887ed0e763f9c7f28c4303dd1cee1d48235182e42c4011873a90f3142442a89cf099d21d613085b504b5146e28d827306ed21c644e810e8fc310542078d6a8e571cac3f046158a861852437c42b009610ca35bc5090d6d21b62f085d50865) (ReplayFast.packedGroup 6 0x43c20ffceff03ce12ec24081dd224a0d24294838b03ce41dc0ff83b506c6152c23d8151088e0bcc11b86930b3e13947cb447ba24a07fc830854b0b0e28341c4847b088a29222c3ca790f7a29ca240c1dd0b0e12048924587a24a0d241c58615076a0e5c2a584c5004a20ac38e91f7141912ee0ee84ba8a4f048c090809506dd12ee77f838b03ce44941a490770976149c0ff8a6b1f260ed4523836323be209440a834d22ae1a4c8d28a648a4f0d242ab8a6917e620ac38e89dd0a9618542938ff30ab112ee1a4838b0b0e07fc7c983b50afe0d8c1b28237231212ec29685a50b3d12ee2778151097516962d28a1d14922114536459f8b4a29ca2c3c52d0b0e08dc2cf8a710b4b139429a459f8a9613943284587869215fa1e0c09b078115fe27a8447014212b4091857d8076071a2b9ca710a6b15241e544c58c9e191c538447b8a5210e448983cb104a2054262847b069904a64898825105220ac3b887570251140607780e512b90e5606a84ad072913b6092812100e202a21f0c6610ba61a021eac121232e04920f3c1e703ba28920f3c1e707aa0f840ee8349071631645138fcf06c60e2422291df145a20940a8881523c60bca25dcc451f5d12062ab915e88fb15045c6444789ea20c21eac1e707c207741ea844720c2289a223c52d0e5d0f860ee81ed14510f5651984dd0c2a28b21e9c2a113250e862c18cc6873b0ce48ee439581aa18c486c82f087270e4c3528ca30c510e1e06a86310b4a0bc21bfc3a123710d5e2a0884c866713bc6374325813606dc2804323846228aa148d17f0d3a050c148430b82e633e2182c3e100590b3e14d8d76859b10bc872880c857f0d6c3f7429b8fc2285213dcd7920ba10246b8427780aa0c8a10bc01b180d082e04e80970059047e08f832482ef176c08740cb958a0a6c574406b8c5e01ac0658395107a2fea0b2c01f01ee1ecc3988840826b05dc0b9821681972fec065806b0c6a035412f80071cea0ef409240cb80d62fec065919b0415032e5fd80cb026a276c105413580d60e545fd80cb18b205940688135041608d41d4825d041e09562bb8fe50eed04d603580cd01820e5462c86df0c1e095437b86f10006082c1d4909b03f207bc19882af01ee046c10b81350ec204c431281c109ea12ec27682a90bf63d8c35d8b2f08de2d6a119c54307a50596035839517f6032c62c913302ca082e5748a0f041608ca128c70f015a249c1ea4165846a0ea444781f9003a16d415f8fe717cd04a61d282310c9e03bc2b9830504f501ae035812902ba0dd2094c1650252060c01e412982ca04a403580cb184607fe38791f482cb01ac0b281290e1e47d4317829482cb2fac0b28b4f14b61db435d839d0aa61c1c4138725104a1d245b68129070e0e1429b81d103fe18545ba41ff82722db429b83870d222dcc21c84470b3e2d9423e8481014213d43dc86da82cb2fac52d917d16da0e140948393019607fc58c83450566211c0bd86b5042a15b409c88250e9205920ffc0cb02520e141c9834505662db40bd8215027207fc0b24215988a06fa094ca8d155209dc2a1812900d6198c5fd83ad0e1e0e3c056815d09fe451c7d08c5906620e5c55b860f020a2a7435d82b106fe08c44968733104a1e245078ad90ede0c242a980c904a2085484f870a859703d459942b986b6188214bc2b9052705248e14277825201ac5fd870f071e02b40ae84ff228e31641988397155209dc5908b1116520324158846e84ef08c41bf8ab705621ccc3bf847f15c509c6433836e83ff1d1c7ca891316e504a601e81ff00d61db40ae838f0e1e04a42a183d70d26193414a837f05620e7c8a386dd04620b3a094c15d071e1c3c326839f052a0dfc19982b1228e1aec36e82310e6604a43bf847f14e907fe035876d02ba0a540ff806b0afe1db2123c2931539082e54e80ef15b907d61b7853482cb0e1c29b81d080d701ac574412985620d5c2c3406b951a2fec0fa838f21360cc43768c590752276c0c18aa9156e0dfc35d8129104a209c3c0878b00d6283c1238553045e0b34165888d0d261a6c09c8ae30a863412094c56d141d01ae55b839f0d76090c4458aa906120c2c109806b141e091c0b2822f05120a2c7f28fe71fbe082c0948e7283eb2a3454e8bfb0dda09c41a49061071e0ed41cb82970c8e08c455b8a0f0d762f3c1c2855303e909c63768bfb071e31645468a9d0462091e5078aa9156e154c2be424395520ac455b42338c562a7456c860d15b907d60fa88290ee209dc138883f1d8107fe0eb8a4c825308cc08281ff0486091c0948da50236358a376c62f131d193632689c08dbb075c51746d98aa620b2326c1d7147d18be0eb8a0e8c57191c680423d847a3faa305c3ad06e914d622e845f07be10ec016433b86762aa2297c0a1106d11fe1c08cf288df0e04736869b0e950f1e580902c878302540164129878204a20a3c147029a00b214dc29b15390e1e0648b04852b263c22d80cb08de0e1c29a860b08fe1c4c3e083c70d2e0a548a3919b071614ba14ac3870a6a182c23f87130f820f1c34b80ff052a164c1c688011c161e1c6ec83650c820b9408c825b137234fa305cc8f232a0a5229ac3870e261f042aa88e115a211fc46883c70d2e455c4098f951226473c46b88db23363e4c297c0dd134a1b721c3c46f070e2b5c23f86170a6a)) (q (ReplayFast.packedGroup 6 0x24ec0ef8381870228f434b8a4287031a64459433b9ac204346eb42cf859e230c2e48f0f0d9a3e12167c6930e8617247bb86d31e210a6e167829b21be2852178c01f141d0b3600f833b158909b61368ae70d322a9a136c6970d362aaa134c119022234f2128c5cf0ad9088600f8ac483ff14443be41fb866a453a0b5c33502d507e600f8ab683df2dcc00fd125003e41da0f6d01b0cf503a647f80e91465077643f81dc81d303a40728a7283d70d3c05641e78bb20caa0eec501126105961ad9112826b26dc09e87088263089433e40e1898a1e34518402582721c0200fc1dd03d6007c012813513b604c42518331071a451c35085570e2a07bc500854b14060ac40708a0c826b07b450240f381aa12b2070d1f70e5611fa012c1dd004a07fc500402583ba152c1c080e101e6007c050852d13fe0e8c2628025104a209c414882b0f021e2c402871d1422156426d8135066a0ac4249826902be19c40e086cf1a2104d60f586a1140503860ee80e081e707740f5813501c21a8400f80a10246038c09280d501e60b341c4816503fe28d42228a3c82cb0284091812509f617041a48a00826b0e040f5801f0142048c0718125019a035406080f30a5a03e416681031f7e008c40e87291cda0744506813909f60f0a070c0e103fe1b72070c1eb003e028409280d501c2048a079c01f03d602842ab82510246088407180f303ce1bdc60040f383d6007c05081250aae0884091825101c3038c0f580cd018207b400f80a1026a03e407987470e9a1d247ca87bb0de61f6c4c680e1109504d606081ed014207ac09a80f30e8e1d343a48f950f761bcc3ed898d0caa038626e846901c2136c1f6880281e70e042968e6d03a2122c09c870a803f08dc0f581f902ca155c00f838d092207ac11a81fb13b61a842a5852d09ca07743978559148e28d43ed87c508f607bc525401f8a9607e40b2852d09ca09b439785590fb6205400f81eb03da07743178a451f7e18841a686dd02a21a4c264401f8a5a152c2ac87d90f761cbc0b286e503d607b40ee80f3148a007c43a8a5684db077431a41f983f205940f586a103ba1394296826d0ae628c20fcc16509ca14b40f681dd14ba1dbc5144165846e07ac00b852d03da07741e5816503f20e5435089db146a0bc451c43958dba139421d864c82cb07ac0b281dd0a5a0e540ee81ed14be152c36f43cb83d614a40fc81dd09ca079c0f585050d420f2c53182f114910f2e2a5852d079514a60b281dd03d614b428283958d4219420b2c1eb03ba07b42968529191e0594272864c84430e5411083868a5307ac12885058a9607740f6852d14ae1bac514447b828611ea245cb1716e2122c5b5447b87a21412166ca3314d6122c5394131955e03dc39880a1024a034445e823501aa0e34350914707520b3433a8abf06ee1d840988700859b0ea411a8be70eee44bc2f782cc85e314a4178443b868a1dea178c4e50e5d07e6318839501aa07e48148121024a10ec5a942338aee15e46ef411d93b204720fcc63105e211ec06a8f0683df08d41d4919b13b61a842a182330c1e1bc400181f903de09cc07a80f704a634122a4c3ed2151150680987e286af1a941ab4535868a167a0fac54103e90a461c0829089bf449437644dd8a52152214dc4db053511ee1c38fe088d7034423d444b83ce2c320ffc2c103fd0c4e189887087af141c43c41f78a9e137a079c55701e607740f68a5f227a07ae0f581dd13f907ae0ee81eb1dfe137431583d703ee028427d8aaf024a17041a3846b140107de11b84e50c560f5c0fb85350a9613942a6844b142514d62a58a43089628e20fbc4dd0a5a18ac31984dd07ae14b432881730c4a282c27281f70a6a28ca328c8b909ca07dc4a646338db6139429a81e70e5e18940b98a3487af3bfc31984dd0c560e3c387815d0a86323c62c83d70d261944272831b046d19463c4877e8c6718cc83b46058c0a3da2319c6330aae1c5477f8d2f0f4e11ae509846b140509b62a5865104d918ce508852d09ba3bfc1c78c590f66136c2728237014218cc50486a3141518ce31983db136a17d421a47b38e5e280a3d3c62b14011e3626288588e971d2c738824d1b311d2e74888811db515f62be81c88b8302842be88308637028418d8aae89bb077426e85c08b4b01ec2d245c18e960774509854b0b8228323a5ceff0c560e3c62c877f03ba1d2c50647898f86280a3bfc1dd14011dbe2a586508e971fac501473b8b621aaa166c2cd0cf51c2e27d81c08e0313d40e04297874a20220b9c173052d1bde24586548dd713941e5454d94c2153453586df89ca2eea351c0c90d451a960e686a48a9315242ac46dd83da077451b46db83ba28ea352c5410a4610ec1ab4493866a0ac4249443d887a193c322892e8d3b2f0c409465583da295a326c72f148918d60f68a5c8c5f07b452f462b9dfe449416089db03fd18a67ec91568c4b02fc29380f706de479401643f38c1e000c1f94621a2ae2962306c0c7018a286a2dac49507e5169689791750bb210ca26ec4dd1419167e1598bd10b3e051a2d0d0bd0bf1167e0e6895a87271f5c354422182ba0e4a067c22110a502fe11d80f50876033c05f459786de11722c9cd6d0b421e9c375878c8b0f14248e644bb802a31ea14fc29f151d088e32a822289032284268447b846a0e442cb44478b26) (ReplayFast.packedGroup 6 0x3e4c05682110e26094c142909b06ba451407183ab06b63edc40987531f2a313a108c28521360d748a280e307560d6c194815f071e128c1658f930b3e18d431086590eaa1d5c40a882b069a2f7c8f6856d0d8e1a2430785cf04220934069817e850b0a14056424d849a3122142c3ab21360d6c1938329050a0ccc05f8123024201140bf4333a1360e341c783790c860ccc389872f0f371e6c3d1916315b51e8e30c861715111e6e1888a8f0c3a2bb2397c72f06222bb45678a108e5f1e6c548872f13f91e6e3cd8a1314120fa4505479b954a2094348881517be1c7e56d8a9315c10cce84d838f071a3e4c28985290a86140434c871f0dde141409c813d06660a522ffc3ab2381172e2e585fe8f1b169c1014665827a094a30dc6650c351e2e49d8e4681d7121407543e98a7203243b7421f843e2f7a197c5f5136a17ea0cace511aca065477d408181020fa4197427b84f6417420a840b1e791d363a6831084c7075c0f28a54825b0b9c09687f504c5144628485108f130cfc42d478185ee0acc1a8477f893e1fe23bdc4cb0eb646aa3bbc1e503ae29723b7c617109246b23a6c6470c8a2c7a3a3c01f23e5186e7c6861b1f051cbe29c8ad4838b0d140e24545a3a60f947d685448a17142c3f246ed8a161f322f9c855237d158e2bb879a8aaf075c14a44918aaa158a188c311223a0a52188c5f30622094c2ab86ec862329a424883ad062112462488b6f09ae2e1c53484f30aaa46fc2848fbf19860e942a9881316ae3e540bd8ccb0e0d1bb62488b570e5e2e0c3768ad7170d1d0e38891e88e5f132c24846eda2ae204c7ca91cf14d1155e7c985f280a723f40eb88e70dda419c029855509ae13cc4b28cc31f7e250c40983a7068e05ec6378f95038e155c2b644d78aaa13cc2b14053a0ca253c3978053104a2054376802712ca094c0eb915711ce135c4af405380a6094a397c94f04a61cbc029c56d0d6a1aec4a18bd702f6014a397c6ed0aaa1a4c412881503ae239c2798563069a2592395cc4503911c9e3938d571ab91c9e3d7841108163b0a375cd270dd63b2c20a8ecc8dd7102c2068ed88d3b159c6ee85608d171a747db461b8cd63b9a0f5c68b03d5180602881248bbf153c8c64399873220222cac53d237d155e35a8047061640c2149c175052514862aa871307b113fe34c869715f112c60ec854c88df14d462b439b83b211fa0c4c4e30739054e2bb8c3281db397c77e81891c6103660db919081af233c50d861914d501ee4b78a6880c718042c786eb0aae186c376401588de072c1af83a9002a22f407b803900160ed4026805106de0a545ca8c1b07360d0c2f1850f0a3a12ac27584de802b0d7c1d483b50006183c237837106be036445a913304ba005465380ed00f201ec03e806305c62e541864063a266035c001860f06e20d7c12e81cb0a3a099c6738cbd041e054c258859500c605862f188cc80c7000c6078c1118422e4c335816100c503660e680fb08de000c307835f01b208742c7872b171e000c30785210c0111be2ef834708de0dc41d484ff05161ddc03d912f07fe176400580510e5e08da27fc35f0006183c39385df069211bc1b890d3046e13fc2fd82a90e5e326c65e825d18ba092c29444ff8bbe1c9c1d48347069213fc2e0472f974606f4565472789e61c9a395c713228d1c9e28b850f0ac115c600580ed06e20d7c001860f04ba15c22efc3a906be0ed2237c35f07520ed40e5833106920d1c2ef88bd01ee002c060804d00a2143c3ad8b5f0a86090c23785048bbf000c30781cb039a0dc41af8bed005a01f4393825d1c0e2e3c4808bdb0bbe2f2a393c3490396073408384f510a10a861108529054213ea2cbc2250b2d10762d685b30d01003e007841d22f51c7681790ea8b830bc42898543198607e2192c1b1064908a604a822889d3109c02591aa81d7103c07587cb09d1033e1d586bf019d094e52081db166e075c4e185c104a62dea00fc01f15dd090e00f82428197007c0654247803e091a035c01f00d50a5600f82948553007c1544689803e1a22385c01f0f451c2600f8a2e8e03007c4d846f7803e2cb2376c01f12c51bae00f895489d3007c27446e1803e2c4236fc01f165d1b7600f8b548db7007c5ae46a5803e2e02351c01f13e5195600f8b5a8ca3007c5ba464f803e2ca2326c01f14cd18fe00f8a4c8c6b007c51f4633803e296a317c01f16f118ae00f8b6c8c43007c57d45cf803e2cfa2e4c01f1381170600f8b468b3f007c5a44573803e272a2acc01f13f1155e00f89248aa3007c57f454d803e287a2a5c01f1615152600f898e8a87007c554452d803e2a72294c01f1519144e00f8aea8a0b007c5714501803e2b6227dc01f15d1139600f891089bb007c5c444c9803e2d62262c01f15b912a600f8b228927007c58c4491803e2e12245c01f13d911fe00f8a6e88f7007c53d4253803e2d1c2a98711169615540eb89c304a613cc8df8b450a12455c4098f95225a15b48e28b3088db0c2c0ad4253803e132c5a341ff8a7613e412981fe88d313f40e3417d82ae05f2222c1e515910cee00d801908d6040a077c82b0eae20a4393855101de193c1bf854908d9031e37086e3021d031606280c7151109a6134833a8797007c6af424d8c7e092c1268d94878714f45d543a38a260f621cac3db0e5a1bc425441df90ba))) (q (q (ReplayFast.packedGroup 6 0x8ae350806b0b81084634a84e5071a43cc0359147015a0d24108844b0e121b8466186f6842302b41a4806b071a43cc10880350db50846056834900d6144c29c85e90a8500d636f8035099105ae35d839f066a0ac47ca864b02d61ccc38283090e1208bc8c7420fa3fa15b20ffc38b12f505be389826e826f13cc0e0411d8a721dba07ac6950a26034603584e481370494048809501a2031c1d480f50422026a07ac09507520dac1ae823b076a0f0423b8324813713cc2aa809b023a03d428887f709a10246265823d0122055c14a83a916a2017438981fe81e7273c39f40d189960ea45a8823d012219043898125018e12b404e8121069e055c45e83b506b60d742788511026e1554132828b102e3f9c7ef82ce8123049402e84cb047a1c4c1d48b5113b631c4048812101ee0a5431e80d109e217ec05481710096221c188823703ae29dc2cc813f07a23892068cfe521d20a5412881d713f902464ed838b00ba0ea45a8823d0e26049426580c702420b2c07a80f7012202742aa85110ac214341a0828101a2134480684cf0bfa3024874900481a3106c23182950c7a221c188889103ae138c53b40918a2202a487085550f6901762518235047a1c4c1d48b51018e095402e834f045622bc3718091157d017613983a9018e08d411e871304aa0e3426589db09fa12b405080f301a2048c5e688bd041e1694216816f04ba01741454273846a031c1d480170456276c139829113b109ce11e80170456276c1d480c7046a1c4c12a84a3071a132c0918015109e0ddc13982df061e070418f8aa0861f1d841fe908f04b50b7e07a82350ab61574092852301aa18244b983cc84570ea40638235047a1c4c12a84a309962d441a7883b08d622bc0aa88bd01aa0b7c4ec8c1f052a08ac5ca87228523026c08d888e84a3001431e852a847b2dec0d042119f5240520ffc63d0bc61e6c71941a18752031c0f5417d831a3522063c3a9064e031c0be81a116a208443c386b5099604f65088ae504a22bb2063c32704220ea418b80c7071a20047f487ed1fca005418940c7868e0cc4193817d03420ea45a882110d6a031c09e81ff03ae288a09ec6991016136c2b387132236268a063c3270662068410886b5047a1a6409e853d052208441878317064e0ea4063413d834208f434c834702fa0a5419b813d06210cde0d0823d0d320cc419382110d6a0a46389856709b6202a11ec327068e0ea45a8859083ff0d1c19383a916a20a5429089fa82fb07fc193817d07522d44509859503ae26420ffc3a9064e07fc251817d0cc62d4410886b514261e6c548856d104a1a4438f41ff82fa0ea41938b51068e123414a417d87520c9c10881a10d3207fc0be83170cc614f418780c7847a0054063828b06ba0eec2658290818f0ea42ed8fe51fce47a406383b3066d08f6144823d051905f61d48327076a0d742ff835b0a7a02fc0d082110d6a3e4c8df84cb02fa00b41b781250242038c25d860f208e204c3a98f95189e0de20ffc66304220ea40ff838d046a128c2ff83170e620a2c7f2831283ff084435a81ff034104f609e86ee83ff07fc2b683799fa6282a0ffc383104a205433985c5151106867c981ff064e06841a3896d06620ea45a88a4304221ad41c48835099628f20ffc1a1068e3e4c0eb898083430c9c1d48b5104221ad47c984a3076a1e1c1bc835d04a617fc0d0866f0d5a2bf42b68825102a19cc1a68af50d2613fc05f81fe8d5b094c35a856d0f062aaa0d0cf93064e1e1c12983a909462d4410886b5034219be5218a171f6e204c7ca8fd3147506867c983270f0e094c25183a916a2084435a81d7138a06844ca4327864e3e4c2a1459f8c4247b42e74327864e084435a883905e106860d08fb6864f01ac289421184220c9a157c1d708f5084615783a916a208441a38591932212360eb8a12855f132c15743e98aaa1ab2199c53f00d50c9e108834709bd0abe19982af1f261b941088641068e055c1f48327027a391a193c6e50c82391c09f832687d30ccc7c986e5067b075c1c04333855e3e4c1088347052a2e74372864102ae1a242e491690d450abe1088347055e152415782d383ae0bc2165c1cd002a004a157c21105231c4c1d98f930dca19041a381570a720cc41d58267020a0b2c12986991fe2206440e86b10e5245541488591028639b41578e191852309c1bb8bbd049208d424689a285973e4c3728641068e055c29c82cb05a60ca60eb8a0c864f075c51e42d392f226fc7f8866f13d50b2e8ab88131f2a0b2c4b38f9f13150b2e34b813f1c6d0a1610490cf00920492126c3a121d5084684d83ab06b60ca41c780ad049a0844142847b02f6075c2ac42858e2629f40bd911084230934108828521360d748a280e307560d6c194815f015a0b2c3898fbf10261d4c32c8a1085970a1484d835d07560d6c194914501c608440af8fbf10261d4c32c82f0849b0844142909b06ba451407183ab06b60ca40af838f09463e4c12682cb19a21962165ca0b05e227f433183e9141214f434c817b0eb6132c4b38793140e190419e85991e1d093657082cb14250846142909b06ba451407183ab06b60ca40af838f015a3e4c108871304a6093452182cb168109367c98a011f2602b4108871304a60a1484d835d228a038c1d5835b0652057c251824d15ee0b2e1698f9e849b) (ReplayFast.packedGroup 6 0x35c2aa84748bb737cc03b85db1bda100c6f3866f0989176e6f98df5081237b208bc1171bd237bc2028dfe822f045c6f2840f1be1045e20184091bd5008e0888022820f045c1528106822f2b040738a04820f2b7c0738a1080471b1c69c8df3046e102c20a8de71bda45cc6fa40138d2a1b1c08281190222045c01181070026176c69c86eb8362011443b45db9a6606c43c3879308663642009c107022e04446c781190222041c69c869503621b1c0228105020e05bc2ed8dcf1612004a083c69500461b1c4878117020a03fc7868edd07523f3c5a8888f0dd605bc42181068dd7008c363890f020a3b74046cfc51f55008e0828023011a3b743758fa51f551bae08286950046023476e81171f5606c402380ff20ea40643758c71207a056a375c1b1015a1c440b78edd01fe128c083c63d0f3636ea046c111023234e404681110d8e06c408345db8d2a02b438881110d8e378c6d584cb1811041e6ed8df30daa37d2046c6950d8e04142258047011a176a011c11102321a54363802300321bac37b815b06921e1c0568711020e17ec6f18c091b55041e0118021020e34e237bc11102321bdc03b8d388def1b1c34a817922c91bae34a86c700e201e403e81c7069245947f646e58bfa0b3a371c1d907011b8681782ce8db73f948d546c789e61a522b4c045112910ce0ec852c83d307a4219444b8222046469c429d83b215a214cc10505320a72107c20f08950a7e14f82a3054a2a1214fc29f158d0226044908b0ef11ab642182948d231e6427f466f8aaa227221ac43511ed07c634281f12005004e2aa801283e307c435745ed83b6286a2c4cd7d1ebe10347a0452189e246f2197c6930dad04ee7ad8ecf1ea219ac7a9813b1eb21b0c3a88f56837b1e6420841778d0a05da0d8c5210a56164c0b781b7036206f42c4832f09ae17b427486b50279192e1c081d91275162629585210692164c0b78253065f164c050809f0a5606c42908347037a198c2ed864b0ace17f438888430bca0cbc36085891fce18dc443464b836213a429045db9b9e176a31dc6931f3209b22c9c1bd0362164a306c37900a5182659d85f38a12215488c88888b9707642e545ed8a762d7c2f2c41b0bb516562a983a503b63f6c564452b8b2a17942ca85e888d714ac23588f88a570764295442f8ece07a421745eb8bca17a60ec8bc88bcb172c4754575809615d41f245db8a2222222e5c1e9140917160ec81db12a117067a18f2b08063d5a2bac53b0ae916662028f2a8b2b06f40d880a10b271484162c5550a220b142744591917a1bf22b4c1e914ad14b61bc8a108a5707a452c429d958e242414e8a948a4314841a383748a430dd412a806b0a2614e41a4854303f232fc1784401880217b228bc4010f551406200905689ff10048a9441188023c621f8c40107e108de20882368827104c11b440f881e08da206c40d046d102e20582368813102411b4405880a08da201c403046d105620a823682eb13bc0ba412d825604b2274c4f30be5018e307806288df0d1423740e58846039219dc33b1e19139e0c183ca80cf019c2e541af835e1dfa270d0cd00d50b1e18a82c6899346f403544c58b5a13a2258ca2100d512a618a90ee8003031c0004491830a066c72842478b5a09da0eec2370e4e0fd437540e983ba03a20aac2470a5100a610b802902a9065e8258290832b065c0ca448d89c208da1abcdf5021a35e20bac47110d644140ba835688d7076c4a5445983b624f221ac1db129110ce0ec8a5c885f076452a441d9f9e0e2c0a8834906c61caa1fec3890a72075c31f86351fe205ac40940e5852a13e41fa40d781ae22c44ff40d781ca039c54c4087810e08da03dc0d700f50f4e46383d287b719ec443805287a342b43bd43cd8522434c33f43cba14a07941e0c1d711e50e6e45e828c867f07240d1829484af070412b41a5867e06940c88d50867f39a40c68d8486670cfc199806b0e86116a00ec01d004602a21bcc5eb046d0dde05d81208683109c2fd432f914e26620d4c32f0535065e0cb81a911550cfe0358333237d0cde2fd8290866b075c07040298052008c0814327892201aa14dc29b086a08da192c4290bf50c7e19f8ac6862f130414841979aee065c6a541f180d607c218ac3330a7e07c2189c5b320d5083e10786f683db01940f641a18e260682187c8a304490c263c48982826710cc09942df883a46aa148c42f0ed608da10ec593046d07c6272856909ca23ec10e8349052207c41cd42cb87a208da158c47109de05443be429198e20f2a140c4e7046d09f623887fa84f709f47c3827b1f2109f613e86c30d9e3e0213ecf890d8a3de213dc6c91efd09ce306895711e9095e31d829480ff412c8904011862a01fc00891748027144426740118026004463185e5026709ec11b4013862a01fc0d88257206a04cc13285150a2e155417e8c3121c2403c8068e8b08b20d3c1a8806b005215dc1d4838b10760ddc874827d200a40bc1ed801282670c5403f81b102660602137c12311f5083e107870103ae1c22107c26f1f7e204c7ca82730dc20e9c1a38c5906b6083c3844273a27612a2137c49303b61c2210ec10509620874108c21104ab1a54272425182d6336a115c47f12261c22108c06b04221c541158fcf06ca0e348c4839713b614b426282f10f7e1402117ccc305e1)) (q (ReplayFast.packedGroup 6 0x1a4c4a98369126e1d8c4a388f509ca075c14a834902a213e409684ae871f0da449b87631f26251a1c1c763128e139447a84d70aad0da647a836903b6251a1b4c369052a075c47a436989ca0da4265895286d313941b4893f1f4625641c1834722b2204c7ca83a708f20b0447a84f302f631bc0e3856d008e1ad4236436991ea0da46d7895886d3135c27240ef81de24740ed88ec81df0da449480ef071e2c6c27243698bb6248c47681fb12360e942a9853106d2204c7ca87070d6a0e5c5eb81d702f623521cbc4e5124623b40fd891b074a154c298836910263e5438386b501de075c46a84f302f60d1c185886486d33fc47c9891883f718a48e740ef89ca15541b38369072e0ea41d3891711da246c2a986bb03f61c443838929104a20548ab89230a7613ac2388523086e03bc49041fb89ca1f044918935074e246c35d88ed0aa60e5c24b8919084607ea24bc8ed09ca125c3c383491769125e47683a9122e014c3b98825102a125c8ab8928892f23b41d489170ee6209c39283a71236139401384d70d260e7446a442389ca1a4c34c802712510006000868e87d3241c4828cc312290ee62a680c90c990d6e7898eef080a3be2177c235109e0a220dec06f0379047e1ad811e856f1c34264862d0a161ffc2118680856b1a5c506427783b62832123c58b20f222fa096c38b09ca17b412382b704ee0ad409682ee856f14ec27b849f092a1274843427784ee0e2c84982ef05ea0d8c15b85b707721c44354427789fa13e425242478bda091c13b82e700aa0f9c2d68f930dc909de17a8893067d091e7c983e905ce125c13b82470dc9125e272853b0eb613921f4c4e50bda0bd419f849707d215d22f6d0630bb7132c27245a38d2e23fa22acc8d0c8a2082057c53d015d09c622a82708b2f018485b869e8b2b19ec44384fa8b1b3c9c7ae84051e7d11863cf84608a831504795443b887635f2129c2531e5d01ee0eb807a8afb0a042234569915a06522a3c8571419101e2038f231ad6102c78d44078a8e08dc2038f3a8a8f35c42018d768a6714cc793443b88763ca200fc01f1dcd15066bf82371ead021e04385411ab514ce79f84071af5147e730818d1af514262bb89de897717b4581448b9bf2074c73144758f020d4a225c2cb1e4910ee2038f4087a73d0c6bf84071e5507460e881db0a6628321e4c4131af5019e3789100806311d411b8f371d3e37ac033908b006109962aa912f04ca22221e0c5a30b4e3c9a1d1c4cd059d04d609a815710ba387a1acc90d1b4d05f60be8199030a353a0bec17d1c1d08967ad8f2f046e360205fc0bf0a7a07f414a81e5044909ce1ac8f02844b089405f853d03fa0a547c990a50781089605f8f930a7a07f414a853b04e615741538263044a3cba1a8c7f317ed09ce05f853b0a7a0a9c05f853d03fa0a5414080bf0a7a07f414a8f930a7609ca18ac5d713bd0c1662f85f8854f420c0f0812484e7098c791822585960ca20fec0bf09e605ec1a285f3038d04c606e88ef04e6366c6d086d51b3d033e2ca846a817f02fc2728f930b1902fe1d1817b068a02fc883874f065612fc0e340bf8746418418a8719017e05ec1a885070a12136426886bf0d7a13bc2a38225026207f434040bf874605ec746834520c20d4418a82b30a0e14241e48bd1019e1c6435e901509a213bc2a38131017e165c18282a683eb141c28481f4877f0acc38c85f907160d0c85e43a387460c545fa43a3876e1db21a8c3150a1a1c5416ac3b705aa17ec1548f131dc61c2c065843b05410b561a183450ed907d685384ce82ab0554110417380d618bc5ef915723da183c328862b02e607d214fc211053313bc20e428783ae122a129cd81080e3d1a111c6310e260e8a0d1c8e103b225da0cac4fb0aaa13ec0ca84cb13e9065641984fb032a094c7c989cd15a227ec8ab88131f2a473c4be4195834627d40a184fb10662b444fd81a30582190434c81951c6d068e26584fa832b132c0ab410b918e0f4c4d44107875208d41c690b1051e00547868fcb04b60b548da40fd9b62100c6e040a386b2468a011c08d077e06540468023020a13c42aa81a3020e148405180fd0612042c5d38073113a01dc26a84811812229c78040a3820e068c2aa802309e2065404681050612088c0518ba71e161eb4143804b046a3bb40028efb1c36369c24280c50492147c545422380e201cc111807709010a1e083802309e2065404681050146012c4f089c7050e3c341464287811a06540828ba703460c2414c828702150a660ca8023020e041404680a303463c2c5d3830913b20a6433a8652853312ec12f80c51b4d041e01184f1032a0234082829f053208d41a8810701462e9c785886f04b61f2440b83590515041e03881070ad10d4611a912f07f60fe45d38f0b04b6097c1ac90171fd1068e0468350832b023401184f10afa0d442258195034600ec7d5457d804613c42aa808d23b60a522b4c08d06a20c246ed40238afa15a40118351023235922e5cac30d2e2b222bec023061115a60828023015515060888d38811b004c2e540238046041404690a2827b04f41294475846e10546d84023820a008c390810500463c3401181050d8e15a42be8023020a1b1c2b48edd00fa03fc0098e07046a04cc03c85fb069618c42a040238d2a1b1c0828023008a029c03b80730bb6) (ReplayFast.packedGroup 6 0xa7c26f4129807a075c01280f502521a8c0fd85728253009401e83a506ea00d41c580f50a720e2434a84e501a208444ed91f506923f3c746857f06c6149c03f80e30aa604a48ab8813103a1d4c39481d502be085409c8bf70182049422e81b90ac62fc40c589df09a904a62a5864f0caa04a426e41439f9e0d8c1a4838b02a2107417982150d26057c0d9834d0246204c07191d4807b00d406480f50c9a00f41a682b50d260ac426f403d804a18fc0fb8812806b009407a838906ea00d431f82510c6900d601280f506ea0ff401a803d042215446618620807b1a542728295070e00f201ac02501ea0dd41fe81730272062401a8cc30ae500d601280f502e604e40c48fbf10263e540a180c90d2a139406891cf0dba19540b580350c4a083a0c4c02501ea0dd41fe80c90d2a03442e785c90dbe473c4128815069a1a4c23e868882e709041d280f50a721a5427281730dbe473c4128749102a2fdc5ef824f050a00120b9c53907121a647df8819103a207c358872917ee05cc121879682e70d54168416b88e613bc149877d07ba0af2064c441004a0dd40b988131f2a0324108829503ae07bc31f40c982e6207439488131f2a009407a853907120dd40648bf7027206240fe863f02d618d20fec02502e6204c7ca91cf03f1032622083b90192473c2a84189804a0dd41c5817310361bcc40c872510263e5422080f50d2a13940fe8189052a0d247e783630e5608540d98123024a02cc842418983ae18fc15a8189141907f622080f50a720dd414c8295007a075c064861d0c7e44b4281844882e711041ba80f51f7e0d348ab91ed0d2605cc01e859f0a960e2c1a491ae83ef3e540f7d13b08fd05ce1ba821105a60a520aac3e10cf900960128f9302a903de1a3869501ee13920aac5430d2a034401284e5018e055423d81f71f7d05562a1869501a2009427280c7041e05541a380f682ab1a540688287122620940eb88151f7e156207bc1fd00d500963b682210c161dd40aa81ef0d2a034456485390c66139411480c10246038c07b8173102620743a987290cb22fdc0af802500d507be34a81ef09c908a634a84e5024a07be050806a82ab182c24982210eea18cc0f781550645088611482210b8d08a6110869509ca08a41c380c704560934326863503ee3452126c69509ca0e1c2ab422b8d2a13941c3829501a20aba114c76d0443182c350822083fb05ec29741f79fb208aa0f8c0a10fee07a686e8aae83cf42640dfc04b0c0104c62d988be823f11dc444411d82f613a2065c17b00d613d438680cb02de0cac35f86bd108614bc08e82ad0cf504762f48130819705ec19586bf22de01ac27a80cb0cc215e48018f0081971554238853b16ce198200fc01f0196047438b806b02f611a42748ad3233104761a3871681971c5400fc06b09ea159c69780cb0202007a04ac1e900a502063a58891097501ae0358b7b06ea34bc035c17b017e13cc08e808100d60e9c0df8095018e047c62c41bf817e13cc12a411d868e01aa040c0bf09e601ac04080bf09de05ec0df811d220e0a4488491aa838b12fc14841bf817e13cc040811d220e0a442d985950af215dc33080c704a9047627984ef09b605ec3f4832b0d6a12fc14883cf0a0a0bc42a1856d0d3620943e28143091d020605f84ef09e602040bd85fb00d60d1c387811d037e15dc1df868907a612fc44141bf8bf21f740f3411d811606fa05fc17b017e04740e3834703ea46fc03541659dea1314775411d82f602fc26a811d02ca06c412a8095018e27548cc4165823a01ae38c806b11f504760bd82c4817f05ec05f81b10e9d02fe0bd9107017e0cac1a382bf10aa13a40e081650536175c08e416581021c6438d8be90f4102fe35f901502f602fc08ec2f9038e0d1c13740bf82f646fc26581c103fa3fb2040c0810aaa067c04084f30aaa02fc320853f0ac102fe05f808181020954035811d0c82418438c411d80d605ec277871920c2031c1a39199038e0e841144081823a05941a388fb02ca0d1c2958345023a01ac320824d074213bc0e2867f06d221ec3ae813300ca15ec15d83ab220e02020e2c2a91ef23b8c6c487470542102c11a8f4f0bfe40520b2c11d038a09540358641002e0b540e2811d04aa01ac32082b3205e05ec0f8884706560594114910700fe094a0f8c1f1094e16c434041c5823a07dc883825502f613bc5bf85150a0e135435f86bd08e234bc16681510d4e0b540e284ab021e1f443ae42cd80d6378465b82cd06b507de277811d02f60cac35e81f716fe1454185838309f60b5465b86ab0e763f9430d4383823a05ec15c832b0d7a1afc1858369056637142d0887a86d332dc39d8680861701ac12a41f782f613bc3a781c6823b1f0408e8345167a190208ec11d09e6443a08ec4f302f6182205fc0bf237d03c627280c300a61c4c5bd80f10186014c272871307120a540eb88f10d760ce441a87c1141903c6061805309ca23ac5d68556818704b406183890ce6204c7ca86170cc614dc27280f1087a0ea447b856d239e075c35a8941052a15541a3830b09e605ec63781c7008e40c2078cad511ed030e1c486731036201437988130f763e5430b853708723e7c322854f023a07dc48991a1239619b423380c3080a01a407890e309fd04b647a8553070625641c7893f225a209440a834d22ae)))) (q (q (q (ReplayFast.packedGroup 6 0x23607d828d20be023406b8dd280b3051c0928059040e3eac07d82e5051a240c1e1865c8383090c10a867704ee17c412a82b102d210842eb81b703d208fc08782ed022a070426683eb05ca0bca176c1690bae09dc2f881b70486085433b823f021e10840f48255056207240e384cd07d60bb4179c0b5077d09de0b485d70bf205a4121825504ee06c403b8c5f01423e9213bc5fb048616ac2d6854106aa075413b416983aa05a426283e3037e01441df416984aa090c16b84cf07c217f40ea825504860b5c267829902fe129c2ea816907c21b0434685f9085a06c417a82f3072243a20b4c3e1048609540a682d709a2133c0d585d507c610b40b443e38b5a0bc21f0c24302f60f7616b838687b32d9c11f43d382a607347e441bb84aa06ea10cc759043205fc10043d188e20e0a1d5c3e911d50b8e37f852285c3190442e854084fb229c63141bb845e09f20dbc243042a0a640bf815305c20a640ea82e30376090c10a829b036e06ac1a6818b0747090c78042e38532054c0bf8243042a0b841d18243042a075417181b118de0a640a98255014205fc0c5875904423adc04688eb019e1aec22c43a385c606c412181c30532054c0ea813102fe085417083a308560eac1d286d30b810b8e121829903aa07040e4817b05c60f8c21f81bf07a20d241df43d18532090c0a9817f042a0f4c1e8863c87a708841a543d18b6607541f19063068a0e3443e434584aa0b4a171c243042a0a640a9817f05360b8633c8823113506ee02a843e822b0d140dd82d7035a095426883fb028e0b8c0a682e1069206dc1a6886d05621b042fe82f10536226c0f48114878717142d1846a816b037405a87e2822b0a6428781150ad603741dfcfab20bd045639e905f017202d408a428790ae11aa13bc5cb050e1a5c13b409b8136085a1d5c3ab1df50ee612a80a087573bb42018ef0817f3eb416740a1814202fc1d5820f02fe067c0d889df0bc21b821d5c463017d0a1e0ed8a12823f042c4ef40bf817e0ac40d880a1033e083c153817f074a3bec14382a71d9e0e941d7811e874b3c8c79d84051ea1047e38e85cb0b8102fe15881b10142047c05f84090806067c1538f251d8a0a1c1d78857158504764728db4804b047401240cb81960092132c26500490e868008024826f04dc01242b7856e00921ccc5e500490e5e8b2802482df05bc012438f8a4200921c3c88900490e0e403802486eb18ec0124369884a0092111c22300490396072802486bb210c01241a183420092162c2c500490d6e3ff802480bb01740124355a37a0092048c0910049026e04d8024847b08f4012434d89d20092195d1e900490c8e26b802486171f3c01242f187a2009216bc51100490b56376802485a71a7401242d1967600920cfc19f00490b361e18024857f2b4401242bd8e06009215dc80100490ad63d280248563476c01242af8eb60092156c2d700490aa61ec802485431224012429f9f320092013c02700490a668df8024852f163c01242938f820092145d0cb00490a1e3c98024850b1e1c012426fa15a009212ac555004909462ad8024849f13ac012424d89f20092121c4f3004908c62788024845f14ec012422b89fa0092114c70d004908863898024843b1c4401242158ace0092108c5650049083e2b080248403157c01241fd8aba00920bfc53f0049054e29e8024817f009408f91db0142067c2b0853f004a0a9c2b386d30d9a17047a280bf1811047e0d88ef1004a476c0508403004a06c4050819f054e3bb2057c0af0329042e199882281a700940bf811e815f009414a8843004a0a54057812501a6048c29e80170aaa476c085807d096601944ef83ff2036148c1b9888682170a5400b80af040200942aa812501a6048c331829107a2115c22785770af2221c5dc827081e716d48e940af88b60094057811b052a14f43ad810b01e60354069855523b6198c56880c702a63f947f383d11fde3f7c35b832d09b1054e1d49145051a0d7439c83b48217009414a80af01aa14f48f4855509961d6c331810b15a2083c2b481010ade3f8c414880503fa054c307861f0e7e19b479484051e8107f633185fb110d042e08589d103fa0de43248ed10f1e3b52057c295042a02bc09080e30421085601284cb0a7a1d6c3c2845f037e474a108c437042102be01282950242038c26585550cc62b4410780af018e017410a843710120a5c2df4215804a14f43c2845f183a06fc1e840af804a0484265853d0eb6085c1ea80bb015e474c3c2421193a20e6414b8970841f009456889eb12ee27c48ab88131f2a473c55289c9018e22b2100c025052a14f4331875b0bf507f654b89a883f7080414641f9804a049421484270f9d042e331829501aa042a0fbc6ad004907be550802483ab132c01241b9804a0134265903e8313004c0b9c053018624520b5c48308d5057e72a8e57080a397a0a1c431043903de0218e8281eb3fe428b40d18086169c28b402585e2075c2a480250d2a03441ba915f0a860dd407b869509ca031c0fc822f01e903de1ba80f7042214a434a80d1041e08c434a80d10a8607e482c851281ef03dc1ba41298e8a048a064c38b05ed00f6303828a806b208c4074025804a03d434a84e506ea032401a803d03ae0e9409486dd052a473c2a98211104a050c40a91570d4904a601a83750252) (ReplayFast.packedGroup 6 0x136c30783290d2e009416588190f8e123c09c811e82d7183c0018017038212e208fc15f030a03b60b58e3081c300b411084e6812700b4110806720a2024c126814680e33b242028ec480673d842cc8f42805b019c0168243052900b62fd818300ce0944016811f03fa005c0558291208641443ca8b95092a006c171402d823e019c12881fd002e024c01982910382219c127824317de019c1218295049e00cc049810b005a01c410e90170c7a42c404dc1d701c22834296813f1c7d01c619482630596388c0c28e54805b019c1218295049e1d640fe8251002e07044338033023e024c14880710236070c016809b009203b423a83530df20e4431e41c38066047c0338093052201c4121801b015107061b983770dfd047e08f801700ce07f41278243052a070401080770dfe12e46438b948383019c1219015104608740a3406780ce0704110821d104617ec0e1873f0535070e0e082210bf6074a0e0c1c10bf606dc0e1806701560a6a0e9c06700c107060e180670cf2070403083ed002602aa0e1c067038607041dc829503aa0ca40b282628387019c085803313be0182033c0090b66187c43481c30382019c10e83b310fa18f2033c86903824144117828b05ae019a0e0c6790381070e87f8869067d02561bc80948337066c71741c18536075482841ab8c8e4572076c0ed092205ae71484051c45024e0df8794806719e42fd402380c2101c12a820f033e05fc04982210066008a0b2c2cb091a3c8a052c255045e0292030c0610749051e1e58c40823b3ebc8174117814e191404a40fd80260fb4121825502a60af40498471113e0e5c1568017013103ae0748b1312722c9a04fc16f0142027c00983ed0486095416b84d102f6032e12a820f05ae10ac13785fd099d028600983ed0486095416b84d1099e05ec58440938026095412180a10126164c06581ab07da17ec375801f01fa073c0e08e3a8197090c16240b58486095405085ea814f0a7421a409984aa1fdc26383d281270784046c1530531016615881e0804b14c43734023885e11ac1658641050e077c79a401384aa090c05081830362059404c81b705aa0d6c00985e7004a008c1038fa5081e33f402c808d038638bc26680ea8047090c2f3842b0b360954107817f05aa06dc1ad81d5036202847018f01099a190480181c30582051c2dc80050086080c3af901f0a0202d401140258026059412181b11dda1b54791402391221b541ac401f8bd60a14219860c802705940098f250486026416b82550142008c0248463014e007c267402388c6090c12a820f02fe0b5c0b281d50362133c26884a703563c8417a826c8027090c12a8099041e05fc0b282d703aa06c40508117013e004c21084cf09a2129c0d5817b003e0bd4584828508d6077c71684851e95007e2fb85af009e05bc8d840138362009400982850486095405081b103aa083c0bf80cb0b72400c7014013804a090c215809f04aa083c0bf850f0a1a06dc10a81d50362028400981c3099a007c16785b91f7a0b748748f9d1f65007e07f801f02020f6a00fc0d71be9004e012801f048609540db81b1014242340498101004603fc44383db0f22004c6ea402387b6008c76c8eb90da63b7a049c243004a42340ea81b104aa02840498e130946032e7a8816b1ec1024e1218255041e05fc287850d042a051c17482db0476024a00fc09f04860954107817f0a1a06c4637801f05a62e6c10482e90a6900961218255041e05fc287850d03aa06c401280cb18de007c169811d0c823c0208ec46105d614d2065c1b7004a090c2158255041e05fc16a835b05ae07540d88265019613347ae8efd1d52397c17f8ab91562185c55d40cb84860b5c1328255041e06c442a81ab1dfa3d447548f631c620c042428ab4804b090c04f81d503620094701824304aa083c0bf8c0907450096121821503620954107817f0a1a05ec637802501962b4c78082ed08de1902065c2b9019611bc181815a822f090c04c82d502ca06dc1ad8255014201ac1038fa519fa045c2318db8822f0b5c12a84cf04fe047204cc16503aa06c412180731a5a01dc04c807500d6097c10d81171cb63d240e9854684bf179c08b82f30586103c729825f1d350b0e72c82c303a6280a179ceeb081e3bca075c0eb039e1b2c6e342ed85d61bd2161c79d1cb105960ea804b02ca16ec178425f83a60bb20b2c2550486028412f84c502ca39fc73e82b111261b3c740416584aa090c050825f079e06c41618ef302ca0ac444986cf1ded0b0e26282550486028412f804b05e60b0c0358207112a029c3fb8df100ea396c0e98ea505db0bfc50142c385e60bb426282550486028412f81b105620e6444981ab05ea3d341618e2a85e71b54176c2550486028412f84c51e920ac444986d11e950b0e161848684bf012c03b841b014d020612f8080843713542ea82550901018602c80611e49081e00d8021014d07060e08403081e38aa0e0ce25081238820b4c949159224f4345891c811b3bf42078efa80c3100c79e4059874a10242078f1a809f090c12a82d30067090c10a829902fe095413b82b102d2108420c83fb1d1a07540db86770382051c01689ab067e00bc8978059009e0234543831b04ce041433181830066001439b8f671af6086c7554033800a356c7628ecf1c2e3a541e080610065)) (q (ReplayFast.packedGroup 6 0x13441fd816f019e042c0538d7f022604346de8edd1bf5042e0b7822b06aa075410a804f036204dc08a80cf02160492067c16b10b9029e1a686b5045607541aa816f014e153c06788f322d6114a085c22b042a06c40278137022a04e41a686b5053214940ea835502de03040858a0d023a2b2451b87f31cd90476506811d07120df440e872903a104765398a431cda153c541410b8a4a076c1a88ac8809f08ac0bd804f02de042c34181f10bd5042e0d8812502de17aa027c16f009e0d2a07cc59d0406408c2004081810206146a581df1cad038e00b84b881a708bc0a58360819b335c81683490239032640788231602009a05cc01500ba048c09080b90b5e319c064821508520c942fc858102a903262318221236217ec21480bb85ae07ba05cc0150246048406a80cd008a0ccc1c680b90362038c11085fb01760c94105825d06d603240dc812308c60f72064c32505ae162c1c180d318ea0322069c3250362118c069834e81c706c410a8293077610a4047871d190e0e9c827834e817716a4110816081730e3414283b50ad616a40b040218462019a00ac0e3002a03fc01080b301f2046c081807d0172035405d8067050a088412783490052061c14a40e3802a03fc0108217016603e408d810300fa02e406a85770ba6038c08585fb0462095c0d483e702a202bc19a81a48217088433e40e381aa0ccc1c682590216019c1428221077617bc127834906c61c7464380c8817303541c680b901c622640858067050a08841dd83a704860d3a071c0b906ca0aec2fd823104f902e606a80b906ca0aec05dc5fb0bea08c48c340b981720ccc1c688990c1e16a40018637021e019c14285cd0c4e0d3a05cc38d04722264311880e802b00841c6805d0752005411a828f0172204467340b9846a0ea463888110e4500861c6802100ba08d4786825b115e17da010c38d01fe085c1ea88a9024a008405d80b904c2038c0b08067050a10a40474161821617d2071c22306820b32028c1b31b9213041278051035e02041218207209617ac0ff8160810338c40718e2880a306cc6e484c1012612dc1218255002e014410381b31b92093c825820f07ca3eb48e991ab07a602040d782f503820a140da8fc1003e0d5a0dac2070366093c82582bf041206bc17a4081836a08847f28080841f090c87042098c8224ec3068f6083830c240e08f7d028102067d583da80a3081c0d9824f01020144841882f089e005c127904b048612f41b6835f178a151417b834f06ea007c68d4207836637241278125023f01448d584b721061304091801700f22ec48bc825100a20b7c08f41b3862e06cc19680450036007410382fd0412031c1ea42098366116a103d03b062d07ce6a58e5f082639520f6c1d711d5077e2068e5e83a7075c09341c38246048403b84b4816302c42ec8304828b06fc8d54071846201c40e988870246434c148823103a6221c33181bf0db501c60e180710462074c2c68145110d074e33182310bf501c603881c3898a221c118804b2356198c7f240718462070c32081d300e219ac1368f6080e3221c0a2807083a7198c2fd41c384620a5c12186630bf60d4c4c28eb50cd63bf2007c1c3001e14cc0e9909900a201546dd81cf1c65074e0e98d7b0816093c7a941d3801e3cfa0e1c00f1af63d742068f3e82db237414b88e8824f03c447f400f801e049c1e48f5c801f049c2eb910720660be40078df702da090c3c7828d0246147c223416d9af608dc7a9400f801e041412a85d705f2406c2c2821102a6036a007c2932066406c8838215097e090c7b48c871b1a3aac7308e33060e003a093c1271eba3c9c80d801903aa4262093cd7b1e4e05b409384c10a3d05b620a8f52824f10547a98243049e12fc260904b1ed2398400290f5220e017c2ce8eab060e1de43b28769203a435c101917b02da0b04719812703e507061a989851c3501c60388ed083171ddc057411f8bf6024a071c40d1a89024e7a38d81081a3d92033c22104290166049806704aa075402c40e18e2e320c1a9409380ce049408f8081845e054c841406781260384040806705350386030829b01c202047678df31ea2046c869821506163d54012866911220c42070c09301c2062c04087d300c21cfc10980e31d9e3d4413585dd051a3d543348a9e8317038c091808100cf0ee403340e181c603840c581c11d3a103c2018ea908c63a820e0ce9d046e35520c5c12307721ff43ef40e190c20184049c5fb0103038416a82150cf20d6c04982950502020418a84068127085411084c90772101c0ea809304ee1504170816b83b60e02070c0e1023f095410740e1842a0a6c030807702a600940f6408185aa0d6c10a822105ae060c23180e10102447c09040e183060114196838681270d540ea84a70b5609543548687217d019e14080ae8067111434b8328805b441c1774025802e183c03381fd004a00b400181c1097900b60128067098200cc0128067202200b43ca83368067009403381fd002e183c001801b0dfe12f2016c02500ce07f430780170cf2000c016824f097a414414881c12022006c37f402d804a13040334025804a06dc14a4025812600b411486790442019c12881fd01c2093c0b581e5159200945b58697006616c40c58392804b038401682210452019c0fe867901260794564816b049e) (ReplayFast.packedGroup 6 0x13402c849504aa04bc00590890b7615e42bb90fd05523f9433084e10442012c17a80a68067016400b800b04aa06fc02f804d013200cc05184ed089e45e4138836706e22f4a019c05f002e095403481bf0016016487e83f301320514039804d015e15e42bb807900e20b1c01983791ec101e602f801704aa01a40df800b07e602640a28073009a062a039c5790aee095415f8657110e01cc26c86b50bfa3e4c09e4073a1da0162005c255055201340058047815e088422d400b824a095400b806900be06fc02c804d001612848bc811f025e0202005c123009a2f14023800a80d3016412785090289017e04c81e680930884149404780f22e52022c33d1cca061471b4037809e0b041a94013842a08c400980371e5d004e00684c1001a01cc0098f05011e05c40228e39039e36fa009c00d1e8e10147b28fc3000a3b5c0268105002636fc08d80451bfa1f7c1d7806911923ac412a85d1044e2214154831d04823dac33183ee802700340268293039e130c0248e38801b004c12a804d001a399c1548295030a063c71c8047052601640268e391e0a321c047403784aa0a4c15481e0803306c40554013801a02ac009800d816200342f38093003236042098f2f097e3dc436181671edd006600685e7012602c400b85e11b02104c7978d0d1ee222ec2bb8583093a2c04354828302fe0e8422684b8801b360405880171cce34347b2800d011638e40c380e500323d1c01b8f7100be176424d8eb080bf006439a825505260c3c05484d8806f16b43ee400d8162399c7978253006e175c05c9107097e0be47588f711bfa0c1c05e877900be1da4073800c80bf017c04440bd8162094c25f8f710526441c758901b1e5e00dc1218e670326061c3bc8f0502b21d9481c82c1203a1e3400240b9822a17ea058c22501623d6c7b284151b0102c612a82930402054c1fa4019a036006414990988093012481f40ad81e22512024c3310092011c12180ad040e0c244c280b104e6315a05bc0b70c8a047205bc645034501563018054816b132412a82b100ce02d4564853900b200244b88a55016e206440e87c70e4a1ca405c8a0d0d2e138c09f8be5073a2fdc3778443148a030450c80031c5e33dc07d812107ee00a205cc255054102de03380b504aa2b248ab82a114b102d602c825503ca03d2054cf310b0d028e189823320d502860ed89d28097012c00e805900ca1ce445e824f226a028c5f7904b08e9027e1c4837b159102661278058811b0954158400b8396002c1b7857080cb01340544061885a101a02ac5b102ed0136121801f00120a2c0bf82988063007c00b82870062053c12a816a805f007c05a40138486004c16883ed1149007e004801f0bf6075400f800901420d741918243009a04142bf81e9024606dc1a483470b4a205c58483c7069a02e43fb802f04da1e6c7c58ee51d66165c6c5404d803e0024050804d069201941ae80c9078e0c8c1368061002a42843cd805480cb002400f804d06920f1c050835d06463c34030c26d04d205ca02ac0c51b9501360048243003e02840e3817b06ba072406784cd036e0c8c40b80cd02e618143cd84a3002a035c02a8df8803f007c0a5804d003e004c1f68243013e0182026c00901fa027c0f0401f80ca007c1a4834706460eac1218133009a023402c81e9095a048c0df83fb01be01740814065811a007c1a4832304aa0414032819f1f56190406d8edd04d10196349808d116e007c1a38349009a0c8c03283b307621b8c0aa824304aa0a7c0a48499035a02f428d406585261b8a02ac74d22ba06ac30b80ea809b090c14d4031848609541e883df02d5007e00f814b0131007e0848243038e05e40e4812b026a0554191825503060d7400f814f02d5007e320815b00aa01347868143220e0194136801f1eea00c46c34099848607240e3814d02aa0a6c05b835d013202fa084c243038e02dc0a18135001213340bd832303123ada05bc243038e05ec0e4813502aa0c8c12a800905ce015416787f7098e05bc0e6822f02a206ec24c83d910be02dc6d58da902120fa4093416f80aa17f41f341558a1a0a620a5c22f0531008e0a58151049a18540aa81b1004505560a8824d03920d240aa80090e2d05ae04c817482ab08bc168414b849a05441e841358afe016208ec1e31895045609a811d0652052c09a811d00120454198828513a1045608a815503ae29ca0aac13f0d2e3c147b78a531c71052e08a813782fe0caa09ac115052504760048115052a054c1954115844200244e8411383c2029612780a4821b0a5c19283b9205a12a41a9410ba1ee438483d818081f700240ea838f0c82095407a80fb130a079409a40fb80120d4a07ac009052a08c415840a784da178c71b404f8b4e03d4102402380b2072402588768013095412182b1009e008c0ea8283078a0fd403582430bfa09ec16782210012015c1a54009809e01ac01181d5050617f4011804f03aa0f141fa8243050615dc1f280190036414484181e1001209ec110805901f640540ee82871ae61d2c0774023809e090c0538023080e40cc027806b04fe0d32011c04f014e090c02c825508c608541588022814f090c14d80a700c103160628872809f013c0b7857f0bd5033e099842d00aa0f8a053c3ed0025013e115835503aa06c4027813714a6085408a82d704aa))) (q (q (ReplayFast.packedGroup 6 0x1409280d503aa0014091812501660044081807d042e000c1188862802300cc002805d0022048c09280b3000608c41ae868301bd004602e80c703aa08f40028123002600540268221015e08740018005024a00441ae807b130e05f2008c04d0021004e06381288023004408540058006004c21080048027000c00b841f009a0d7415781d507f20a540bf801d005200ac7c98013110e075c5388a7d141a177c52740139f260e2c001801302fe143c12a809d012e013487d82190d8221541eb8181201e1f9c7fa83b1041900ae01482b5000500a6001804d06ba0a5400b841f00710076001804d06ba0a5400b841f007201340018017083e116c02681d502ae000c157817f06ba0a5419e86410052199400e8e3d099a06447084029809a0a54443863d00ba0cd47b6401d8cca390471e86c91c89005e0018013013a08c41ae82af03aa0b5c2158131112e05fc123838703de418c443802900961ad417a813c802b16a4026823d034212c400a83a91fde00f402d401182a60abc0014005806e00440c88003003600742158017002201b401580371d9e3d440c781850b863bec71784110e821bec00287f10b3a100409d86691ea9007600d8011002e01b40158037003a000c01a8d77084e063c0c28f231df638bc81c80050086169c001804d07e21ea47fe901d18ee145c220847902ae0b041028241130e184a01ac011032200da008c01b05ae00d41c3801b003a000c0088d77013a00fc0144011806e0674008402985ae000c15781ef03ea2c240654011803a0044091812500763512008c01b05aa000c026809d002204ac0dc820b024216440ea80288023000c01580170036004470a806f0ba210443d886b91c2e00fc16b81bd0c22105c17d82671c6a448c0f740358036085401b801d006a01146b28efb007e012c86140458036085401b801d008a35dc01f804b033501160d38036806b39440d38e5c805700ac00d83dc805700740158035007e00dc00d80450096011c8618efa809704ac001809d009a0bf43598f930095011600e802b006e006c0224047834e066a01ac0131b0100ae00d80bb003600ac001886f08560b5c17885fd06320e1a015c03f0036005c0158047009e000c213804d064e205c7aa84651be6046c0fc8035012222443a6404f8056004c01f804b86661c5a023c03f008e00142d791b1009d011e025802b007e011c02783191611013e00d80ba808f005c03780030ba213fc3d886b9084e00dc02384e305561de472a4047802e00dc271806f0006174427f87a91ffa109c02380d11e59011e037800316120bec023404b809600ac01b801b1d4e016402a804f0009015681c805480b30644725404f8006109c74e801b1d4e027401f804f0baa02ea02ac19d1c29013e0218e9500060134816880f1d5e3aac241824b009e0b0416486b31c29012e01f80030056004c04b87c90bb22c1c40780c7021a1c5a015c037003600746bb802b0322352a023c5d10d2100ae00d803f003a005c00180111aaa174403784ff00de356c3d886b9005501166bb81a71ac901060338032807f006c01b803983ae02d201bc003009a07da015c611082e099c0808d7c803b006c042813300c216b40df82f0803708c40014017802e35c4001804d024604940fb818d0332395c01d8e28802f000c11880171e7a3cec00d86c91e89006e00b8f3d000610ac79d80971d92006c7a1801d058200ac6a99069077a43047148005007e03e4334866b1e82015479f402b8daa3bc200ec01b1e861a140018017085616dc009804d0d561abc2de8327045203844c28ef08037005c79e86cf1e75005e00184270036005c79d8003084e3c6c00e8e29090a010400d809d012e004c7648cdd009a2c1c3e485d90dd2031c44d80051e7e092c01b401d8006006c79d8097003a0c8458387c91e8a031c06c86c51e85007600d8003084e005a00dcef1002600ac8d4801d00363d02015cef11e761b4c7a1401d8b56000c00991a9084e3cec015801d0baa46cc32f86850cf2034c087823f0415007600e8f3a8057129c00ec6cd1e89006e0098ec9009a0c9c11486f1015e3cfc333831e802f3c6c79d801b1c52005c23c84831e86294c19380d8802f005c00280030856004c78d8ec901ee0904124824b1b663cfc08d88110b5219e40b081fb08a20b5c0158c3502a60e5454d401b802e0014001842b00263c6c79d8ec90272121407b8249049636cc79f811b102216a433c816103f60b5c01590071535005e001842b1e363cec026827520720b942578ba51c51002e564804d088a265a001c0030bf6002c00d80128017002c00b8253000617ec00dc2210065005e18a8003809a000c009804700b2000c00981fd002e0144127800b04aa013400e801b02bd007602c801303fa005c028824f00160954026801d0037070c03b84b3023600e4032822d202a148c00d85830aee1604041845d00660afc02586af0089012e11082bf067618e2019c04d08b500760c28059009a0074127800b17de03b2001c05900a2002c02681f3000602bc0c68d79009a02bc0eb852c8007002c148812321a6049402c83cd0cf607f4307802500061144071400b80b2002c12782a68017013412a82a9008e002c02c804d0066125412a8519002e06fc28e80f30b0e09c403a812f08ee017c025867b0736026a025c033037e) (ReplayFast.packedGroup 5 0x14c30b81d512c100260018001000a0094003801f052a04b402984790012018c1bc8165002b001c00283f500ae004a004c003000a04b41658007003e0a54246800f02263cca003c00320bd001612a82b10006090c00283ad028d00160a982af00060014003806b028d001e000800300a6001c11883790012087400a8003049e08c400f800b0156004c1c582b306862f5c03f81c48027000c00f814100250056118800b00a1004e001801f127619040ab8e408013000c000824f0462007c1db8157028217ec721400784aa054c10080010006014c00f821d000e23a4468853911c23e7c41288151fe23e4c46c4007800607b2002c003000e002449e8001000624ac02988f30ee620ac3ab88290ee2209c3928553129209e41bf891d02c6001446e400980060004029801f06ba10f4080800906f2002c00180ff1ee615f4702400980020954001801f06ba03fc080843d049e0afc6fc844701d2002424588f711e2177c50640098006438426090110b12453421d40078002000c0048013003e24f447981170aa62a944138725000b0954000800302a6090c10082bd003e025438b86bb000e1a4c32d86d7066200c400240138002000c11a8053028e02dc25183a906d20e34083835d1fce3f7c7ee802d06f20ab4008821f0c1e097400c81968023000c47f81d711d10026000800300a600440a380b701de0d740048aa5105220141bc866d0c1e18640eb816c80130004001805311a223dc478868b0502153c1cf83390d7623fc004914e8023095415e80010006014c00f894911e63e7c4148805104e1c94322891d127a05a41c280950d7619c4336860f048a1b64499802309520a1c197400584860012005c0010bf500263498026800b00bc0e34001800a0024110800100220ea40f54001800a08841db80010006005400485e306190006001800504420edc00a800102ba190400481570c9638da000c0030002004c0028221002a002400b83b702ae050400586410f15005e008800504420ea400481ea8003000c00880050752088406e80db046a1a3c000810718263b7414440138006002400990a2802b0124002401385b23eaa008c0030016001402080ff001200440a98295046202ac04381d280230014110832a801700141108136800b002422d4003800601340028643002602bc14a823100220adc10a82d5016a19d4552872d104a2054005809f22b20282009c003002608c401c4013800a000c0268013006604041ae8090802700cc00280030202031c7f38fdf00ba013400d82d704aa0d7408584d28023000c0268021015d00160028123024a02cc00881030006004c1ae90f68027)) (q (ReplayFast.packedGroup 3 0x23414a400180023f7200cc0010329005e00083448007000c5404005a18a001200ac1e30009004e0ec800480230464002400f85460012006c111000900261528004800f00040804005800e002410e801f0022000c0008007000a030c0294009842a08c412a8007057e00040018009049e00140298379001a00942fd800100060014003812d00a63d7430b806312c20054225400d8012093c00684c30002000c02983790bf6000c00380051f12004c35d8f93015900260018001000e001400f829500a6002414085fb06f23de2004c0010006001c002801f00a600940048017001e02940618960802f000c0008005025a) (q (ReplayFast.packedGroup 2 0x54121801906f2000400a8013003225c44bb800908a9000600d82310016005400f8001003608c4001801906f235e40088ed08003004c00a801f12ee0064322801b04620de4002800700023b440068df4800f005400983a9003e006476a9009001e25a2002c015002625dc00c8007000a25aa00dc015003e) (ReplayFast.packedGroup 0 0xc00080168007090c00180150529000e1ae8001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29750 : (runProg 6 (evenMask 217) (s29750,get4 s29750 0) p29750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u20 20),(R (R (R Z5195 u20 20) u79 79) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R u49 Z2682 49),Z7155,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z4273 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R (R Z5314 u20 20) u84 84),Z1190,Z1190⟩,⟨Z2146,Z6428,Z2146,Z2146⟩,⟨(R (R Z2892 u88 88) u104 104),Z7536,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4784 u20 20) u84 84),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R (R Z6614 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R (R Z7709 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4939 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5797,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3564,(R Z7832 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z5218 u79 79),Z980,Z980⟩,⟨Z1854,Z6210,Z1854,Z1854⟩,⟨Z2763,Z7248,Z2763,Z2763⟩⟩,⟨⟨Z185,Z4362,Z185,Z185⟩,⟨Z1216,(R (R Z5338 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2178,(R Z6484 u88 88),Z2178,Z2178⟩,⟨Z2989,(R (R Z7597 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4805 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5554,Z1404,Z1404⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨Z580,Z4961,Z580,Z580⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R Z6976 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4058 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5243 u79 79),Z1095,Z1095⟩,⟨Z1924,Z6282,Z1924,Z1924⟩,⟨Z2786,Z7280,Z2786,Z2786⟩⟩,⟨⟨Z247,Z4607,Z247,Z247⟩,⟨Z1307,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1307,Z1307⟩,⟨(R u107 Z2224 107),Z6536,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z475,(R Z4841 u103 103),Z475,Z475⟩,⟨(R Z1434 u20 20),(R Z5630 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2360 109),Z6748,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R (R Z7772 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z613 u80 80),Z4986,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z7016,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4207 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z5268 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6384,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7372 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4743 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1345,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1345,Z1345⟩,⟨Z2257,Z6574,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7676 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z513,Z4887,Z513,Z513⟩,⟨(R u93 Z1488 93),(R Z5709 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6826 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3496,(R (R Z7805 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z787 16),Z5019,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1757,Z6090,Z1757,Z1757⟩,⟨(R u113 Z2615 113),Z7125,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5199 u20 20) u79 79) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1826,Z6170,Z1826,Z1826⟩,⟨(R u113 Z2719 113),Z7161,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4288 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1195 u88 88),(R (R Z5318 u20 20) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z6438,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R (R Z7542 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4788 u20 20) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1382,Z5479,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R Z6622 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7713,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4943 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5818 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3574,(R Z7842 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),(R Z5224 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,Z6224,Z1864,Z1864⟩,⟨Z2772,(R (R Z7257 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z191 u84 84),Z4462,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1225,(R (R Z5347 u20 20) u84 84),Z1225,Z1225⟩,⟨Z2183,Z6500,Z2183,Z2183⟩,⟨(R Z2993 u124 124),(R (R Z7606 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5567,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z6698 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R (R Z7744 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z585,Z4968,Z585,Z585⟩,⟨(R u93 Z1581 93),(R (R Z6000 u40 40) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6985,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5250 u79 79) u103 103),Z1107,Z1107⟩,⟨(R Z1948 u40 40),(R Z6354 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2797,(R (R Z7312 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u14 Z267 14),(R Z4643 u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,(R (R Z5371 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z6544,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3060 60),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z489,(R Z4851 u103 103),Z489,Z489⟩,⟨Z1451,Z5645,Z1451,Z1451⟩,⟨(R u45 Z2384 45),Z6759,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3452,Z7776,Z3452,Z3452⟩⟩,⟨⟨(R Z617 u80 80),(R Z4994 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z7024,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4223 u79 79) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1149,(R Z5281 u79 79),Z1149,Z1149⟩,⟨(R Z1999 u40 40),Z6392,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2847,Z7379,Z2847,Z2847⟩⟩,⟨⟨Z310,Z4749,Z310,Z310⟩,⟨Z1350,(R (R Z5408 u20 20) u84 84),Z1350,Z1350⟩,⟨(R Z2264 u43 43),Z6584,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7686 u64 64) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z534 u43 43),(R Z4922 u79 79),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u93 Z1492 93),(R Z5717 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6839,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3503,(R (R Z7810 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5027,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1762,Z6102,Z1762,Z1762⟩,⟨(R u60 Z2642 60),Z7130,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,(R (R (R Z5204 u20 20) u79 79) u84 84),Z934,Z934⟩,⟨Z1833,(R Z6186 u88 88),Z1833,Z1833⟩,⟨Z2737,Z7185,Z2737,Z2737⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4296 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z5325 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2161,(R Z6452 u88 88),Z2161,Z2161⟩,⟨Z2942,Z7547,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4794 u20 20) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z6630,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3306,Z7721,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4950 u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6895,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R Z7852 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R Z5231 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z6254,Z1868,Z1868⟩,⟨Z2776,(R (R Z7266 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z195 1),(R Z4523 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨Z2997,(R (R (R Z7611 u40 40) u64 64) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4824,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z5594,Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R Z6712 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,Z7748,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4974,Z599,Z599⟩,⟨Z1639,Z6014,Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R Z5256 u79 79),Z1119,Z1119⟩,⟨Z1960,Z6364,Z1960,Z1960⟩,⟨Z2810,(R (R Z7345 u40 40) u104 104),Z2810,Z2810⟩⟩,⟨⟨Z285,(R Z4734 u79 79),Z285,Z285⟩,⟨Z1332,(R (R Z5377 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u107 Z2237 107),Z6554,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3067 60),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z501,Z4857,Z501,Z501⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5664 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z6775,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,(R (R Z7797 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5004 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1723,Z6066,Z1723,Z1723⟩,⟨(R u49 Z2591 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4254 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R (R Z5288 u79 79) u103 103),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7505 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z321,(R Z4772 u79 79),Z321,Z321⟩,⟨Z1355,(R Z5423 u103 103),Z1355,Z1355⟩,⟨(R u107 Z2273 107),Z6594,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3195,(R (R Z7697 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z538 u43 43),(R Z4926 u79 79),(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R u93 Z1496 93),(R Z5725 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5034 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u43 43),(R Z6122 u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2666,Z7139,Z2666,Z2666⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),(R Z5211 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1847,Z6198,Z1847,Z1847⟩,⟨Z2749,(R Z7235 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z176,(R (R Z4308 u20 20) u84 84),Z176,Z176⟩,⟨Z1209,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1209,Z1209⟩,⟨Z2171,(R Z6468 u88 88),Z2171,Z2171⟩,⟨(R u60 Z2959 60),Z7585,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4800,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6648,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7730,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4956,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5974,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2524 49),Z6952,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z5238 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z6272,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2782,(R (R (R Z7271 u40 40) u64 64) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z4563,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2220 107),Z6524,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z3003 60),(R Z7637 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z459,Z4831,Z459,Z459⟩,⟨(R u60 Z1423 60),Z5606,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6740 u40 40) u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3373,(R Z7767 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨(R Z1655 u80 80),Z6022,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨Z87,(R (R (R Z4192 u20 20) u79 79) u84 84),Z87,Z87⟩,⟨Z1140,(R Z5261 u79 79),Z1140,Z1140⟩,⟨(R Z1971 u104 104),(R (R Z6372 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u127 127),Z7363,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,(R (R Z5385 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u107 Z2241 107),Z6564,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7667 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z509,Z4874,Z509,Z509⟩,⟨(R u93 Z1484 93),(R Z5682 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6820 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3488,(R (R Z7801 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z5013 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1737,Z6080,Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4262 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,(R Z5296 u79 79),Z1172,Z1172⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z2877,(R (R Z7523 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z347 u79 79),(R Z4777 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2281,(R (R Z6606 u40 40) u104 104),Z2281,Z2281⟩,⟨Z3199,(R Z7704 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u107 Z547 107),(R Z4930 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1500,Z5745,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R Z7822 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5049,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1799 107),(R (R Z6140 u40 40) u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7148 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5196 u20 20) u79 79) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,Z6156,Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z7156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4274 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R Z5315 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2150,Z6430,Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R (R Z7539 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4785 u20 20) u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1370,Z5455,Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R (R Z6616 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7710 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4940 u20 20) u84 84),Z565,Z565⟩,⟨(R u29 Z1507 29),Z5798,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z6863,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3566,(R Z7839 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z5220 u79 79),Z981,Z981⟩,⟨Z1858,Z6212,Z1858,Z1858⟩,⟨Z2764,(R (R Z7249 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z188 u84 84),Z4422,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1217,(R (R Z5341 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2180,Z6494,Z2180,Z2180⟩,⟨Z2990,Z7598,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4806,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1406,(R Z5561 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6680,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R Z7741 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z582 16),Z4962,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5990,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),(R Z6979 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4060 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z5245 u79 79),Z1096,Z1096⟩,⟨Z1943,(R Z6290 u64 64),Z1943,Z1943⟩,⟨Z2787,(R Z7282 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z256 14),Z4615,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1321,(R (R Z5366 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u107 Z2225 107),(R (R Z6538 u40 40) u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3054 60),(R Z7643 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4845,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1440,Z5633,Z1440,Z1440⟩,⟨(R u109 Z2361 109),Z6753,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3422,(R (R Z7773 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z614 u80 80),Z4987,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6038,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z7017,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4211 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5277 u79 79) u103 103),Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z6386,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,(R (R Z7373 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z300,Z4744,Z300,Z300⟩,⟨Z1347,(R (R Z5398 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u60 Z2258 60),Z6576,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7677 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z518,Z4894,Z518,Z518⟩,⟨(R u93 Z1489 93),Z5710,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2484 u80 80),(R Z6827 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3498,(R (R Z7806 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z5021 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1759,Z6092,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z7126,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z931 u84 84),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1827,Z6178,Z1827,Z1827⟩,⟨(R u113 Z2726 113),(R Z7171 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z163,(R (R Z4293 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1196 u88 88),(R (R Z5320 u20 20) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z6440,Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R (R Z7543 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,(R (R Z4789 u20 20) u84 84),Z356,Z356⟩,⟨Z1383,Z5489,Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R Z6624 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7715,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z569,(R (R (R Z4944 u20 20) u84 84) u103 103),Z569,Z569⟩,⟨(R u93 Z1527 93),(R Z5828 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z6875,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,Z7843,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R (R Z5227 u79 79) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1865 u104 104),Z6238,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,Z7259,Z2773,Z2773⟩⟩,⟨⟨(R Z192 u84 84),Z4494,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1226 u20 20),(R (R Z5350 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2184,(R (R Z6504 u40 40) u104 104),Z2184,Z2184⟩,⟨(R Z2994 u124 124),(R (R Z7607 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z5577,Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6704,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R (R Z7745 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z593,Z4969,Z593,Z593⟩,⟨(R u93 Z1590 93),Z6004,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6986,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4087,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z5251 u79 79),Z1108,Z1108⟩,⟨Z1949,Z6358,Z1949,Z1949⟩,⟨Z2803,(R (R Z7324 u40 40) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z270,Z4659,Z270,Z270⟩,⟨Z1328,(R (R Z5373 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u107 Z2233 107),Z6546,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z3061 60),(R Z7653 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z495,Z4852,Z495,Z495⟩,⟨(R (R Z1461 u84 84) u124 124),Z5648,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6771 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4997,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z7028,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4227 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R Z5283 u79 79),Z1154,Z1154⟩,⟨(R Z2001 u40 40),Z6394,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2853,(R (R Z7493 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z314,(R (R (R Z4768 u20 20) u79 79) u84 84),Z314,Z314⟩,⟨Z1352,(R (R Z5410 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u107 Z2269 107),Z6586,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7688,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z535 u43 43),(R Z4923 u79 79),(R Z535 u43 43),(R Z535 u43 43)⟩,⟨(R u93 Z1493 93),Z5718,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R (R Z6840 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z5029 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1763,Z6106,Z1763,Z1763⟩,⟨(R u60 Z2645 60),Z7131,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R (R (R Z5206 u20 20) u79 79) u84 84),Z936,Z936⟩,⟨Z1834,Z6190,Z1834,Z1834⟩,⟨Z2742,(R (R Z7207 u40 40) u104 104),Z2742,Z2742⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4298 u20 20) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1203,(R (R Z5328 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2162,(R Z6460 u88 88),Z2162,Z2162⟩,⟨Z2946,(R Z7565 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4795 u20 20) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1393,Z5530,Z1393,Z1393⟩,⟨(R u109 Z2319 109),Z6636,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R Z7722 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z573,Z4952,Z573,Z573⟩,⟨(R u93 Z1533 93),Z5962,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z6896,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3986 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),(R Z5233 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1869 u104 104),Z6258,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2777,(R (R Z7267 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z4527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5355 u20 20) u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2217 107),Z6518,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z2998 u124 124),Z7624,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1416,Z5598,Z1416,Z1416⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6713,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3355,Z7749,Z3355,Z3355⟩⟩,⟨⟨Z600,Z4975,Z600,Z600⟩,⟨Z1645,Z6016,Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z5258 u79 79),Z1128,Z1128⟩,⟨Z1967,Z6366,Z1967,Z1967⟩,⟨Z2817,Z7353,Z2817,Z2817⟩⟩,⟨⟨Z286,(R (R Z4735 u20 20) u84 84),Z286,Z286⟩,⟨Z1333,(R (R Z5378 u20 20) u84 84),Z1333,Z1333⟩,⟨(R u107 Z2238 107),Z6558,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z3068 60),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4869,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5668,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6798 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3460,(R (R Z7798 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z729 16),Z5005,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1734,(R (R Z6070 u40 40) u104 104),Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4256 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R (R Z5290 u79 79) u103 103),Z1161,Z1161⟩,⟨(R u109 Z2116 109),Z6408,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R Z7510 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z323,(R Z4773 u79 79),Z323,Z323⟩,⟨Z1356,Z5427,Z1356,Z1356⟩,⟨(R u107 Z2275 107),(R Z6598 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3196,Z7698,Z3196,Z3196⟩⟩,⟨⟨Z541,(R Z4927 u79 79),Z541,Z541⟩,⟨(R u93 Z1497 93),(R Z5727 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z6849,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3543,Z7819,Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5037,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,Z6130,Z1788,Z1788⟩,⟨(R Z2675 u124 124),(R (R Z7145 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),(R Z5213 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1848,(R (R Z6202 u40 40) u104 104),Z1848,Z1848⟩,⟨Z2750,(R (R Z7240 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z178,Z4334,Z178,Z178⟩,⟨Z1210,(R (R Z5333 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2175,(R Z6470 u88 88),Z2175,Z2175⟩,⟨(R u60 Z2962 60),Z7588,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z380,Z4801,Z380,Z380⟩,⟨Z1400,(R Z5543 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6662,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7733 u40 40) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z577 16),Z4957,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R Z6971 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,Z7272,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z4575,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2221 107),Z6528,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7638 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z460 14),Z4836,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1426 60),Z5608,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),Z6743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3375,(R (R Z7769 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z607,Z4982,Z607,Z607⟩,⟨(R (R Z1656 u80 80) u88 88),Z6024,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨Z88,(R Z4195 u79 79),Z88,Z88⟩,⟨(R Z1142 u88 88),(R Z5263 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z6376,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2836 u103 103),Z7364,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z295 u78 78),Z4739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z5388 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2242,(R Z6566 u64 64),Z2242,Z2242⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7668 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4879 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1485 93),Z5688,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2467,Z2467⟩,⟨Z3489,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5014,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1749,Z6082,Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4266 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R Z5305 u79 79),Z1174,Z1174⟩,⟨Z2139,(R (R Z6418 u40 40) u104 104),Z2139,Z2139⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7531 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4779 u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨Z2283,(R (R Z6608 u40 40) u104 104),Z2283,Z2283⟩,⟨Z3206,(R (R Z7705 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u107 Z548 107),(R Z4932 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5770,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,Z7824,Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5052,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1800 107),Z6142,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7149 u40 40) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R (R (R Z5197 u20 20) u79 79) u84 84),Z908,Z908⟩,⟨Z1821,Z6158,Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z7159,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z141,(R (R Z4280 u20 20) u84 84),Z141,Z141⟩,⟨Z1193,(R (R Z5316 u20 20) u84 84),Z1193,Z1193⟩,⟨Z2151,Z6432,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R (R Z7540 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,(R (R Z4786 u20 20) u84 84),Z353,Z353⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6618 u40 40) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7711 u40 40) u64 64) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4941 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5807,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2513 113),Z6865,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3570,Z7840,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R Z5222 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1859,Z6218,Z1859,Z1859⟩,⟨Z2769,Z7251,Z2769,Z2769⟩⟩,⟨⟨Z189,(R Z4438 u103 103),Z189,Z189⟩,⟨Z1221,(R (R Z5342 u20 20) u84 84),Z1221,Z1221⟩,⟨Z2181,Z6496,Z2181,Z2181⟩,⟨Z2991,Z7599,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4808,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R Z5562 u103 103),Z1407,Z1407⟩,⟨Z2329,Z6690,Z2329,Z2329⟩,⟨Z3333,(R (R Z7742 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z583 16),Z4964,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5994,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6980 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1099,(R Z5247 u79 79),Z1099,Z1099⟩,⟨(R Z1945 u40 40),Z6350,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2795 63),Z7290,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4623 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1322,(R (R Z5368 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u107 Z2229 107),(R (R Z6540 u40 40) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3055 60),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z483,Z4847,Z483,Z483⟩,⟨Z1442,Z5634,Z1442,Z1442⟩,⟨(R u109 Z2363 109),(R (R Z6756 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3427,(R (R Z7774 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z615,Z4989,Z615,Z615⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z7019,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4212 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R Z5278 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z6388,Z1996,Z1996⟩,⟨Z2841,(R (R Z7374 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z308,Z4746,Z308,Z308⟩,⟨Z1348,(R (R Z5399 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u60 Z2259 60),Z6578,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R Z7679 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z524,Z4899,Z524,Z524⟩,⟨(R u93 Z1490 93),Z5712,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6831 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3500,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5022,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1760,Z6094,Z1760,Z1760⟩,⟨(R u113 Z2617 113),Z7128,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5201 u20 20) u79 79) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨Z2731,Z7181,Z2731,Z2731⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4294 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z5322 u20 20) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,Z6442,Z2158,Z2158⟩,⟨(R u113 Z2934 113),(R (R Z7544 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4790 u20 20) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R u109 Z2316 109),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3304,Z7716,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4945 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),Z5845,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3581,(R Z7845 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R Z5228 u79 79),Z988,Z988⟩,⟨(R Z1866 u104 104),Z6240,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2774,Z7262,Z2774,Z2774⟩⟩,⟨⟨(R Z193 u84 84),Z4506,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1227 u20 20),(R (R Z5352 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2185,Z6508,Z2185,Z2185⟩,⟨(R Z2995 u124 124),(R (R Z7608 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4818 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,Z5579,Z1411,Z1411⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6706 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3351,(R (R Z7746 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z594,(R Z4971 u103 103),Z594,Z594⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u113 Z2551 113),Z6987,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4090 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z5253 u79 79),Z1111,Z1111⟩,⟨Z1956,Z6360,Z1956,Z1956⟩,⟨(R u63 Z2804 63),Z7330,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z276,Z4667,Z276,Z276⟩,⟨Z1329,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1329,Z1329⟩,⟨(R u107 Z2235 107),Z6548,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3062 60),(R Z7654 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨(R Z1462 u124 124),(R Z5655 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2386 45),Z6772,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,Z7784,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4998,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7035 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4239 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1155,(R (R Z5285 u79 79) u103 103),Z1155,Z1155⟩,⟨Z2003,Z6396,Z2003,Z2003⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7501 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z315,(R Z4769 u79 79),Z315,Z315⟩,⟨Z1353,(R (R Z5413 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u107 Z2270 107),Z6588,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7689 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4924 u79 79),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1494 93),Z5720,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z6841,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3506,(R (R Z7812 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z5031 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R Z2651 u20 20),(R (R Z7137 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,(R Z5208 u79 79),Z953,Z953⟩,⟨Z1838,Z6192,Z1838,Z1838⟩,⟨Z2744,(R (R Z7219 u40 40) u104 104),Z2744,Z2744⟩⟩,⟨⟨Z172,(R (R Z4300 u20 20) u84 84),Z172,Z172⟩,⟨Z1204,(R (R Z5329 u20 20) u84 84),Z1204,Z1204⟩,⟨Z2164,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2164,Z2164⟩,⟨Z2952,(R (R (R Z7570 u40 40) u88 88) u104 104),Z2952,Z2952⟩⟩,⟨⟨Z365,(R (R Z4797 u20 20) u84 84),Z365,Z365⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7724,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4953,Z574,Z574⟩,⟨(R u93 Z1535 93),Z5966,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6948,Z2522,Z2522⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3991,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R Z5235 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u104 104),(R (R Z6262 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2780,(R (R Z7268 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z4539,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),(R (R Z5356 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2218 107),Z6520,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z2999,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z452 65),Z4828,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),Z5601,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),(R (R Z6723 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,Z7751,Z3357,Z3357⟩⟩,⟨⟨Z601,Z4977,Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),Z6018,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z7003,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R Z5259 u79 79),Z1131,Z1131⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,⟨Z2820,(R (R Z7354 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨Z1335,(R (R Z5380 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u107 Z2239 107),Z6560,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z3072 60),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4871,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1477 29),Z5675,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6810 u40 40) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R (R Z7799 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z750 u13 13),Z5007,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1735,(R (R Z6072 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z7112 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4258 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5293 u79 79),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6410,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2868,(R (R Z7514 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z329,(R Z4775 u79 79),Z329,Z329⟩,⟨Z1357,Z5434,Z1357,Z1357⟩,⟨(R u107 Z2277 107),(R (R Z6602 u40 40) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3197,Z7699,Z3197,Z3197⟩⟩,⟨⟨(R u107 Z542 107),(R Z4928 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1498 93),Z5733,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,Z7820,Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5038,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1789 u43 43),Z6134,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7146 u40 40) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,(R (R Z5214 u79 79) u103 103),Z962,Z962⟩,⟨Z1852,(R (R Z6204 u40 40) u104 104),Z1852,Z1852⟩,⟨Z2754,Z7241,Z2754,Z2754⟩⟩,⟨⟨Z180,Z4336,Z180,Z180⟩,⟨Z1211,(R (R Z5335 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2176,(R Z6472 u88 88),Z2176,Z2176⟩,⟨Z2965,(R (R Z7589 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4802,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1401,Z5544,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z6664,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7734,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z578 16),(R Z4958 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1565 29),(R Z5982 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4055 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z5240 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6278,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2784,Z7275,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z239 65),(R Z4591 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2222 107),(R Z6530 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u107 Z3041 107),(R Z7639 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u14 Z471 14),Z4838,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1429 60),Z5613,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,(R (R Z7770 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z611,(R Z4983 u103 103),Z611,Z611⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7013 u40 40) u104 104),Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4199 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5264 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),Z6378,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7370 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4740,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1342,Z1342⟩,⟨(R u60 Z2254 60),(R (R Z6570 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7671 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4881 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1486 93),Z5700,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2473,(R Z6822 u88 88),Z2473,Z2473⟩,⟨Z3491,(R (R Z7803 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5016,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z7121,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4270 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R Z5308 u79 79),Z1186,Z1186⟩,⟨Z2140,(R (R Z6420 u40 40) u104 104),Z2140,Z2140⟩,⟨(R (R Z2890 u88 88) u104 104),Z7532,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4780 u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1362,Z5441,Z1362,Z1362⟩,⟨Z2286,(R (R Z6610 u40 40) u104 104),Z2286,Z2286⟩,⟨Z3207,(R (R Z7706 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u107 Z554 107),(R Z4933 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1504 29),Z5772,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3551,Z7830,Z3551,Z3551⟩⟩,⟨⟨Z883,(R (R (R Z5193 u20 20) u79 79) u84 84),Z883,Z883⟩,⟨(R u107 Z1811 107),Z6148,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (R Z7151 u40 40) u64 64) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,(R (R (R Z5198 u20 20) u79 79) u84 84),Z926,Z926⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z7160,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z159,(R (R (R Z4282 u20 20) u84 84) u103 103),Z159,Z159⟩,⟨Z1194,(R (R Z5317 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2152,Z6434,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R (R Z7541 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,(R (R Z4787 u20 20) u84 84),Z354,Z354⟩,⟨Z1380,(R Z5473 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R Z6620 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7712,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,(R (R Z4942 u20 20) u84 84),Z567,Z567⟩,⟨(R u29 Z1509 29),Z5812,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6871,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,(R Z7841 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),(R Z5223 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1860,Z6222,Z1860,Z1860⟩,⟨Z2770,Z7254,Z2770,Z2770⟩⟩,⟨⟨(R Z190 u84 84),Z4450,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1224 u20 20),(R (R Z5345 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2182,Z6498,Z2182,Z2182⟩,⟨Z2992,(R (R Z7605 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z406,Z4809,Z406,Z406⟩,⟨Z1408,(R Z5564 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6694,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R (R Z7743 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z584 16),Z4967,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1580 93),(R (R Z5998 u40 40) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R Z5249 u79 79),Z1101,Z1101⟩,⟨(R Z1946 u40 40),Z6352,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2796 63),(R Z7291 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4635 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1323,(R (R Z5369 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u107 Z2231 107),Z6542,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3056 60),(R Z7645 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z488,Z4850,Z488,Z488⟩,⟨Z1445,Z5643,Z1445,Z1445⟩,⟨(R Z2381 u78 78),Z6757,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3451,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z616 u80 80),Z4992,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6048,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z7020,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4219 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z5280 u79 79),Z1148,Z1148⟩,⟨(R Z1998 u40 40),Z6390,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2844,(R (R (R Z7376 u40 40) u64 64) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z309,Z4747,Z309,Z309⟩,⟨Z1349,(R (R Z5401 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u60 Z2262 60),Z6582,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7684 u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z533,(R (R (R Z4921 u20 20) u79 79) u84 84),Z533,Z533⟩,⟨(R u93 Z1491 93),Z5715,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6832,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3501,(R (R Z7808 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5025,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1761,(R Z6098 u64 64),Z1761,Z1761⟩,⟨Z2628,(R (R Z7129 u40 40) u104 104),Z2628,Z2628⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5203 u20 20) u79 79) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1832,Z6182,Z1832,Z1832⟩,⟨Z2734,Z7183,Z2734,Z2734⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4295 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z5323 u20 20) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2160,(R Z6446 u64 64),Z2160,Z2160⟩,⟨(R u113 Z2939 113),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z359,(R (R (R Z4791 u20 20) u84 84) u103 103),Z359,Z359⟩,⟨Z1390,Z5522,Z1390,Z1390⟩,⟨(R u109 Z2317 109),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3305,Z7720,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4947 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),Z5954,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),(R (R Z6893 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3585,(R Z7851 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,(R Z3983 u79 79),Z35,Z35⟩,⟨Z1042,(R Z5230 u79 79),Z1042,Z1042⟩,⟨(R Z1867 u104 104),Z6242,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2775,(R (R Z7265 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z194,Z4519,Z194,Z194⟩,⟨Z1254,(R (R Z5353 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2186,Z6512,Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R (R Z7609 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4822,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5593,Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R Z6710 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z595,Z4972,Z595,Z595⟩,⟨(R u16 Z1623 16),Z6012,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),Z6989,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4091 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5254 u79 79),Z1114,Z1114⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨(R u63 Z2807 63),(R Z7341 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z277,Z4715,Z277,Z277⟩,⟨Z1330,(R (R Z5375 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u107 Z2236 107),Z6550,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3066 60),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z500,Z4855,Z500,Z500⟩,⟨(R (R Z1463 u84 84) u124 124),Z5658,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6774,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3456,(R Z7786 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5002,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4247 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,(R (R Z5287 u79 79) u103 103),Z1158,Z1158⟩,⟨Z2083,(R Z6398 u64 64),Z2083,Z2083⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7504 u40 40) u88 88) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z320,(R Z4770 u79 79),Z320,Z320⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨(R u107 Z2272 107),Z6590,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3183 u61 61),(R Z7696 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z537 u43 43),(R Z4925 u79 79),(R Z537 u43 43),(R Z537 u43 43)⟩,⟨(R u93 Z1495 93),Z5721,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),Z6842,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u16 Z794 16),(R Z5032 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1772,Z6118,Z1772,Z1772⟩,⟨Z2660,Z7138,Z2660,Z2660⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R Z5209 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1846,Z6194,Z1846,Z1846⟩,⟨Z2748,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z174,(R (R Z4306 u20 20) u84 84),Z174,Z174⟩,⟨Z1205,(R (R Z5330 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2170,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2170,Z2170⟩,⟨(R u60 Z2958 60),(R Z7576 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z367 16),Z4799,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6644,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7727,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4955,Z575,Z575⟩,⟨Z1553,Z5968,Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R (R Z6951 u40 40) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z5236 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R (R Z6264 u40 40) u104 104),Z1871,Z1871⟩,⟨Z2781,(R (R Z7269 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z4547,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2219 107),Z6522,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7636 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z455,Z4829,Z455,Z455⟩,⟨(R u60 Z1420 60),Z5604,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6726,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨(R Z1654 u88 88),Z6020,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4190 u20 20) u79 79) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R (R Z5260 u79 79) u103 103),Z1139,Z1139⟩,⟨Z1969,(R (R Z6370 u40 40) u104 104),Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7362 u40 40) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z292,Z4737,Z292,Z292⟩,⟨Z1336,(R (R Z5383 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u107 Z2240 107),Z6562,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4872,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5676,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2435,(R Z6819 u88 88),Z2435,Z2435⟩,⟨Z3465,(R (R Z7800 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z5008,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z7115 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4260 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1170,(R Z5294 u79 79),Z1170,Z1170⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6414,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2871,Z7517,Z2871,Z2871⟩⟩,⟨⟨Z332,(R (R Z4776 u79 79) u103 103),Z332,Z332⟩,⟨Z1358,(R Z5435 u103 103),Z1358,Z1358⟩,⟨Z2279,(R (R Z6604 u40 40) u104 104),Z2279,Z2279⟩,⟨Z3198,Z7702,Z3198,Z3198⟩⟩,⟨⟨Z546,(R (R Z4929 u79 79) u103 103),Z546,Z546⟩,⟨(R u93 Z1499 93),Z5736,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,Z7821,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5040,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u43 43),(R (R Z6138 u40 40) u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2677 u84 84),(R (R Z7147 u40 40) u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z5217 u79 79),Z979,Z979⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,⟨Z2757,Z7245,Z2757,Z2757⟩⟩,⟨⟨Z182,Z4350,Z182,Z182⟩,⟨Z1215,(R (R Z5336 u20 20) u84 84),Z1215,Z1215⟩,⟨Z2177,(R Z6480 u88 88),Z2177,Z2177⟩,⟨Z2979,Z7591,Z2979,Z2979⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4804,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1402,(R Z5551 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z6668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z579,Z4959,Z579,Z579⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5986,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2527 49),(R Z6975 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4056 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R Z5242 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),Z6280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7279,Z2785,Z2785⟩⟩,⟨⟨Z244,Z4595,Z244,Z244⟩,⟨Z1304,(R (R Z5364 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u107 Z2223 107),Z6534,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u107 Z3045 107),(R Z7640 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u14 Z472 14),Z4840,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1432 60),Z5620,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2358 109),(R Z6747 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3385,(R (R Z7771 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z612 u80 80),Z4984,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6030,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4203 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z5266 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),Z6382,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7371 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z4742,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1344,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1344,Z1344⟩,⟨(R u60 Z2256 60),(R (R Z6572 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7675 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z512,Z4885,Z512,Z512⟩,⟨(R u93 Z1487 93),Z5708,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u104 104),(R Z6823 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3495,(R (R Z7804 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u16 Z785 16),Z5017,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,Z6086,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7122,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4272 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R (R Z5313 u20 20) u84 84),Z1187,Z1187⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨(R (R Z2891 u88 88) u104 104),Z7533,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4782 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨(R Z2294 u124 124),(R (R Z6612 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3208,(R (R Z7707 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u107 Z558 107),(R Z4935 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1505 29),Z5784,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3563,(R Z7831 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z900,(R (R (R Z5194 u20 20) u79 79) u84 84),Z900,Z900⟩,⟨(R Z1814 u103 103),Z6150,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,Z7152,Z2681,Z2681⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29750 ok29750)
