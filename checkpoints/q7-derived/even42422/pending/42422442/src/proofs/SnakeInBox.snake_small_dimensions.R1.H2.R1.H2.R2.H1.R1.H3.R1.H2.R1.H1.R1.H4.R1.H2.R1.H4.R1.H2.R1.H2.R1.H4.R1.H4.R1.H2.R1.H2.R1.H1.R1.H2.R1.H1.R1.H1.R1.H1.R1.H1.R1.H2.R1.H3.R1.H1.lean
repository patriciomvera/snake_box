import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s37125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 972867688861040652) (lf 57349)) (node (lf 999903581552459918) (lf 8855220860888101011472) (lf 9003056044246666379320) (lf 999903581552459918)) (node (lf 499765) (lf 1008900880974069804) (lf 499765) (lf 499765)) (node (lf 123709890961617) (lf 16845668388) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155085) (lf 3162451) (lf 9002749780780306956310) (lf 1155085)) (node (lf 15772000427) (lf 810731500642664472) (lf 1108019663248212084) (lf 15772000427)) (node (lf 127008023044231) (lf 954862082686812212) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 108862053597232) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731948684) (lf 774698305241579536) (lf 14497136710) (lf 9731948684)) (node (lf 91882494649641645491191824) (lf 7822284264148849655836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843385361) (lf 1008923970718318664) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312604388730732592) (lf 1071971070926241872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100615582834823) (lf 5235081283) (lf 9076626837863919976486) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 105563719991326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 17181925384) (lf 118211661586583) (lf 118211661586583)) (node (lf 25502318700) (lf 1107976775717404680) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 872488965) (lf 3309875) (lf 972868788506902542) (lf 872488965)) (node (lf 810742502000967812) (lf 8265006115321614434320) (lf 1153035866970128452) (lf 810742502000967812)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 16846225512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3440987) (lf 91270471270436) (lf 95118293082253)) (node (lf 130303739125925) (lf 963853888912998424) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532530700077023300) (lf 864791189114060854) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 1130511270958104632) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 85767007789084) (lf 15973679214) (lf 46731190509587)) (node (lf 93091568025198314593337380) (lf 10469605404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 16107044940) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 14227767363) (lf 1153052357631524902) (lf 1253401)) (node (lf 3825639449) (lf 8265105202209998159902) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 1130531059214909452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227907) (lf 140749836845064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1153052356020912142) (lf 1543577607)) (node (lf 1035927981531652258) (lf 123154966773776) (lf 1153035867104346182) (lf 1035927981531652258)) (node (lf 106115624304824) (lf 954858784151928878) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 891802896575283236) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863667727) (lf 3359079) (lf 127554489745446) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 7895918118056491204636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 8265105215404137693238) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 118760410406980) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 117108525703317) (lf 810742495423397932) (lf 6789149506826970382372) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 6715389548831227346974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 85221546491912) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852433461) (lf 882787994900283400) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850667668) (lf 6420169578360718196752) (lf 1062963868517138480) (lf 972878684850667668)) (node (lf 499763) (lf 810742496027377708) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1044920335231418382) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 1062963868517138440) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677795335) (lf 3424585) (lf 1098997066267262996) (lf 1677795335)) (node (lf 7046832165) (lf 86871619387416) (lf 8781695128555888640080) (lf 7046832165)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3424633) (lf 107764488110136) (lf 9346855575561)) (node (lf 4362477615) (lf 7895990175650529263644) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434573) (lf 12885540928) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407344877742) (lf 138003206422598) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 11677319203) (lf 1044953871812460580) (lf 47830836387863)) (node (lf 101717107957911) (lf 7822230222052832739358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 138001863180296) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 16375513096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 121506572181645) (lf 86871082516496) (lf 140753461166128) (lf 121506572181645)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 1130517865612050452) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 1108016358136594440) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1153055654421626892) (lf 1106053)) (node (lf 352291) (lf 810727102864588816) (lf 1153055657374416952) (lf 352291)) (node (lf 12953559221) (lf 8265096202707324796972) (lf 12953559221) (lf 12953559221)) (node (lf 9445746397716005191888) (lf 1269808) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 24740957921293) (lf 3375445) (lf 1153022669743390742) (lf 24740957921293)) (node (lf 1417261) (lf 7822239225953552613400) (lf 1153051262549065832) (lf 1417261)) (node (lf 1035945575395639430) (lf 12080218164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860263) (lf 127553751547952) (lf 860263) (lf 860263))) (node (node (lf 13959831692) (lf 954842291477438480) (lf 134153707094086) (lf 13959831692)) (node (lf 12282405043) (lf 105563585773596) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461164236816) (lf 16107044936) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363561) (lf 1130538760359821392) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 5235114051) (lf 1153029267886997542) (lf 118208171532435)) (node (lf 3825655861) (lf 10603790366) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 9395462156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914994790460) (lf 114354578391048) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 1044913185855242254) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1080943082922901520) (lf 1108004268743245892) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 16375832692) (lf 1876163) (lf 1876163))) (node (node (lf 774698310208405636) (lf 3318163) (lf 114360215797796) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 116558433779736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1130517868027969592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509573) (lf 1080949679992627228) (lf 129757942218856) (lf 46731190509573)) (node (lf 101716973740181) (lf 10469621788) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 14362001486) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 9395339272) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 15033172035) (lf 118759604289584) (lf 31337759285257)) (node (lf 466969) (lf 6641611587432091074604) (lf 466969) (lf 466969)) (node (lf 778323) (lf 140747891376140) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 1062957271447273480) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 9932505108) (lf 4764852231)) (node (lf 3288653861) (lf 6420169582758764707864) (lf 140751985492038) (lf 3288653861)) (node (lf 140750441922744) (lf 11677564974) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3342701) (lf 17181229094) (lf 87420906365063)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124496039062568972) (lf 105558217130048) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307833233580) (lf 1062957274601717828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626117) (lf 94563100622883) (lf 828752495148138532) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 7822194193255813709854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 137998775795720) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416615636) (lf 1098960780235292680) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 237595) (lf 702640711941718032) (lf 129756868476976) (lf 237595)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 140754333843470) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 140751447654408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899151881) (lf 3375437) (lf 90170020102166) (lf 4899151881)) (node (lf 3825606665) (lf 774702704026288152) (lf 1153051260938453072) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1062940781927301158) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3187075) (lf 127555697705016) (lf 44531361898505)) (node (lf 62126769446959) (lf 810733699934355484) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523123217) (lf 117660629778496) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946225) (lf 1130533262130511942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650327047) (lf 12080144436) (lf 1153049058962374692) (lf 30238650327047)) (node (lf 135802505339063) (lf 7084369466302363254814) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 138002668584968) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 828752495148040200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 7084324422609508073488) (lf 7674728341350577111096) (lf 990895282651873420)) (node (lf 2056371) (lf 94563100852268) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 738675561106538518) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 78074720927756) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 114358739402766) (lf 1597573)) (node (lf 1400995) (lf 7084369458605781860368) (lf 9002902928456405270596) (lf 1400995)) (node (lf 12685058205) (lf 8855401020266358947884) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564909264) (lf 13154607172) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 42334217805837) (lf 3539285) (lf 7674737329858134196246) (lf 42334217805837)) (node (lf 59926672416805) (lf 8265006119719660945432) (lf 1153056760107286632) (lf 59926672416805)) (node (lf 40136939708425) (lf 8265096207105371308084) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 130852286480432) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013707411) (lf 702645109250031640) (lf 127557308317776) (lf 12013707411)) (node (lf 16308953267) (lf 963856087936204828) (lf 16308953267) (lf 16308953267)) (node (lf 16107839632) (lf 639052) (lf 16107839632) (lf 16107839632)) (node (lf 132507057856721) (lf 138005085618292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782210711) (lf 131948912148547) (lf 1044953871946678310) (lf 118209782210711)) (node (lf 3825655833) (lf 1008893184392658974) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 747682759690207244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248813248) (lf 134148203610120) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7305739393590442262542) (lf 10000375941)) (node (lf 6912598055) (lf 9664299024) (lf 1153049061109858372) (lf 6912598055)) (node (lf 11806208975238779568176) (lf 7896071250339426730030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 2097307) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3473761) (lf 134151425392676) (lf 1171471)) (node (lf 1062952877763625100) (lf 123155503644696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128656485138570) (lf 12214435894) (lf 128656485138570) (lf 128656485138570)) (node (lf 7584194637) (lf 1071957876786708536) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840616371454885892) (lf 86866250981406) (lf 17181769832) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 8855401042256591503444) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577880243) (lf 747675606019325960) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038683667202056) (lf 6420151563962208682000) (lf 891820483057057840) (lf 1261038683667202056)) (node (lf 106115288703129) (lf 7822203208151649861676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297153620230170) (lf 747682759824424974) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3547567) (lf 936857579513495560) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79187223900077411688054791) (lf 3162439) (lf 127553281785876) (lf 79187223900077411688054791)) (node (lf 3825606695) (lf 702645109854011416) (lf 9076870049835984470086) (lf 3825606695)) (node (lf 614467) (lf 11677581358) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 137999849750566) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3309935) (lf 13959299120) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 7895981168451274506268) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 105558351380544) (lf 61028331806735) (lf 61028331806735)) (node (lf 61029808201775) (lf 1130537660042870852) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 6641530511650192507012) (lf 954857684640227372) (lf 1071946878650023972) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 6641611579735509680158) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 137999715434504) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 12348489736) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 6346391609265000529936) (lf 17181638704) (lf 1269907)) (node (lf 11584834534455200006170) (lf 819749695013699628) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 85222083657748) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 135254426697736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033271307) (lf 3490125) (lf 108861718052886) (lf 5033271307)) (node (lf 10920940896786177097736) (lf 94568200896536) (lf 1153056758496673872) (lf 10920940896786177097736)) (node (lf 125357547602052) (lf 7822284277342989189172) (lf 125357547602052) (lf 125357547602052)) (node (lf 108203214782563847118569510) (lf 1098969578946330662) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 44533509398541) (lf 3416479) (lf 108864805060676) (lf 44533509398541)) (node (lf 7583703085) (lf 98966515908636) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 5235114056) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 1130538759688732742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517438318590189256710) (lf 105558217089088) (lf 936839987327270950) (lf 84023517438318590189256710)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 138004279394312) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815033) (lf 140748494503944) (lf 7986815033) (lf 7986815033))) (node (node (lf 10551960965571011592206) (lf 8855211853688846254096) (lf 972886383511781432) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 1080958476085690412) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 1130504671606538262) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 9395634188) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 134149948997646) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 100065222246416) (lf 8707800059272789360708) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 1769499) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3473751) (lf 1153049058022850582) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 10201137176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 8855446060660679245876) (lf 57729796874309) (lf 57729796874309)) (node (lf 16108036326) (lf 17180262427) (lf 16108036326) (lf 16108036326))) (node (node (lf 14161436819) (lf 954846689523949592) (lf 135253889826896) (lf 14161436819)) (node (lf 64324987412501) (lf 954848888547278876) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 1080981565829988428) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 1130534363923857512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026205551489900690) (lf 639043) (lf 9003056034351061729318) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1008893184392675358) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509721) (lf 882790748511567884) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 936849882931986440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 972886380693209102) (lf 13221666949)) (node (lf 100617059360903) (lf 8265096187314162008080) (lf 1153055658179723332) (lf 100617059360903)) (node (lf 1441187619047669808) (lf 95662612480046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 137999715532836) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 3162467) (lf 101166210285606) (lf 43432789811215)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 7896161326730020814902) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 891820488761327684) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626131) (lf 1008893184392585246) (lf 135255903092846) (lf 99516339626131)) (node (lf 134702591025301) (lf 123155772080156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1531287650685190164) (lf 8855446079352376918102) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 958579) (lf 1044913185854963720) (lf 958579) (lf 958579))) (node (node (lf 119309428007061) (lf 7822104113566684741648) (lf 936857579513495600) (lf 119309428007061)) (node (lf 101717040857240) (lf 95669054717996) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056413) (lf 828747553117241358) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1107994367903711240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 17181081620) (lf 11208417415)) (node (lf 7046897703) (lf 6346391613663047041048) (lf 1044953874765250640) (lf 7046897703)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130511269750145062) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908618) (lf 3482023) (lf 15972810800) (lf 783713206245908618)) (node (lf 3288719405) (lf 6715398554930970476572) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 12885524544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436268774) (lf 140754334285892) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 9002839860469435924516) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 95668115193886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 16844718088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 1769480) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279055281468424212) (lf 7084261372214724771856) (lf 140753058463792) (lf 1279055281468424212)) (node (lf 1548443) (lf 8264961094718503436332) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 882790749048438804) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1108013059601661960) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624254603) (lf 3457359) (lf 129752439291926) (lf 13624254603)) (node (lf 3154485291) (lf 8264925054926368129048) (lf 140753059381352) (lf 3154485291)) (node (lf 56630687948871) (lf 98961147363380) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 101165472088112) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 3539325) (lf 129755526299716) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 8855256896282189807644) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 131948912164936) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 1130531063778312272) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 12885450816) (lf 140748628820006) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 138004682096648) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105719864) (lf 936839987327189000) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 105014031999119) (lf 783705504831881232) (lf 1098997068683182136) (lf 105014031999119)) (node (lf 4362575901) (lf 963864884029259820) (lf 4362575901) (lf 4362575901)) (node (lf 23623114832) (lf 1044920335768289302) (lf 23623114832) (lf 23623114832)) (node (lf 3473695) (lf 127552744914956) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 118756651433996) (lf 90117)) (node (lf 8191210140077751713934) (lf 95667175669776) (lf 1153049060304551992) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 1080958476085739564) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 11141341222) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42332338626571) (lf 3195219) (lf 1098960780235505686) (lf 42332338626571)) (node (lf 11745452171) (lf 8264952076524132401176) (lf 140753864687732) (lf 11745452171)) (node (lf 126458200121538) (lf 963869282075770932) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781927) (lf 138001997414448) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358941237388) (lf 79169669586960) (lf 127556637229126) (lf 114358941237388)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 14362001480) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 1130534362313244752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879239) (lf 116553870278723) (lf 1153022670817132582) (lf 118207768879239)) (node (lf 1515577) (lf 86866519457822) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 698136016963354636) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914994790460) (lf 140748628738056) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 8560036925811680657422) (lf 2483101701)) (node (lf 1026919682631049378) (lf 8855301925681393827856) (lf 1044953873959944260) (lf 1026919682631049378)) (node (lf 12953575607) (lf 7084369475098456277038) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3473755) (lf 11006246948) (lf 95118293049477)) (node (lf 130303739125901) (lf 10201186328) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101424440460528091144) (lf 864791189248278582) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726059) (lf 891813891691561016) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 85767142006812) (lf 16376332404) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 963856087936253980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1080980466318344270) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1099009161364930670) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 14362001443) (lf 9076897053841562697766) (lf 13745439023113)) (node (lf 4362543129) (lf 117658348077086) (lf 4362543129) (lf 4362543129)) (node (lf 119311374647448) (lf 1062934733606715404) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260675) (lf 891820483057057800) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 9076897040647423164430) (lf 2617319431)) (node (lf 1035923583015338118) (lf 131951059927056) (lf 1044953874094161990) (lf 1035923583015338118)) (node (lf 1153027620231151800) (lf 963865983540887598) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1130512369127571492) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723237347941498886) (lf 3178861) (lf 130853024677926) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 8264852999531353325596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531386436) (lf 117659958689846) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080994218402152620) (lf 138003206406212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516071190661) (lf 864785690750451747) (lf 972868789983297572) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 7084324430306089467934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 137998104625160) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 891795194289242120) (lf 7852433461) (lf 7852433461))) (node (node (lf 118759605084310) (lf 6641530507245635469328) (lf 1071971067906097200) (lf 118759605084310)) (node (lf 499755) (lf 810742496161595436) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1071971067906097160) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1677860873) (lf 3457353) (lf 140751985082388) (lf 1677860873)) (node (lf 3825508361) (lf 6420241640352802766872) (lf 9076843033735778336848) (lf 3825508361)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 118758397141030) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854093) (lf 3449251) (lf 108863999754296) (lf 26939175854093)) (node (lf 3288719377) (lf 95667980976156) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 8265096213702441074752) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 1044943975603830854) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 11677491246) (lf 1062968270321975332) (lf 47832447000599)) (node (lf 135802102669491) (lf 7896017198347805163550) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 108862053597192) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259798) (lf 16509747208) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 846763051944411276) (lf 6420241635954756255760) (lf 140753863868464) (lf 846763051944411276)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 1044920335634071572) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 140753461166088) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 972859992413749262) (lf 1138821)) (node (lf 417827) (lf 7822230214356251344912) (lf 1153056756886061112) (lf 417827)) (node (lf 12953559213) (lf 8855392013067104190508) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 2056240) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143965709) (lf 3391829) (lf 7305793441184017317910) (lf 42333143965709)) (node (lf 26941055131685) (lf 8264961083723387158552) (lf 9076870068527682142312) (lf 26941055131685)) (node (lf 1035945575395639430) (lf 963869282075787316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 138004279394352) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 1008885487811190800) (lf 135253218738246) (lf 1543675923)) (node (lf 12148170899) (lf 85767007830044) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 117653516173388) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 140754334384208) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 116553870311491) (lf 7674737338654227218470) (lf 118209782145171)) (node (lf 4362543159) (lf 86866653708318) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 10403020812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419248833) (lf 14495907848) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 1071934784022118414) (lf 2483200005)) (node (lf 1368103) (lf 9664266256) (lf 140751985475652) (lf 1368103)) (node (lf 12819292319) (lf 100067235512366) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131))) (node (node (lf 774704907479523466) (lf 3375457) (lf 127554355527716) (lf 774704907479523466)) (node (lf 1062952877763674276) (lf 8265105198911463276568) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181295691) (lf 963870381587365942) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 138003206307896) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 10469531676) (lf 130857453863016) (lf 46732801187861)) (node (lf 99517816152213) (lf 8265096193911231774748) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1080987063388209230) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 118756651139080) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261038683667218452) (lf 16107044931) (lf 1062950674377408560) (lf 1261038683667218452)) (node (lf 106115288719541) (lf 7084333445201925619756) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 140754333827084) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 1098986069003108360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 101165002326036) (lf 2617434119)) (node (lf 3825524773) (lf 6715317487938654404632) (lf 8707908146763358076998) (lf 3825524773)) (node (lf 140750441906360) (lf 963865983540903982) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 1107975678689460260) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387271) (lf 3162479) (lf 12348489776) (lf 96216999387271)) (node (lf 131403384938639) (lf 774704902915325980) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531337228) (lf 105558351347776) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131957302001836) (lf 1130533261996294212) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 117108525670533) (lf 94568939356204) (lf 118758262046756) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 7895981169550786134046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 1269768) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615604) (lf 11006148616) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 253979) (lf 7822122127965194256400) (lf 130856380121136) (lf 253979)) (node (lf 516123) (lf 8855247897879028072492) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 9932333076) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 127557845188616) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 91269531746326) (lf 79791760533807327459983364)) (node (lf 7046897713) (lf 7895981166252251250712) (lf 1153052360450097232) (lf 7046897713)) (node (lf 125908377182341) (lf 100067638165556) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 1130533259983028262) (lf 7986798663) (lf 7986798663))) (node (node (lf 44533509398543) (lf 3219847) (lf 134152767569976) (lf 44533509398543)) (node (lf 62125695688721) (lf 810733700068573212) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 8855446067257749012544) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 1130534361642156102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836371463) (lf 954863182198366262) (lf 9003074047650059616292) (lf 47830836371463)) (node (lf 101717107859607) (lf 819741998432305182) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 14496784392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 135805122822326) (lf 118758261948424) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8117414155484147122316) (lf 774698305845559312) (lf 972885284000137272) (lf 8117414155484147122316)) (node (lf 1400987) (lf 94563235069996) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 747682760361295894) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 972855594232954892) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 14496677902) (lf 1138823)) (node (lf 1466531) (lf 819734301850910736) (lf 9076689904751377694788) (lf 1466531)) (node (lf 12684992669) (lf 117659287601196) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430691536) (lf 16845930564) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 972891878788300822) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 105563317338136) (lf 1153052362329145452) (lf 59926672416781)) (node (lf 57729796874311) (lf 116560312827956) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582820) (lf 138004682096688) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 819738698689306648) (lf 129756331606096) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 1080949679992668188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430928) (lf 1008922871206674508) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419347153) (lf 1062977065811017832) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782145159) (lf 622659) (lf 1071975469710950438) (lf 118209782145159)) (node (lf 466999) (lf 10603823134) (lf 466999) (lf 466999)) (node (lf 9076798001593970114710) (lf 85221546786828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 17180262408) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 7674674275065304383502) (lf 11074117765)) (node (lf 30239724199943) (lf 1008885487811280912) (lf 1153051260133146692) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 8265006131814288850990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 2097403) (lf 1892515) (lf 1892515))) (node (node (lf 17043571204107) (lf 3490145) (lf 135250937036836) (lf 17043571204107)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 963870381587415094) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 1130534360702631992) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657363) (lf 86866519416862) (lf 134156257230956) (lf 86321931657363)) (node (lf 103916265447573) (lf 8855401011470265925660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 117661971955796) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16309182643) (lf 78068546912264) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 6641512492847125954576) (lf 936856480001851440) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7895990184446622285868) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 3522823) (lf 118760543928328) (lf 3522823) (lf 3522823)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 129752305074196) (lf 10134610055)) (node (lf 3288653833) (lf 7895909108658213191704) (lf 1153052359779008582) (lf 3288653833)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 828753601303609382) (lf 16443613413) (lf 16443613413))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 1769520) (lf 6420178585566483398790)) (node (lf 1071961176664260750) (lf 8855211860285916020764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 954868679756578880) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 1107993270875504708) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822122132367603810436) (lf 1008900880973979692) (lf 140748494602276) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 91269867290632) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705476960436) (lf 13153894408) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1269899) (lf 6420178585559972954128) (lf 1062977062656868400) (lf 1269899)) (node (lf 1564861) (lf 819749695416352812) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 137998641790996) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 17181638664) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033287691) (lf 3539277) (lf 114359276273686) (lf 5033287691)) (node (lf 10920940896786848202760) (lf 6641611576436974796824) (lf 1062977069904658536) (lf 10920940896786848202760)) (node (lf 1026937276495052932) (lf 7896071253637961613364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 1107976778201088038) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 3441021) (lf 114362363281476) (lf 44533509398537)) (node (lf 35737416605713) (lf 7084369465202851627036) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 116553870311496) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 140754334302278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517546404981246148614) (lf 105558351282211) (lf 118758396264486) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 864777994706092062) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 129752774836232) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597305) (lf 91262686642184) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960982613777399830) (lf 94567664025616) (lf 1153030368606601272) (lf 10551960982613777399830)) (node (lf 1548349) (lf 11543314476) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 882790749182656534) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359007) (lf 107761535320076) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3326257) (lf 135249460641806) (lf 1204363)) (node (lf 99517413499013) (lf 864770298124697616) (lf 8781587035567761784900) (lf 99517413499013)) (node (lf 4362592287) (lf 6715425586424339398702) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1769627) (lf 827427) (lf 827427))) (node (node (lf 95118293049483) (lf 3490135) (lf 1153052356557783062) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 83568118824984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 123157382692916) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108036324) (lf 17181138992) (lf 16108036324) (lf 16108036324))) (node (node (lf 7748434236364146507923) (lf 10200834072) (lf 17181573200) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 963856087936237596) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 14362001484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837136) (lf 1108013062084804712) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7896026202252887867526) (lf 1597518) (lf 9076843010646034153510) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 10603839518) (lf 4362543157) (lf 4362543157)) (node (lf 123709622493337) (lf 891797947766325260) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 118759604289544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 1153035863346249742) (lf 13221798021)) (node (lf 127005875364007) (lf 116557896908816) (lf 8781587036667273412678) (lf 127005875364007)) (node (lf 1441187618913452080) (lf 95662746697774) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 828752501791981604) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863553039) (lf 3260771) (lf 107763280150566) (lf 43433863553039)) (node (lf 61026184060943) (lf 711654507863588892) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 8265096208204882935862) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670547) (lf 10603749406) (lf 17181818990) (lf 117108525670547)) (node (lf 103915996881045) (lf 131951865233436) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 123159664394326) (lf 119311307530437) (lf 119311307530437)) (node (lf 958565) (lf 140747017928712) (lf 958565) (lf 958565))) (node (node (lf 101165338640532) (lf 83572547584016) (lf 118760543928368) (lf 101165338640532)) (node (lf 105565532897432) (lf 6715425585324827770924) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 882790748645785614) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 140750776483848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 118757188304916) (lf 13355901063)) (node (lf 7046750217) (lf 711652309108768792) (lf 1108004269548552272) (lf 7046750217)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 891803996086911014) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908614) (lf 3539313) (lf 16375513136) (lf 783713206245908614)) (node (lf 35737416622125) (lf 7084333436405832597532) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 954868679756595264) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 936857584546742342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309060) (lf 864786790262095907) (lf 1153022670682914852) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 810734799177547806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 101165472088072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 15570108424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279055281468424204) (lf 711647910793822224) (lf 1071986461069115440) (lf 1279055281468424204)) (node (lf 2056381) (lf 8855256905078282829868) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 891797948303196180) (lf 6510338135) (lf 6510338135)) (node (lf 3375385) (lf 140753058463752) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476787339) (lf 3178833) (lf 130851950936086) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 95667712540696) (lf 1099008065946943596) (lf 90068884478223274941366282)) (node (lf 98530627489893313900199942) (lf 954862082686779444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 138001057775664) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 135253084520516) (lf 10035389090457605750792)) (node (lf 7583834161) (lf 100066027552796) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418129) (lf 639048) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 1062963868517138459) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87421443301511) (lf 5100863523) (lf 7674674288259443916838) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 138005084798984) (lf 119311441649815) (lf 119311441649815)) (node (lf 206715971502136) (lf 118758396182536) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 855771350710796430) (lf 783705505234534416) (lf 1108004267937939512) (lf 855771350710796430)) (node (lf 532541) (lf 1008900880974053420) (lf 532541) (lf 532541)) (node (lf 123710025179345) (lf 1071941933532561430) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490079) (lf 129751768203276) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 1062968268711362572) (lf 90119)) (node (lf 303139) (lf 6715425569931664982032) (lf 9003083065844430651448) (lf 303139)) (node (lf 499757) (lf 11543363628) (lf 499757) (lf 499757)) (node (lf 141302345474257) (lf 16845684774) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 3277139) (lf 972878684648570902) (lf 24740957888523)) (node (lf 15772016811) (lf 98966247473176) (lf 140753998905462) (lf 15772016811)) (node (lf 117661100425350) (lf 1008905279020564532) (lf 117661100425350) (lf 117661100425350)) (node (lf 15503777959) (lf 114359611818032) (lf 15503777959) (lf 15503777959))) (node (node (lf 114358941237388) (lf 79169938022416) (lf 129755660517446) (lf 114358941237388)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1080987063388209224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363565) (lf 1130537660848177232) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782161559) (lf 589891) (lf 7674728331454972461094) (lf 118209782161559)) (node (lf 35737953558581) (lf 86866653675550) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 698139315498287116) (lf 135804653068487) (lf 135804653068487)) (node (lf 25502318652) (lf 107756703318024) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 1153012773601722382) (lf 4630585349)) (node (lf 1026915284114751620) (lf 105562780467216) (lf 1062968272469459012) (lf 1026915284114751620)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 101166076067876) (lf 6346382602072256233604)) (node (lf 130304812884133) (lf 8265096191712208519192) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532530700077006856) (lf 7822284278442500816950) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943819) (lf 1130512370469748792) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 954848888547205148) (lf 16510550134) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 1008892084881047580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 14227767374) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 1130538762373087342) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759301653) (lf 14362001475) (lf 1153056755678101542) (lf 31337759301653)) (node (lf 532537) (lf 123155906297886) (lf 532537) (lf 532537)) (node (lf 123159866687640) (lf 1071941932861472780) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293443) (lf 118760409694216) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 82473304375316) (lf 4764803079)) (node (lf 1035927981061849222) (lf 5829873772398985314328) (lf 1062968272603676742) (lf 1035927981061849222)) (node (lf 1153027620231151800) (lf 1008901980485681198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3195245) (lf 134151559610406) (lf 87420906365067)) (node (lf 96218744414351) (lf 86871887822876) (lf 96218744414351) (lf 96218744414351)) (node (lf 12248998395249496195084) (lf 123157516910646) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080994218402152620) (lf 1044942876092203076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235077) (lf 864785690951942188) (lf 8560036937906308562980) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 774706002426953758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237829) (lf 85221680726024) (lf 121510599237829) (lf 121510599237829)) (node (lf 134706483601589) (lf 936831191234035720) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118759605084308) (lf 6715317483540607893520) (lf 140751447654448) (lf 118759605084308)) (node (lf 499739) (lf 7822230229749414133804) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 1098992666072973320) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 1153049057888632852) (lf 40133852274697)) (node (lf 7046897701) (lf 7084324427007554584600) (lf 1153049061915164752) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 7084369478396991160372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 3506553) (lf 114361557975096) (lf 44531361898509)) (node (lf 7583703087) (lf 7084360458003596869660) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 116561118134336) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1130531063107223622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650327059) (lf 98961147322420) (lf 8707908128071660404772) (lf 30238650327059)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 138001997414408) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805928259766) (lf 2097160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 990878240020267148) (lf 6641602564839673528336) (lf 140753998102576) (lf 990878240020267148)) (node (lf 1466539) (lf 8855301941074556616748) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 1071941933398343700) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 140753863868424) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 91268994875406) (lf 1204357)) (node (lf 1351843) (lf 8264952072126085890064) (lf 972886384317087812) (lf 1351843)) (node (lf 12953559197) (lf 116559775957036) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 16845832248) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217707533) (lf 3424597) (lf 7674728322658879438870) (lf 42334217707533)) (node (lf 59926403964941) (lf 100065759117336) (lf 1153052362060709992) (lf 59926403964941)) (node (lf 44535120453701) (lf 1008905279020580916) (lf 44535120453701) (lf 44535120453701)) (node (lf 925801) (lf 129752774836272) (lf 925801) (lf 925801))) (node (node (lf 3422724115) (lf 1080943082922860560) (lf 17181491270) (lf 3422724115)) (node (lf 16308936883) (lf 85767142047772) (lf 16308936883) (lf 16308936883)) (node (lf 16107962577) (lf 123151745400908) (lf 16107962577) (lf 16107962577)) (node (lf 141303419363537) (lf 127557845606504) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615985488007) (lf 117660831105100) (lf 8707800042780114944038) (lf 100615985488007)) (node (lf 35737953558553) (lf 954849988058906654) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 16845471756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944352) (lf 127550328537096) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 1098956382188994574) (lf 4630683653)) (node (lf 3691372583) (lf 1008885487811264528) (lf 8707908145663846449220) (lf 3691372583)) (node (lf 12819226783) (lf 864786791067549742) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3408225) (lf 129753378816036) (lf 774704907278172292)) (node (lf 1062944631225090188) (lf 117657945423896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99740291179273090748661770) (lf 12214403126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194667) (lf 1044936279022436408) (lf 7584194667) (lf 7584194667))) (node (node (lf 83417800140907063963435012) (lf 878296495940796446) (lf 134155988795496) (lf 83417800140907063963435012)) (node (lf 134702322573477) (lf 8855392004271011168284) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 15033172046) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 140746883694600) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 5756068777307456864272) (lf 1098979471933243440) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 783720898263105580) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 698139315632504846) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 1107993268392067080) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 114359142055956) (lf 4764917767)) (node (lf 2617548809) (lf 7084252369413516525592) (lf 9076843028238220197958) (lf 2617548809)) (node (lf 565315) (lf 1008901980485697582) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 140748495478820) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 3244399) (lf 13153894448) (lf 96217938927759)) (node (lf 855780147877691534) (lf 774704903049543708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806791) (lf 1008911876090298432) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1071964473856475204) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 107213927055404) (lf 1044925280483147812) (lf 117110136348821)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 2056200) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416484532) (lf 11140382728) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1286299) (lf 8264843985735028801552) (lf 134154915053616) (lf 1286299)) (node (lf 417835) (lf 98967589650476) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 10403086356) (lf 1663131) (lf 1663131)) (node (lf 3408145) (lf 129756868476936) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006739467) (lf 3440973) (lf 10066722838) (lf 1006739467)) (node (lf 7046832137) (lf 8264916047727113371672) (lf 9076897076931306881104) (lf 7046832137)) (node (lf 125358554259650) (lf 864790089602433076) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798631) (lf 1071947981182058534) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175837705) (lf 3375485) (lf 135252279214136) (lf 26939175837705)) (node (lf 4362477613) (lf 7896017197248293535772) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412305) (lf 123158187999296) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913457) (lf 1098987171132375110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447049751) (lf 12214255651) (lf 1153055656032239652) (lf 47832447049751)) (node (lf 135802102669479) (lf 8264961087021922041886) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996332616565440534) (lf 16846094344) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913385) (lf 1062939679260966920) (lf 7986913385) (lf 7986913385))) (node (node (lf 1302559) (lf 774698305979777040) (lf 1153029269094957112) (lf 1302559)) (node (lf 2056363) (lf 954857684640268332) (lf 2056363) (lf 2056363)) (node (lf 123160269340830) (lf 85222217875478) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473693) (lf 81373255860236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 129751902421006) (lf 1204359)) (node (lf 1351717) (lf 819734302119346192) (lf 1153030369411907652) (lf 1351717)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 1098997066401480726) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 954846689523990552) (lf 1153055660864077932) (lf 59926403915789)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 138005084799024) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 83567716098072) (lf 130855843250256) (lf 12013723795)) (node (lf 1482805) (lf 10469572636) (lf 1482805) (lf 1482805)) (node (lf 131956429430928) (lf 14227767372) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419314385) (lf 1130533264412213352) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 123151745400899) (lf 1108004266729979942) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 954849988058923038) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509781) (lf 137998104920076) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303352131776) (lf 882806686598234120) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 8560117990604973473806) (lf 13221601413)) (node (lf 56628540203047) (lf 1080943082922950672) (lf 9076870048736472842308) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 8855301942174068244526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226311) (lf 3514795) (lf 17181212708) (lf 25839664226311)) (node (lf 26941189349415) (lf 6346391615862070296604) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 1008906378532208694) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1130538758749208632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 86866653634590) (lf 135255768875116) (lf 99516071190675)) (node (lf 101716973625493) (lf 117658213859356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287650685304852) (lf 123159530176596) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9224480056519836713138) (lf 828740400519954440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507029) (lf 684626313297985552) (lf 118760409694256) (lf 119307280507029)) (node (lf 105565532897460) (lf 8264925065921484406828) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 85221681004558) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 1044943972181000200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 134150351650836) (lf 11208351879)) (node (lf 7046832167) (lf 8264843990133075312664) (lf 9076897071433748742214) (lf 7046832167)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1130504672680280102) (lf 15906676933) (lf 15906676933))) (node (node (lf 711647915559436422) (lf 3408241) (lf 15570108464) (lf 711647915559436422)) (node (lf 1071961176664227982) (lf 94568469331996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 963875879145537600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 1130538759554515012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957885309074) (lf 1080958476085649452) (lf 8560118002699601379364) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 137999849668616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 13288128520) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 6641539514444890226704) (lf 1071984262045827120) (lf 1286173)) (node (lf 1548467) (lf 7822239236948668891180) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 828747553519894548) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 1062977062656868360) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 14496743446) (lf 9597722763)) (node (lf 10920940896786848186376) (lf 6715398552731947221016) (lf 1099005866923688040) (lf 10920940896786848186376)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 140748629696550) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035244958226898321416) (lf 3473789) (lf 14497120324) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 7822239228152575868956) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388905489) (lf 131948912148552) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 138003206504528) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421443301523) (lf 1008911876090257472) (lf 1098969576328527910) (lf 87421443301523)) (node (lf 135801968320663) (lf 864777994974527518) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881991) (lf 138004547862536) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 828753594659684360) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10551960982613777399822) (lf 6715398548333900709904) (lf 1044953873154637880) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 94563235102764) (lf 4362575925) (lf 4362575925)) (node (lf 23623114846) (lf 891797948437413910) (lf 23623114846) (lf 23623114846)) (node (lf 3408159) (lf 114358605185036) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 17181032462) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 864770298527350800) (lf 9002947964452679057476) (lf 125906229502117)) (node (lf 4228309039) (lf 7896017207143898185774) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 2056408) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3359067) (lf 9076897045045469675542) (lf 86321394720901)) (node (lf 90673421238057828838834188) (lf 963853888912982040) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259970569) (lf 131953475846196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 17181925424) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 10201096216) (lf 15571026024) (lf 1220629)) (node (lf 64325255864341) (lf 1008892084881031196) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1080987063388209228) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804368) (lf 1071986464089030764) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7896026205551489900678) (lf 1008922871206674499) (lf 1153049059096592422) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 7896161313535881281566) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687700) (lf 936833944040112140) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195139) (lf 1044936275599491080) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1044953870336065550) (lf 1105927)) (node (lf 127005338427527) (lf 117657408552976) (lf 9002947965552190685254) (lf 127005338427527)) (node (lf 141300197744825) (lf 1080959575597318190) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 1130504672546062372) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3309923) (lf 114360350015526) (lf 43432789794827)) (node (lf 61026049810447) (lf 711654508266242076) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 8855392018564662329398) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 936856485035114564) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 135256305746036) (lf 86321931657349)) (node (lf 134702859460773) (lf 6420241643651337650206) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771155) (lf 131955757547606) (lf 134704738771155) (lf 134704738771155)) (node (lf 958549) (lf 9932275720) (lf 958549) (lf 958549))) (node (node (lf 118757524684948) (lf 5829873768000938803216) (lf 140750776483888) (lf 118757524684948)) (node (lf 105565532881048) (lf 7084360466799689891884) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 1130511268139532302) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 118761215098888) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 1098959680723877908) (lf 13356032135)) (node (lf 3825606693) (lf 7895918115857467949080) (lf 140751985573968) (lf 3825606693)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3252619) (lf 16509747248) (lf 783713206178758790)) (node (lf 26941189365777) (lf 783712101901647900) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523156041) (lf 963875879145553984) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268718) (lf 1130517868967493702) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1237015) (lf 95662344003630) (lf 8560181053094384680996) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 810734799445983262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 138001057775624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 15838576648) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020865789331144716) (lf 7822131135164449013776) (lf 140753326932016) (lf 10478020865789331144716)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1130512368053829652) (lf 6510338127) (lf 6510338127)) (node (lf 3408153) (lf 1099008059235991560) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624270987) (lf 3211601) (lf 135249997512726) (lf 13624270987)) (node (lf 11745468587) (lf 6715425574329711493144) (lf 140753327816812) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 1080962874132201524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 107762541953072) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605734408) (lf 116561319460899) (lf 17181474884) (lf 10035389090457605734408)) (node (lf 7583703057) (lf 864776895462899740) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192777) (lf 1080980466318344264) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1062963871671484496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615985504407) (lf 5100863555) (lf 8560118003799113007142) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 138005219033096) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 1044926379994693640) (lf 2056435) (lf 2056435))) (node (node (lf 999886538786652302) (lf 7822203192758487072784) (lf 140751985377336) (lf 999886538786652302)) (node (lf 4094074925) (lf 11543347244) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490649) (lf 1130534358420930582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 134149814779916) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 1153049057351761932) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7084360451406527102992) (lf 9076897063737167347768) (lf 319523)) (node (lf 499741) (lf 7896161321232462676012) (lf 499741) (lf 499741)) (node (lf 141302345441489) (lf 393243) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42333143932939) (lf 3293523) (lf 9076626829067826954262) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 7084369463003828371480) (lf 8781713156148537688168) (lf 8633859947400709554314)) (node (lf 126457193447558) (lf 1080962874132234292) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 138002668585008) (lf 1908841) (lf 1908841))) (node (node (lf 13959831694) (lf 79170072240144) (lf 130855172161606) (lf 13959831694)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 101553901283135817486237712) (lf 15033172040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107217) (lf 1107999867945271376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985488019) (lf 1597512) (lf 9002893904764476096550) (lf 100615985488019)) (node (lf 31339772813337) (lf 963857187447832606) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 698140415009931276) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502253116) (lf 108856349163528) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 118756785651726) (lf 1409392645)) (node (lf 1026919682161262724) (lf 79170072281104) (lf 1098997069488488516) (lf 1026919682161262724)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 15973179502) (lf 1990885) (lf 1990885))) (node (node (lf 702640716170477700) (lf 3539291) (lf 108862657576996) (lf 702640716170477700)) (node (lf 130303739076749) (lf 8855392002071987912728) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 936849887965347896) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 963856087935901724) (lf 2097368) (lf 46732801155093)) (node (lf 101716973740197) (lf 1080949679992717340) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1008923970718318670) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 1108019656671526939) (lf 7718199347) (lf 7718199347))) (node (node (lf 31337759301641) (lf 15033172003) (lf 936849882931986480) (lf 31337759301641)) (node (lf 4362543129) (lf 131951999451166) (lf 4362543129) (lf 4362543129)) (node (lf 123159866671256) (lf 1130534357749841932) (lf 123159866671256) (lf 123159866671256)) (node (lf 3318163) (lf 1044942872669356040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 90169885884436) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 6346382606463792283672) (lf 1108004268877463622) (lf 8486322024707295297670)) (node (lf 140750441922748) (lf 1080959575597350958) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 3309933) (lf 135251071254566) (lf 96216999387275)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124497688531386380) (lf 131953610063926) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131957302050988) (lf 1130531062973005892) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 117110136316053) (lf 107213927022636) (lf 9002758795676143108132) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 774706002561171486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 137998238859272) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 118757322309640) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 702640711539064848) (lf 127557845188656) (lf 1269787)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1130534357884059662) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 1107999865461932040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4899086345) (lf 3244363) (lf 1153055654958497812) (lf 4899086345)) (node (lf 7046733833) (lf 774702703892070424) (lf 8781713142954398154832) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231))) (node (node (lf 26939175854089) (lf 3539321) (lf 14497022008) (lf 26939175854089)) (node (lf 35737416622097) (lf 810733699665920028) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434569) (lf 8265105220901695832128) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1062958374113345606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47830836371475) (lf 1008905279020490804) (lf 9003056033251550101540) (lf 47830836371475)) (node (lf 105015777091735) (lf 98966650126366) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426781003799) (lf 114359611817992) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928128694) (lf 747687700647411720) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 990895282651873428) (lf 6715389541134645952528) (lf 7305793459875714990136) (lf 990895282651873428)) (node (lf 1466523) (lf 105564659515436) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 140753998102536) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 9529851918) (lf 1335429)) (node (lf 1368227) (lf 98965710602256) (lf 8560181070686570725444) (lf 1368227)) (node (lf 12685058221) (lf 8265105209906579554348) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 13153894427) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143932933) (lf 3473749) (lf 9002893895968383074326) (lf 42333143932933)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 1153055660595642472) (lf 26941055082509)) (node (lf 57729259987013) (lf 12080234548) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 138004547862576) (lf 860233) (lf 860233))) (node (node (lf 10134659219) (lf 9664225296) (lf 14497218640) (lf 10134659219)) (node (lf 12282388627) (lf 954848888547246108) (lf 12282388627) (lf 12282388627)) (node (lf 15034097808) (lf 131948912164940) (lf 15034097808) (lf 15034097808)) (node (lf 141303419347177) (lf 138004548747372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532423) (lf 123151745384515) (lf 9076734924254977064998) (lf 118208171532423)) (node (lf 4362543159) (lf 963857187447865374) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 738675560435449868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248944320) (lf 129749620228104) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 140747018207246) (lf 4630814725)) (node (lf 3154436103) (lf 1080943082922934288) (lf 9076843027138708570180) (lf 3154436103)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 16846340214) (lf 1990887) (lf 1990887))) (node (node (lf 774704907479523460) (lf 3440993) (lf 130852890460196) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 8855446045267516456984) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 963870381587398710) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 1130531062167699512) (lf 7315742797) (lf 7315742797))) (node (node (lf 83418980840614172431630340) (lf 810734798842003486) (lf 135255500439656) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 116558702215196) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 16107044942) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9529573384) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683667218440) (lf 6346364587667236257808) (lf 140749836845104) (lf 1261038683667218440)) (node (lf 106115288719513) (lf 783720898397323308) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 140750642249736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 14496727060) (lf 4765048839)) (node (lf 7046750245) (lf 702645109585575960) (lf 1153049061244076102) (lf 7046750245)) (node (lf 581699) (lf 1080959575597367342) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 91269867372582) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3285391) (lf 13288128560) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 7822194192156302082076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 12885491776) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 1130534361507938372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283269) (lf 107213927071788) (lf 1062939679261065252) (lf 117110136283269)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 90170355646472) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 393224) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302683) (lf 85771570872336) (lf 135254426697776) (lf 1302683)) (node (lf 352283) (lf 7084369473998944649260) (lf 352283) (lf 352283)) (node (lf 9224371956932425629850) (lf 747682760227078164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457297) (lf 134154915053576) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885787659) (lf 3457357) (lf 101165136543766) (lf 2885787659)) (node (lf 7046897673) (lf 8855211858086892765208) (lf 1153055658985029712) (lf 7046897673)) (node (lf 116561454579844) (lf 864790089736650804) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3391869) (lf 17181376568) (lf 44531361882121)) (node (lf 3288702993) (lf 8264952078723155656732) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434513) (lf 131954281152576) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856716849) (lf 1130537660177088582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 828753594659766310) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 8855256897381701435422) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 127553751547912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913337) (lf 1098968476816801800) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551816850382935736334) (lf 7822194185559232315408) (lf 7674737348549831868472) (lf 10551816850382935736334)) (node (lf 2056347) (lf 1008900880974020652) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 828747553654112278) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 90169349013516) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 130851414065166) (lf 1335431)) (node (lf 3557138469) (lf 8264961079325340647440) (lf 972891881875308612) (lf 3557138469)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 16846028880) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3424599) (lf 140751985098774) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 1080947480969412632) (lf 1153056760912593012) (lf 90671650296583557193433100)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 138005219033136) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161207443) (lf 83567984533528) (lf 134154378182736) (lf 14161207443)) (node (lf 29140480991253) (lf 85767142080540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1008923970718318668) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1071984265065775208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7895918115861830975622) (lf 131954482479182) (lf 140751985229862) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 963857187447881758) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 828747552983023628) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303352131776) (lf 891813885987192840) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 972885281181564942) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9664315408) (lf 1153052359644790852) (lf 88859811120685952352403462)) (node (lf 1441187619047702576) (lf 105564793733166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 90170355744804) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 3539297) (lf 11140464678) (lf 25840603766799)) (node (lf 26941189316623) (lf 6641539521041959993372) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 12214452278) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 140754334187576) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108257235091) (lf 954849988058832926) (lf 17181802604) (lf 117108257235091)) (node (lf 134702591025317) (lf 8855446047466539712540) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 131955623329876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 118756785373192) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 684626313432203280) (lf 140750642249776) (lf 119309428007063)) (node (lf 864792845495992472) (lf 8855220876281263800364) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 137998239137806) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1098987168514752520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 135249863294996) (lf 13355835527)) (node (lf 3825524745) (lf 85772107743256) (lf 1153056757825585222) (lf 3825524745)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 882796796832153638) (lf 15906676901) (lf 15906676901))) (node (node (lf 783705509597364358) (lf 3457393) (lf 15838576688) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 6641611578635998052380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 1008911876090331200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 140750642962500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230218758660702340) (lf 1080971124496269356) (lf 8707691955289546227748) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 8264925058224903012382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 10402267144) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896951) (lf 13959299080) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537050976269) (lf 6715326490739862650896) (lf 1099005860212703280) (lf 33537050976269)) (node (lf 1548459) (lf 7896026213243641315372) (lf 1548459) (lf 1548459)) (node (lf 123160135106716) (lf 1130504671472320532) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162391) (lf 1099005860212703240) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11476770955) (lf 3408207) (lf 127553416003606) (lf 11476770955)) (node (lf 1400875) (lf 7822203197156533583896) (lf 1108013066178445416) (lf 1400875)) (node (lf 47834058006599) (lf 105565196386356) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 140754334040102) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 127556503011396) (lf 10035389073414974177288)) (node (lf 62125695672337) (lf 7896026204447548293148) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 622664) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1044949473161969744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834835) (lf 12885426211) (lf 1107976775717486630) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 864777995108745246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 130852286480392) (lf 122610110881943) (lf 122610110881943)) (node (lf 206716105818168) (lf 882796790993436680) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 86441664369572064459407374) (lf 7084333429808762830864) (lf 1062968271664152632) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 954857684640301100) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 936833944711200790) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440927) (lf 14496661516) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1089541) (lf 3277107) (lf 747675606690611214) (lf 1089541)) (node (lf 125906229436549) (lf 7822284257551779889168) (lf 9076734940747651481668) (lf 125906229436549)) (node (lf 4228309023) (lf 8264952088618760306734) (lf 4228309023) (lf 4228309023)) (node (lf 843811) (lf 15570526312) (lf 843811) (lf 843811))) (node (node (lf 95117487743109) (lf 3391835) (lf 1153056754604359702) (lf 95117487743109)) (node (lf 95119232770189) (lf 10201169944) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 864791188845625398) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 85766739353628) (lf 15839461484) (lf 15944596496403)) (node (lf 64324987297813) (lf 1080949679992700956) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 15033172044) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011597586640) (lf 1130534364192292972) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7896026205551422750854) (lf 1080980466318344259) (lf 9076870032243798425638) (lf 7896026205551422750854)) (node (lf 466997) (lf 116558836432926) (lf 466997) (lf 466997)) (node (lf 1008925627905638552) (lf 1044920335097200652) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3219847) (lf 1062950674377408520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1071975468100337678) (lf 1006706695)) (node (lf 819750800901554310) (lf 8855446040869469945872) (lf 9076734941847163109446) (lf 819750800901554310)) (node (lf 141300197728441) (lf 11677532206) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863536647) (lf 3342691) (lf 14496874534) (lf 43433863536647)) (node (lf 61026049777679) (lf 7822131141761518780444) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 1130517868833275972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339658901) (lf 878297596391964716) (lf 17181868148) (lf 99516339658901)) (node (lf 134702322458773) (lf 6641602572536254922782) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 131956428636256) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 10066509832) (lf 958517) (lf 958517))) (node (node (lf 972878684850667668) (lf 6346382602065745772560) (lf 1044949469739221040) (lf 972878684850667668)) (node (lf 516157) (lf 810742495758942252) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 936833944174329870) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 1044949469739221000) (lf 3195149) (lf 3195149)))) (node (node (node (lf 891803995751956615) (lf 3408201) (lf 9002947938064399990804) (lf 891803995751956615)) (node (lf 3288637449) (lf 8264852997332330070040) (lf 8707908152260916215888) (lf 3288637449)) (node (lf 46734412161093) (lf 8855446057362144362542) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 936839992360697894) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 3408249) (lf 2097200) (lf 1187857)) (node (lf 62125695688749) (lf 783712102304301084) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 1008911876090347584) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235950) (lf 118760544624710) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 30238650343447) (lf 1008901980485607470) (lf 9002902910864219226148) (lf 30238650343447)) (node (lf 101717107957927) (lf 810734799580200990) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 107762541953032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 15972810760) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 103914386137229) (lf 8264852992934283558928) (lf 1108016358136594480) (lf 103914386137229)) (node (lf 1564843) (lf 864785691690139692) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 936833944576983060) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 140753326931976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7453250302387237781643) (lf 3244369) (lf 17181098006) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 7084360455804573614104) (lf 1108016364713328750) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 12080185396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 138001863180336) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 702640711203520528) (lf 114362497499206) (lf 114908697059469)) (node (lf 62126769446929) (lf 864776895597117468) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 14227767368) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488242360368) (lf 1130533262801600592) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118208171548823) (lf 13086851144) (lf 9002839861568947552294) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 17181138952) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 1098969576328445960) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552459926) (lf 8264925050528321617936) (lf 8707908139066776682552) (lf 999903581552459926)) (node (lf 4094074909) (lf 963864884029276204) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490641) (lf 11007123492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 135249326424076) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c3ec434b80ae121a1a3c34b07aa0d1aa07c5d10bce182a99ec05d267950360bf85eb0b19502e0a085d50ab150262bc8482a80f193c348419da1ce06a48274199833a00540cc5405a80a501c855826321d1501e133826f214950167ad8f5104ca3d2aa01d13f216a0c7c82c54019e7a3d8418f8f4aa7ff08340198220a7fb106c2ef939a8ea70ea41d28a7e8e9b043c0a846cb8ea6189c3a646c78d96189436353fb811a4e7c35c829b27f323d4405c8d910154fde3c78610a7eb23e496e880f908a203a9f9c5410b9d4b3e27782f7259d029603a80a4a7e31ca43a553ef86920eda1b4c36906c60fc29f6c42906ed4fae0878196a7d321ac4788876a38713bc28184fb1a1947060a683448ed701d405447678ece18bc3b551bfa382470c37291bea5d7073c97585cea7cb04ec9f242478d06091a309c42526a5184630985b30c2120be471882ea7cf1d7454653e58baa10ea9f1c36f0b1507a60e681e8a7c317a430553df80ea029a9eec51f0e694f6e03a80d4a7b3084413f801ca7af19cc36c53d5884a110200bc0170c6d4f4e337847d889e11f29e8d2810ee647ea9e7c44f009e11fa9e6c30907e147d63b791f4a797083c33f8636a7931cfc39e8a0aa78f23ac3db481991ba20629e2d3b110f5214642888e90f693e0612a826d1f014f0e3b68e2aa783005400d80d4a77f09f416653bd8a624eee479888d91c622329dcc76d222d4ede31b877d0e5e173a477c41908651ea647787a9276b22b42fa4a978d1e2a5a9d9c3f90869238647987770f571eac4704465889a11929d8c8e910a14ebe9d693af2182092485553af84c2095485053ada146435412790b6a75710043c153a98ce61a42395c77d0e554e9e226863d09321192395c72b0b9d4e969d280f101c640429d2cfe901d63fd2057c4a9098902ae055800b015d22e621588b8a7374e6c2fa53a38396107c0af81f2a743072c21080c103e94e1e20c9386a73f101435c8786a73b17dc9cdc437273322cc45a884083ff073c0ff53978d624af2225c56f02b74cdc3fb415582aa00340ad444988960f4c224479f807211ba3cec0070f3e1e729cac6a509614e4e03c80a88917016c24547df91c61f7a245c4570b0e1a0424553918c9e11b29c7c20f06d609129bcc45726f11f562a785a08f4f1e9c3ea476986ea1da29c6c31107e1122622b867709114e2e1848378a71300e40ab538787f610da9c2c10f0335121622b8484a7071154106803b00394e0632a846ca6ff09f415448cb91d2232a6e2cdc71b8a173a9bec65d007611c2426c8a910991da63948768890b15ec242537b8cee4dc29bcc57b09114dde08883f080ff074c03f537580fa03529b9c45709094dc622b8486a6df19f49b2c685059d1ff622b93648f631ff42fb87b1116d4d6e2ef85e518011fce9ad87f2a6db135c9b5c7ad0ff14da634f86d8a6cf135c9a188eca6cb1a1424353638d0609129b0c20f048d4d7e0878194a54f174c953535d8826079a43ac87526b723ec4555359829604ec00e5357826e051400e53558c6a1d2a9a9c27d05a5079e2ea81e6a6a3115c245534fa67617da9a6c4570d0a122a9a5c20f0d0a091a9a4c40d088d4d1e28e855ca68b212c3e0c8dd0f814cd60e69334a68723ec43a47d3919e1f4a9a0c7290e9120ae3d8882aa67f23ac424533d8d0a0912449c8fb112521e63f488ac8f5b1eb443c480991e2202299dd2b911594ce644988fb11d9226e45a889aa66f1eac44b5335881a07a2999c40b25fd4cc641388e30fd54cbe0bf81c2a65b1a348ea532b8e7e10043c25329904e238c479532784fa0b3a992c6750d214c8e326874b264318bc348531f8c461d9234dd11d0ee6439a34cc6990c461a6a98ec21721494c6e31786350db14c6631186250db14c5e1818320a62b1ebc47b531381021aac97f53118cf61d92987c6730d314c360318f4e91af1eb446b52db88064b6a985d2b9260d4c262058440a60f0ffc97b530587624ab2981c38107ca0b5a980c21104260fc297fc27d055d4bf60c281bca5f71dbc87346ff8d1a1bfa97cc76d22394bde39f8784a5eb105c96352f3a5a210d2978c7ad0f9e03e2977c83b0fd323c43f452eda5a210ca100c0d104014bae08b81fe904b20ec4788824a5d3116422d85cea5cf0c1419152e58a3214d2971c5190add4aee95d8700a5c30bfc21b52df823a1cdc2ac52dd8d660a6a96dc6b30f0d4b6618492d784fa103c1f841d98392076296ac11d03554b4e1cd873f08661e0c968d2b910754b3e20286b325794b3620892cb827e10ea4edca270182276a964c1e903ca10440ab52c7860a0d62962c147038922e60e7817d03fd1b7e32686908dbb196423940db8dba18b436f40d981b2004c06d48438f62210a3cdc79b11721882409c8d91025234e16188d3102323ec40852c3821e0072960c1cf04014afe28e8558a57b1bf43c392bb91aa4ae647888eea56f072c17f841b086e07d495ac839256723ec3f947fb916a1fea958c081055d4abe1ea8378a55b102422052ab881e0aaa954c3c905354a9e20981e88fdf10641fc81c905b610dc044884103b61ebe3d787eea54b072404481db254703e4950c7e911e21f3294fc5dd0bed079e0e6814103cd10ee0e681e6887310ec1df8438a53b07241fc81d8a537072c2ef841b03e54a6617486cf0dfd1aa635483eb0b9d) (ReplayFast.packedGroup 6 0x1554a57c5b30b1952b63119370a957103c97f54a982f2046aa53c651044952962de860aa947137c4db541f8ce6507aa50c6790ca20914121822725b20892a4fc65d044d5276205844129370f7c15754998cba0892a4bc2cb0cfe4d8245ac2cb116914fe2a4853e8ed31a0c3b45495875e1102151c2a3290b1a8ca4244438846110aa49c029097a4512a48c5f5289b20cc45651458a0e21f443d933f27624512a24c049289a0aeca24548f86120d02a46c6830485522e18893d2a9130a1431b54878c5a1b02353c6a7290b01dc1435483884e111a9a2c64100da00a41498093268a1192a40c5bd0aad4f16339942c8a0b4e549e28504a8ff1fa494e547d87ae07a2655c36103352e1e2e8855691d700a447546458c8a119a5b5cb6b170e057c6554b6b82c605845b552dda5ba030aa3dc6750d2d517e206843aa887109c0fd543f80f2029a9fdc30b02354e9e33a9442a607083c33f8245003a0c3c08d52f5a28209548a452e98c2a119296ec7c90f414b2643f884aa54b17a40fe46dd8aa61b728fac64f08e1390e7208e430b9d45362149302a28b119430a847c88b301e422c48fb8cc611f2478c67d26a123ae25e93a691d3195423848e3919e1a6246ec7090d31236604b801c919f1e2c22448c18bd24b0245fc67326d122f62e981e4917745341289144916b19fc12148b38fa6001a454d2e928bd229e0e692c8914b100c95248a3880a4fea354c77f0d51228620292dc8d371a6c891489f8dd250fa1bfc44f06fd22763b691f4815f137c05741ef839607ba0fac1cb03e90866102821883b707240ed41dd83920772230c44d08c1118e226846288d311342344845870a4bd20fbc1cb03ed07ce0e581f283e3072c0f84237840e08da23fc44f08fd0806216820088f7113c23d4051908a01423f8c8450fe11f9642287e4906b22d441a4871916a22ca41bc8b510e11f8e45a87e2903720dc40d47bb906e1eea40fc8a9103d1e9645487a490b322a442c47c391521f0a437c8d910dd218e46c8862900b236440247cf91b21f3a430c8e310c1209e4718826906723c4419480791e2201a435c8f110d519c647d867090cf23ec433482d91f620b240ec8cf10391e8e46787a2895b2374256487f91ba21fa28dc8eb0a351efe47587be904323a441047b391d21eca3ccc8e90f3119c646086708c4322fc3104887917a1882442c8bb0c4116c645385b0910722842d84881914616c2433c89d0b6120d645285b09067227c2d8451b9106146a410c8810a35207e443851a903b221428d44ad90ce12b21e8c83507a1201e41983d0860f208418347b3903a0c1a3d1c81f060d09ee403827a80a31ecc02840078f46001a3d0c7a1000d1e663cc80068f4b1e940035447839a511aa3cc67d09055136024944ca81f174c9f053dd8b2a503a1a5c45706954f4e3be93dca72b013c9e9445988b24e529d0c5e527411e7e22a879ea7231094984448580b612129c0c45527014de622a9390a54f016c9bc4735839a4a9a08dc1d10235149e3be8734850f08441434243841e090a120c20f048112c622c84b083c707340f141e5839a07920f5c1cd03d508a61068228844f08341134223841a088a112c20d044908fe107823e88df1154237431384260c4a22dc45b0a4d0886106822083fb073c0fe4203839e080a0fdc1cf03f551de203878488e31154238446d88aa11b29b1c05926c5507602c941ca69701749a5537d88aa4df2a3ac3e507be0de2a39c51d0b1151c60ba801c8c2f185c36942b18baa055a156c2ad07ae0ac2a35c5b107a251ac452546f8cfa4dc29f7c3dd07a64fbaa36c65528714b6621492d8a8d722d441a4803906e200aa34c35f07e1519e33d8762a8cb01f406b5363841e0dd49b15463841e0db43418240a85f083ca1754098d025022445c8f1111551869778430a8bf1cac2e781170a4d4d3602e934ca7e7044c2e745518aa24fca233c44d08cd091e02c820f06ea091aa2cc20f28b151763fe837ca67b083c1b6933ca8b715ac44bc5b1112e238c450545986d64cf2a2bc0790b9d515602b9350a85f1a0ca1754538d061d8aa28c6a10b9d161634f86c08aff16142bf453f8a7e173a462c8eb11891f1647487c4919b2374466543f85261904260943e866706dc19954238c9e1534a11483191f620c41e854078cee501aa27c6750d2e189c3b246c58c961a7c38186c4a89b19a4269847ca8971ca43b2455f841e4cf22adc55b0b6a157a239c45508e5512606187c910a9511e2ea81e4a88b0f9416654438d2e189c3b1544188460ddc1ea84408faf23a43eb543988aa50e2199c57d06de0662194c33306520fc2a1fc69d0d7550f629085cea8770d841f85439806a11c22bfc57f0b9d50de33c8696a86b06140e14245841e0912a19c01b015950c615c86d2a85f0db4122538583664e12a16c70326d150ae0408108a8471154a1154298fd21fd29e3c28507e121269e38848a84f077c0ac54258e521d8aa11c03908e550863718692a83f1c24348541d8cf24e3aa0dc4550c9e11ca9f7c42b27dd164600480190cb2152c23945778c6a1b822b9c5770ae6173a2c7c58f0b7a1642a0cc03903751ff602e87fca82f165ca0ac51d0b191b7622a86dc86ff19ac2b4847e86fb0df41ee837ea827193434b47c991ba1f22a08c00d001206523ecc009032d120e22b8482890f)) (q (ReplayFast.packedGroup 6 0x55662099558aac7148408d55618472032c166555f912220ac192555d8fe22242473c84311cd556e2858610aab3174ca8e55578142078c15782a9027a5542aaac5e5018207daaa9c2a92aa3195c113554f8646209c4798784aa9b101caa5c6ab0f0d552609f8344aa8f102ca9f55458a3a162aaa1c737068954de05081e2aa5f1844265c50b099554262f385990c19541e25484d8aa0b051c1a247758d1a1dd2a2dc055003949ee39e873f18f50ad615a8356a44f4dac26c51eb8bd222e28b0c42d2a5d30f6340848298170c1454bc4010e8604ac1918829104e1ebc47981dd0f121cae04086ab055d132e26586050c02449a265c4cb08162a5c26d951d1816458430385ff23d632746908b3b198e34bc5d38401060a4cac1c4873f0952109c47988f51182209c43780ff0e560c8c61e811d0256156c69b51eb839632746908b3b198e34bc2008305265612a42f283890e7e23b447988f510ce209c4378517064630f408e812b0aae34da8b0cc0b0996102ca8e8a9709b654fca418447082a32746908b3b1a12331c6978c63174e12a406091611a7a179ca95860d1a6e1b2c2cc873f0256055482a51618bca05b423b936d03ed34c609181d89a47192c360862d0d2133f695c932a9817302c22483b11566342434c868f00d23d6a605cd210996102ca8e84db152e181c2ff8c0b1a5e12a459d8d371a12117c39e947711ea21bc61e90f49817302c6974c5786920f941554c0b998e12a4205951d167607242038c0b112a315c39b947711da23d447b886f0f5e30f465e85570a2e147443385e11a7932f608e81d898af12a462b937d187a21bc47a87870d560ab4155809907ca0fac1f68281096215441a44c579a12155428b851d1a7a178423b875d0ad5302e254886b2572302c61e94770bc21cdc69e851d0aa930f622e8af90d56130a605d2b910d60724203947710661e1c39b85170d56155457cc45d26fa131404082ac89972a5c26d953715f2181c30286c709963482537c73d0f09132e20484cb165a30649cf88f510de29bc6974bf18b56131a537c6b909525422265c4cb03d210ec040879f027e30f45ed8bf1181629bc22f873d072a489c19c91ea987b1ae49cf922511ea21bc26384a919f2117c69144cb899612a460c95051a11132e6018d23164e1ae420284ca96671cf4a3b4af995f23482596c14d08752be657c85d10d8e54ac54b87671a7a306466386b90eba44d257ccaf90c0249ea589cc5708be30f257ccd212a0e54dc20486c715f210ec09f84490b460ce419a8cfd0d32458257cc4db152e541c3638b13080a1ae457c84cb197a34c43ae876722692c4e5ed8bf1180630446058ad3095217843ae84770a320724a2d44cb8e7a1e2447a886f098e132c254845f19f12be6593809109522c4c57c8b33165a117c2f0875d08ee1464261856b112621a2a83cd372a6e136c20485e70c1a1664690873d2a0e34246978d211a6e2acc254845f098621b44468539023a049421d8b3aaa832234298553f884a111aa9ec42505a514f629e85ceaa6f54dc690553b8ba6517aa9cc16306b154de6978c19193a101435c84a909b654dc39f878911ea21bca84d509098d54de20286b909b6174c20681e90102131c43788f52a6b1cfc3c4552b8bce54aaa99d503098954c61fe809102560772a97c0cd118154b62cd85d10c1954ae2ca860caa53033416951f78cf2090254bc4230d32543c8fb8607088e112420683af152d540e43787ec952f2a5c89851f788461a64a818441081634843638c190d7247dc939826b2391549e41b88f6aa4b196c11155038d32549421f83af0c0a543c93d951d152e447263ec8f30f561dea54bca970d1e31f4589950188024cac09188f70f5e076293dc69924f545868e38fcb04be458293dc6c7223a5404a8186b9223d33f6a808cfd0d721cf493d55258846111c20586c71a4249e493e86b92a01548e25885ceaa431ae49cf80912a3f23d443784c6aa3b02840f4551b8fd21f72a8cc2a905021b0267ec68f19f9545e2ac85552a2b00e4474472baa260abc156807b0502196c1f584b10e561d2aa89c6530e9618d436055118fe223e4983550f88460eac956550d8a9e1b2aa85c037044154260488b3aaa0f1ae460c55058d724e7c47a886f098e130c048845f1659540e3478cf4aa031a3c5f854ff8ca2088aa7ec5d326692c9e6018d0f01222c9aa7dc2230442188c0048242a9f3174c0f454f780b64dcaa7ac423075e111216bc42928d20b5a0f0c03102b207340f085cea587014c961453790ce222429b54f382220c4aa4bc055292d53c62f581fea9df015ca3754ed8e161a52322c52f0c8922d602a88b4a9d700c4a13815926022362a74c40d0881539e0198224a99f00dca6754e58bd64b02a71c009044d53863968312a84f00c4a13538f80b24e3aa6fc0370cb60cfc11354dd912a15aaa6bc03508dd197632e94d6a9b7108c98254d9821e0cd40ab54d7807611ca2bac5750ae2173aa6ac54d0f3d534e32e9438a9a3193ca1c46dd80721b72440c4c710de2202a67c651299b0cd411354cb80b64deaa64c64908c9531e184837aa98b19dc1a554c38cf253063288696a97f19dc34b54bd8d0a090aa5dc669008a008426680ef08fa2146428806aa9731e643dec7bd012552de29a888d110552d632d8226a9670c24214837aa963) (q (ReplayFast.packedGroup 6 0xabc2e685c307c216ec1f385c90d5224f41678d5b04be09b413488c70e42392478b87c31d61231e1f385c91b1e367c6cb87c38ca219e4a178e268e4316ec2e6892d0b86172435483eb07c224f41678d5b04be09b41348d7305a6007c007801107b20abc07687211c3e1f0c26094c51d711f0e14989eb0f8638fc75c881b8ca252fa3e1c293039e2d140e68acb0dd2071c320889f118e23243e1884d1036368c23447218e423b14320889f098212444a4c8c7109a1192390c669089e0a4c34e86791b8a38ec74f86510c82227c260863711862524390879a9b8b19e41f385c9283a50bc6e286511c4f18dcb1185269b8b170c23a85c90b2638fc6f48e4b098236a62b48bf89ae7003c00883e70b9200ec7228dc51c75356e1f583e1127a0b3c2dd85c30b9a1724354892d001e00441f38da908ba35cc130825d1ade356c6e2c6790c9e50bc31b94130a4d36a66a0829307b20fac157892d07c224f41698e270dd2007c0e381cd03a6073c6af8641113e130446388c915962d143e1884d103611a406a8da381620acc06f809306022fd4038841b07f217940fa87f50fd220cc29581d89ae7357c01d8d4e92970daca08493d927a252c6ff49578bbe57ea4a7cd4f1dae09b412186791c89252e49e8ed704be098412186791add251e06e8dc4927f19e4121493d83a607449c183d907d60abc49e8d4104a63644121867904da367a49ec293127a13045fe493d9abe094c72b82430cf209b4762492d87b20fac1578ee7128e0f641f582af03a20f840e98e7d1b46252c49682cf041e007422a893d129e35cc6d286e912ae24fc6cf87151b5135ce22a84c11c2124f6723825f1ae524b66d181d103a624f44968f1d057239a4107801d0c62090a496c93d03a6073c06e81d103a63b24107801d08aa24b26d1cefd2c4e368a77ec28f0526391a764cec905760adc7364ec98b9a170c2dd85c91b620ae46e24e8d83a6073c06e4e7d87b20fac1578e8d1cfa364a4a3c3d907d60abc4a38e8d1b263bf473ece37052a07440e9894b09823b2473e4efd9b263a340e881d3041a4e0c00e8e7d08ae1304740897f0922355a773c1d103a63b9a4a3c3d907d60abc4a381d103a63b5c773c225041a18a400e494d883610d24a5c1d103a6252c4a6801c929f253c25f84bb1b31253e6ce84c11d7924b60e7894f129a24b40608dbb0982360a76bced70492097c6a94ed79c6a094c6a74ec988aa00743158470928f07440e9820f003a18a476b8da3128e0894723494788aa3b24314867f051e253425e8efd128e53b4789494788ae3b9c22a89471d913b5eb148291129a3b5cb1582611b3d58ae22a8291129a3b5c6cc84bb2c56367276bc29108aa130425f8ebd1dae3b14b15c70b0d62255a76bc29108aa1bcc4ab870d1dad58a631484552c520a4c4a684c1044a38fa49fc3d907d60abc6c981d103a624fc107801d04c218a4b14c2251b1d24fe6c982551b2124f60e881d3127e24f400e56278522363a4a3c48f128d58960b081f0ac470cdc11156218122076aa81c4df0122076ca81959cac3f19543298554ac3b175403e80750b9e0f6c0f4418f8312063c00e561b85060b4ab0cc42b0bd606440ff56178bb633a23a7c62f0c461d3ab0ac42b02fa07eab09c5eb02fe07f2b08c4d70f5a2262b07c5eb02fe07fab06c42b031a07eab05d5f72c1321e42fa560789da1774b02d5f72c0721e42fb5601817213b4affc1f50fe617e2afec5c50b7e1632afdc1f52bf31fcc2fa55e18b2e5782afbc4030112076aafac5df17013e5e246849b1f2d57ce311862d0d921c62af8c6a1096157bea8f95a2abd320ec219532987ee0b6caf44751a6520c9216ac6350ea10b4616a83df05a157b60a09446ab831044ae055eba69e4e7aaf4c2790535579e1789588abcb14644334835906a1e1aaf1c0b103ed57860a085568453194411455df8a161e3aaeec5d325990a6639f84050d661e0c47988f5104e202c14c55db8f1e1832aecc5e70b32182a145c73f0d72568c96988ed11e620c4413828aabaf0c14ab74823905a208aaeac6830481574e04081e2aba3525c08355cf84f20b7445155cd8e860c8aae5c5250235289e2758a26ab93015411f5599ab3223caae3c5e519f557163c68448ab871b8c3c652958f1a4a52ae0c13f03c556fe08e9542ab7b109498255bb84720ee2adcc73129e556de4709476ab6b020414e55b38102569a3fdc7fb05850d561e08354ab63016411f55af8cae088a3fdc7fb10290c5e18b81dc86434ca419055adab464c540ee552b8ba254aaad5c4c70b5617c214cc2f1042e0a64ad4c3cd0641569e08e81e2ab4b085c19055a38d721e22145c3cd05160c82ad0c3c70641567e08e8532ab3b12a4263559b8bce183aaccc88d0a69565e11c93ecab2b1e9444355938d964a0aac8c6bf0d7b1af431b558f8e6e51daac6c39711dd52562119494ab1723e459955898d1a1c02ac3c09f01320072ac2c309068912ce433888d096614c2ac1d2b303ed20d641a88f6ab0320b43ae884491234bb43c2482b90562242abfc15d06f955f63a1954eaaf710ccabcd2d10f0d55dea9384c2aaeb12a426155738ba61cd421d8031013604cc00e5571860a553e200954eaadf107c2f1816d0eba07dc1ac882f905e1fdaab6c5990c2155ae32c8470aad319fc12055678ba610eaab2c05505a5) (ReplayFast.packedGroup 6 0x512478e962700e2003c1f581d107b207340e9938305521b140498b270dde075e12f8e488127074c0e893830b9a170c2dd85c902de1c3c0e981d1270612545f5828f1c9902160218e091e3a5124b138071001e0fac0e883d903a635046b184bd1abe4e0c1548d4f0d8a0a3c6bb86ef099a53b46014043801e382478e94492c4e01c40e881d3008635040428d4f2706357c9e281d6800b12340148507292621f400287bf0125075e6b1848d005203c40e981cf1aee1bbc26686691dfa18546a2887d10f6037499f88cb0566185c232408587b20fac10a82a900863504704828f001e3c74a24962700e2192c0428d631aee13345fa41c79c12003c78e94492c4e4f1403840439c12589c2e681d10b8616ec2e481d30086125424d8eb9270605be12f8e4280873824a248d9d001e3c74b1380710c9607440e980431b360114129825f1b22363c9c18619004a36643718703228a02562668da480df133c3548d828087010c03783d907d608541548be880df010c70494491e3a589c03885cd07d60f642e185bb0b9201bc1548e431dae4d94a0e942f1bd2164c6d48e4a80df010c70494491b3a003c78e962700e2192c04a81d303a24e0c75c8021038e094c1348e5b1d4619e41218245283a533c30c82b3069a37d46ed86e300dd0256a2481d303a24e0c02180211c12367478e962700e201140eb885310b64cfc3df87bb0f860254035825304d2068467884cd0666118c29481251ce205ba199cecd066636ea0b7c16f1b9e22d46d641d7a892010c7048d9d1e3a589c038800f04d2075a199c8b51cad075e02281d303a24e0c01081d7066614ac30d939508fa4ba472b461b899a133c9e285cd07d6170c1f085bb0b92074c0e782cf128d14aea67804503a607449c180210c96071c33c8243048a507430c82b3069a1b8c381837f292613340b7806f1bf50dfe7668dd91be6068ca5d4333a99e01140e981d12706213c3dd806b04a60ccca0e942f0a5637cc1bf8ed2866706840e881cf1b9e068c6f58e630666065c73985610cd639f2295c045109e1eec035864b0cf2507429584cd0c321c0ca5f816e8c3319e4349452ba84245120ebc04503a607449c180211d3e094c72981d70f6e21f4035852b10961f043e18db9116a3ac430ac6ef099a141a295c1a103a607449c18e9f039e119423186150a5239f473885611baa065c0d18dee83af4cfc3df84650f8618546dc847d116a1334758404380423824a248d9d001e3c74b1380710c960a2414780430f6e1ed43dc933f276221fc0eb852b0d8a074c0e893831dce00dc30c86ef0a0e13347518eb91bb6588c3228eec8c333b340b78eb10c8a588c791452b8b9a170c2dd85c91c8638ec0228ed7283a50bc6f4837f1c95075e1348e08810b1c0c9d440439c12512478e962700e2021402280430082396c6fa941d04d23a8a042ce09051e0084a248d9d1e3a589c038806b04a609a40428e5b1c823a8ca0e94cf1bea068c6ed40859c120bc4134828f2892367478e962700e2003c0e881d303ae141c43d93b108fa19a40429383278a39220ebce0904d2094c14781d103a613342678085270638d4724894f059636ba042ce09051e0a2478e94492c4e01c400786c5010a05be7248eb1299e3792042c289023a0734585812519e501c60e881cd03a6073c6cf8d6f1dee3b8c0108d9d092a113c022807102de0a3c722820d27063b14585897b12fe021400e80371bc6075c3db806b04a609a40d081a31cca252c75641d7a67e1e74090846282df367c6b78ef71dc636740388045092a00840e881cd03a6097c722820d27063b145858be912fe007401b821b1bc631e4091812b00d62124231407183a2074c25e8ec527062322037c0410216068c03587b70f6a1ee499f87bf0fae20642328463012602540b9816f0602186430d852b025601c403781d70bc6106c3d9946aac4f3c749bd8e1e838306140e054ed8e1e35faa5fc1a31bf5512678e94491c3d51661348eac9297252c6fc5449801e1c4434c4025804200946cc4a0194024da44f482df14454da616d82e913e128064f1936914014d569aa86c2a6d30bd44fb536584be09a471d4023804600846c747078e0e4da2746ce0904da3a329a2c3eb07c2074c0e780dd26ca0d2a78ece0904da352a789c0dd0201367607980ed1b393bf603680e309a65122746c2611a9d39f6022847e9ce307440e6803702a539a634f93ca9c8f0db43b2485186fe068c4284e2784360aa26e2c045008601047408e4f28b237b26d1c26f04ce39e4a668e369ae70afc7274d5b87d60f840e981cf0ce619e416780dc99e7192c2dd85c919e61574a098acb8c5a1b2249ec64b125b1c4434848c783a20f841f381cf032e067c0db83788d2b1a543878e9a801f38240078e228f8701b40718092801f352c0078d8a8d53074c0e780dd0596094c6c8400f801e24b435488c70f8609b46e08e8d0596094c73247c384da1f0c762803b1193097c72247c381da12443e148c7a8de09b477146a984be1aa2390c6070a191aa63548ed7052624b41ec83eb055e07442dd85c903a64e0c01b865104d21c84b11855d04a6395c6e78e71098214bc5fb472184a6394a354c00f01da0a4c35487208f8713049a24721916a1c8438586988e430f641f582af020642a425f89ea8d5319cca60400f925a003c00883d907d6)))) (q (q (ReplayFast.packedGroup 6 0x210c21a4de58bc607d26f1c41b03e9377e0af81ee9bb71fa495c8a6f1a6a17546d88b3891470fec9cf88a311f20f2442184369bb310ac1f84dd582ba06fa6e8c3a5235d1da620887689b9f05b46e2c5e303e536fe35884fb257636e26ddc843119536e635887869b630d7468f4daf84fa4aaa6d6d2db262a57da6d4c08d0535203641b880c9b4b04fc20881ea9b47104421d4d9f881e087413e82aa9b3b1b5436b86369b370734b0e4d998bba58026cbc4032a05364e32c846c9b23176c971406f85ce4da2011c06f0045363e28e95e09b17032c0834d8789be56726c2c5e32c490a661cf82989b071044aa44d3187fe34c2655c1151955207e229881e9043114c410481d88a6207228dc4530a350c1e10583068f47082c3d1427b841209ea256c451095935fe20196209aef101c0ed402f805e5322322c02d0c8935ce20295a2965b104ca8e47698baa2cb22bec57d0ed135be22b94089acf109c4604d6387f64b4a6afc4d30dd219a415d869d0da5356e9e8876d0ee247e2100c1cf04010cbe20681e682230cbc0884d57807652626a9c4272c1d353e27b85f69a8356a414b4cf9a8c25882679c5e90b36183263cc43525de58825f5c3ff0bea21e46984b27a6fa51b41544a35887607a403a93589413052c0f549fb880e1fa495c81d92b7e51da4fcc12513b7101c0ec497f87ee0bcc218497b882655ca4a7c0a12b81252e0af929a928f176c2fa48cb874e10e2225c44b03e523261ef83d3055522fe1c58438916710440f3409580da009c04a48518bc605840f947c985d223ba3e3c5e90f831e2c30745b1895216c23cec2cf05a601d4a2d470787f629ba1aec08b03b50d6e1ae83c706b51b6e2f085192c2215b234ac03103be50cca1341118222538230fc61f0d2a09b412d901e8d2b40a412990228c3f3cc479982551e710f860e881d307c117362c893708a57014c06e406f80de3b6c2478ebc8a4f276c4fc40178032005a1f3c3e7136604944e143e78256049c4d643e1841a00cc00e437f8c7a11920b7d34f0f0d0086711852b1a9605bc1f387c3001e01742958d4b07ce1f0c00785cd02de015402c83eb0b860f842e4837f04da3b8c6fc8dc10a4e008442882d31e2e164c78d82bb0f81149e77184d3099e3c5c2938ef686ff14ac6a5816f07ce1f0c007805500b23a046da837f09a6133c7488e850a4f19fc38343e787ce3a241338e3687cf09b446440218d3e14ac1f385c902de19fc2e6938f06fe09b412f8ee31b8237e4722844f008a039c32b87c3001e367c00c8009004201b49e58227066a0cdc6f185270216518c15980c30f8e1f243ce88550c3e1b6c9be8ec486ff14ac2e6837f1bda3a047448dc504ce198c71b847d0cae1f0c42d800f0126364c3dd8009004201ac6d181a31ba117362e6826f04da39e22e6d4591d1114ae295864b28f514ae2e686950f86352c007805900b6014c9e2852b117e22cc74082531cb522fe6da82531b6122ce007805307c201641f582cd0126134c4598ec91ae522ce08089fa8b9b173435ec70f0d3117366a586bd0cf2173235ec6950f86003c00494a70c96089c00c8d4b07c20f9c35e837b11661a4c38785cc91670fac1f0805504824f1416946bd841a192c1f385c9066e149c35e86928f8700cc3e14695909619e434a80431afd1a5642586950cf23934021c64b00851a5633c864b04be1a52428c3eb07c2518cab2942e90973b5c7278e37049a355a424c6eb19f1206642488191add21264248e65049a3912424c25b04ce38d240ccd53049e353a011c0231ded1f0e32b82a70449008e0118ee280e307440e980708f8315a462547bf816204023dcc9e5012228223dac3eb07b207340e980a701561ece01982aa8db7124423e46c5806202b2354c5990905186e00480dc8c2f015406e4615880e1e1a2e6ce9b04a639d2295ce9104a639b2231d2b508690dfe74484971d010cce02e94bc83af38241368e1e838f382470f82551c0505be0b78e4f04da39920b7c25304b63a22081c4c117590256459812e812738246c580ed1a9502167608f0d091e3b7a038c6290c560072037c49309323ae2002c4bd0009010e3878692804b192c34b4023891a3b12007ce0907d60f840e981cf2892589c0078d671db636740e38f0100460b3c72f80dd0572040c6df84d313f5008ea24800f1ace589c76d80231c12367478e8071008a07440e9825f04d242a47539383299e5074a178ebd1bbe37dc783849110a1003e04280230086382478e94492c4e01c40078093012a05bc25e8d9b00de00920b7ceb9099a133c7668dbb0d3e1c0c33986db0596094c72b4095810a008c0498e0928923c74b138071001e17341f581d107b2170c2dd85c903a64e0c15486c502de13340eb4025812a366a011c1d103a6008c9c1802481270214b1380931b36125470494491b3a003c78e807106661984334942d1b490cce022847d04a6097c134885b1b22363c6cb87bb299e50740358d850346361a049c0850086382478e94492c4e01c400784bd01263ae424a83330d8a094c12f82691cae0dfc71f43339c123c74a24962700e2010c25e80930666021475c84951b3a003c1f583d90552118c381825304d2395c1bfce9f299e50741bf4463801e382478e94492c4e01c43258a350206356c3494333801e382437186ef117e3b32049c0851c12) (q (ReplayFast.packedGroup 6 0x593400c96452c96100c16e8279197a0c249744cbd8112100c1a18345042a592465e52e9aca24ba2b31c3a71561598697788caacbf4b4421b4ccd999a2a42b2ed2d128ed00be25d802eacb7049429c5659884e4b02ac5c1252b15595e1d481aeacab17ac0c88202a55b109c95656538d021d921a8c6cf06a159463f3964f974a07be0f78cc48adf1d7428c816d0add593639b964b16723c1e78395f6ac97006460b56499e020a5ab23c42726091e263f88788ac8b10845d24f679eea3d9c1328f7cac87171c2dc8556ac0358047a890b904b643a2b20c2e305de2ed2b1fc15d035558f627180bb01f158ee17f8438ac730bfc86f5637a5de10d2225c75d0a32178c225551baa3606c2b18c3f92c5f04940ec5611871633b2acbc1812b2d57567a7962f00c629e2193c40f064e58c2a64c4730cba00d41545489881e086ca644a8b87260ea4545429f8cea57543b24019a912006414f842519d955962df809b00fd3dc6203835c9ca709a4136825322f9385eab287f6853f522414f8cec9a9b0bac86f47fb8176337a14fc0190846109c63082e3053e5724722429f8032108c6628e5318c10066a44801919d9075e7ed82611ee10066b0883b11c2e0a7c00c86791562018c6a58d4c8033103c14f9611088e0eac70b820f04fa091473e80190f1a1fec38481d71a954b5e2dc8da29a9b3d3c6a68f5b25ae09841938f4a9c2f103c70b84469f63123c7d84e179c2e0a7c13e82cd264e103c06f878d0e0a1c24a5582ab27b6083400c81c70ff558ce7c18f9304aa3f6a975c40725d5385eb08829f039e4c9c20784470f1a09f4382870d1bf6382c6a680f31c2d58469c8829eaa070c241bb429fa912584414f8ced07620eac11f95c900b2540cb1982e31e9e403c05b806314bd58d603281aeaacb1f7c0d7429f853e5592978c40725e11e2647c8788ac630a841f8429fac220eac1d8829f2c5e58c453c429f881e0eac1d88327088e58bc53c829f00c6352ab19cc2914f22d5c031815f1e7d58c60318f4d1e9e09247a5562f9ca60b8c9868a8aac5b07fc02992c0ac57382c70282531a9958a620781490146078ab13d0b7201e0afc86c429f94f2018c6a68f4d1e9e0fc412a82fd053e3d6c62f8f290e2a03c47ab5625ac4635741358d70ac47356473d826f1d1558861f282a8ac235224b08561d8f22449ab08c40f088233b2ac5c40703b21fc4ac550a1ac22098c12b90a0ac233d341258f4aac03580412c82571eb55806860826f1e99578688f91210dca4472aeac6270d2556fe3678d2cab530cac1f855a3845a0e447ba5573a3fa425c0d38fd2999b0194666472b880e1caaab2d48919d91f7644587dcaa9300340cd554384760b3aa8ec42708811fee6cf86d50dae1fec6ce5503847e572402c81fa8ff71df43fd54eda0063e2c0709026a91310bca4454e1885a4b5a6cfc6bf1b3d532605182a8a97f057410154bd82ba07faa5dc065036137de2ea8df6a93312fc3c35493abaa4d2c11f80590b1d522617c946aa8e3105c1c68434a8d71e4486f546187f61e12a2dc79121dd51663c88e32a893036c86c41c1875a0702a19c4ef1c7602e48b741ef816e07ba771cee306b950b6a14835ca5771a3486a4ddb87f20d721c5d2bb1bb60e2a965c0350aad376e1c1841107f60be421c883b1bb64b2aa10c053037950260db81fe87174aec1d682f907154f4620d8e3aa7531a2c38053a58ffa163a9c1c477219d36c61d284388427084c744438b87f62ce4662838b1b62105ca30536984764c9a9b2c40f085a5704965809b014616cc2dc82011e460072978c787262a35da975d2b90fd235dc3c380810d5652aa395d2b90fd2103c4fd8d770f0e0f9439548118efe0a041f841ef83964acc40881ef10614ba660b95f716714b8e0bd9470a5a70f74aa14e7187f639c421b52bb8f220e9487751f99dc607628e0c83b086d3b6e2f18edaa2df4bc43fc502982ea558a811c4e908ee135a80fd2b503e53ce62cb851d281509d634782749e6310840fa4f2383a20c2c96b4eb981a23ae278ed39f2a4e37ba78dc21506813c1e98a94769e03202c3f64efd84364f7a77bd2c100ea3902776c74906893b9e09c814900393b8e97784369dbf4ad421b4edb9da610da76bc41123813b4e95a81f49bdf1ae46f74ecd8832106c5ab4ec9810235da762c22d071645ba75ec3e507ae0fac73c4eb9819e0072758c13500393ab60ff92eb03353a9e39e913e9d4700dc1124e9f91ae20fa74dc7e310813a463598bfa9d130c2c00e47fb881e4b5c980830d0c6d0d469d084210ff507be160835103dd3a1639e87769d031cdc1a44e7d859e398c1694e5f8876397c0f44e79a60252241f84e758836105c5b64e7385ce0bcc5da4e4d88323932738c83b1cdb4ae43834e6580aa50ba731c0550489397e01880a89cb707a421d80310ed5395e977843891470bcc4514e53845a0b8c85b4e4fa74a3fc486880e5201d393620b8c2881df03bc7f84e4b861a0fc2724c3f126020a0431b4dfb881e37ea722d00f1c8a313405c8b56843b08741564e45816e02ec5cc4e4388c64e8a720c1ff2582014c06b4e3f8036066a71dc0b90bca07d271bc21b055938d671892d89bf70aac6fcc32707e137de0a681ea9beb0cd41564df385ce4e1a51ac5d5146937be0468ded89c656726d4c6b91b5137ae20b92f29bd3) (ReplayFast.packedGroup 6 0x5cacb925301a6fa0cdc2ad4e89a6023a241f850c385760adc861574196862d4c16e89d8ae4b5c945d582ef13ed464e15d82b723255cae17c972aae7f0afc8e5573d8c5e188c3a4565f87f6597ca30573b8d1e1deab9cd73b05f25ce2b9dc9d305c22762b9cc2e316a55cde38383fb25e52cf6b9b8b3d05ce2742b9bc2db05e6274ab9ad003052a452ab99c5df083657fab98cb4305de2762b97c42112ad2da61c98b6896830e3c5a045ad907216b441855fb8b6a046a776c5df083657ea394c3450e521fec776572d90e217e2b95c2e105da278ab94c5db0ad55c9e2028baa9c7f004c71f55ef8d721014af7572585c60b644f457238baa2cb2b90c01500120562b8fc5e302da07da977cd7f25de4ba2b8ec41b1749208e4118322ae2b05842109714ae3710844285551855e00dcaa85719875e1122b64c4070fd24ae46bb878701025b22b8bc1612e2b32f442851e38d965bac8f15713a7fe542c0f1571187e20d7c166570f82c2385ab86c395035d5c2e1fd92b6ae13196c3a556eb8e7e5baa6c7c5d51b1d5c1e2ea81e8ae0b014c0cb40d381a65942b81c0a32df704f40f1437386e65beab80cff11e9e0384807551d80165472b7fc00b00120352b7ec227002a189c18940d38036005406956fb822a1cc6398831286b3107c1ac53e99bda4fa426c56f9847e01640dd4ac38392072c56156f787f60e1499596f5a5a223bab79c18303855bc63468dbeaddf096c8bc4a098baa104c0518a089657048c59556ed842e3052b75c73d192158e610b90a29a9b3534b1c8d3eaa6b1acca9a56e9857e45e2b73c3f5064521160ae88449ac71acc6b156e587f61e1ab71c0350ed55b86a2587292d014ede34093b681fb13d407e56df824e4b92b6ec6232d655b6e20f8cc4adb309e41fe8806adaf1034a4145778c5e15da3f1c7e30645598e005801b02ad353667696632a8e34fc6a68c60adab4c642c256638d8e44dc748d6630d623a42b31d66318295b4e091904aa85b50b471d569b87fe5a6a985d30b10760e6c21c42b5856a20c2b68c73f227d5b3e1ff951106b95b3632b86c08eef1d743bb56cb8036005406b56c98d560ab2396c72d0e954cc69988d30ad07101cb4156c7acfe20eab62c7330a4a0c4ab4fd6c52d3e31d2b62c39b0712329ab61c429264d40ee81d91c501ce3f223c4c73f0f115b0600d800d014d5afe3a181272a9d5af63c69546ad770b9c771c3f91dc52cae0938b2aad7310046dc56b7ad0e4c5499556b5873258dc69856b38c4a1b8226cc4a909c61362b51d6a318c15ac6187837aad5f109cb56c40b088d5aae20b8cc4ad530f5cb3456a781723612b52c6770c6d5a8eadf8d3ead430f541bd569f871e31a2b2ac42b2ca91d3e394874f0ec95a76355871687170e2c3f5569ba61620ecb4cc39b08695a5e290851f06255a561eb8440814b00c4052482982fa51023f1c7e310514d5686b90db0ca64d52b49c23905995a4613e92ff2d1f0aac019968d8ca2089ab45c6510559573609595ccad1319e4731568787fe04ac0ec557d825655f2b42c417086959fe20387e9257259fab41cf71262a36e26e7c41f1b9d3c1e39f8f06ad03188c3a5567f9aee4c4c3c3549fa7be0aa2417c03b293d0d660b685e306b220bc0f9567d8c9a1d2ab3dd33106451e2620387891aed59e615782ab296b00cca5a5677806600c41a045738ae6434ab3accc52ce71d7469d567181d23d3a8e7c75d239d5526b25954901510a6e1fb829aacdf00240a9566b868a00dc1a1566985a60b3c02a93daac97004c00480a88033592cb35966f00320ec4b34566f85de592a00cc0192c9659bc00c8cecacdb1044b36566f85e651aab36c13f1e025702b35d46b05e633b2b32c68d2cca29bab34d30d15614c8632693210e91006600c966788124f52b32c73d18f9598e35c8d1c843f087c1a342118422083c167422586821fec11253f9a7f20a729e3c77f278d590631686c2ac2306340c3801cabab07bc02c82cc9c97107c71d42358efa392a0f7c2d3059a19fc1224019803208d4b2081ef075651aaacacf5b1e9a093c7a5551d8012035a722ccc5045a31820f7c0192c8207bc204946a83df0064b20946b1c8a006411a9641076207bc213951d0b6658b411f95d4aa3b3fc40f48f4f2c2202240318a5483df00640f78c17011a347a722c0192c8251ac0408e452a3a0064b2095950ed2109c06f8ef70bd6593e2d090d2ac23018c53655958032037c0554e45803259040f78ced1c8a305a0f7c019046a59041d88c61182e2ac413c840503de2e92a5fc0b1297d54e639c879aaa3b08d41d89610a9cf1d74a9c52e987ee10da65ec7f707171f7c0d54235871632f43c8823508225472780c7fb29ce0d02722cecd07ee10dc41c8c6104f2593a65eccbd01be03647224e7391da29ba3fdc3410cb60d121c5c01908921fec676838b2cc6432a6ecc3091bb11fee73987fb18650d4613c8350999b10145374cbd98c2006416e8c1683df02dcb2281ef0f96018c07a47fb85ce0b745f147ef9e020a6a11acb39046a31843f7964a846b00649748cbd18662f8c04495f70ff60b743f687cf199a03d2119c23504665652b28c053032959361d480630361592601a80a4a5d3593400c8cbd18662f8c20295f701120b7413c87ed0fe2202c47c8297042a0d1c0a38b3319c532f62048c612a3a))) (q (ReplayFast.packedGroup 6 0x3a2a9e1c00d00120dac0cd4f11aa723524710833727851886788865b0c4154e66a48eaea99b00dca664dd39ba6537c74a54c1aa72211a310c77d29be18826a4cd490d321c54a6086791cef39dc1298e9cac8733ec3678d089a935ecc34c4621ac861d2201dc62100764df4bd697b52f723524bd757b9af7212542488ebeaf7335a42468d60af6b4df4310803b2f5a359475d849b1dba3bcc6a4c6071a913b4638a878e9a931c543c6403b9c4200ec24b848f1a9100ee3108d65093a00ec75d46218c425f04768937d1d8d3b46310803b0efa3b0c76897b91da93b463b8876d1d420cdc7684d4980763582401c76d1af500ee01d8d568c435f0c24e820d0c4219967f58d5504aa3562310d7c3093a196c32b86230c7a11341a594ad007a016c02e8d491aaa35b46ba8d7b1a8e1994bda8d790d3a0afc1a997bb1af90d4e103872306a6188411bc803046d5f0e71097c1841a1944b5257bf8e1a3bca7f5c77f0efa115c7f557bd87b60f8c30384410f21514e3be9452a9b300dca6c57bb8efa5ee2b29c77d2ca55ee634085790ec5534e3b69134807700ec1f683db29a50cde3be8336af6f3bdc0774337866e5c22bdac77f07da0f8c33e94ef059a1b82a69d4d311d20ababd9c7151b015a963bf877d08ae5a92bd8c54b2e795ebe76c84911b015eb66b68ee109223b0abd5c58b0ecd5ea678487711d515e9e340834aaf4b1df43b15007a00e142c055870d1e5940061489000a9e718042ba50078a161c3438580ab200e09b47f8416f89ee1ac40b74a2f8d661ae45174465881a078a195c32b29e5000624684bb0c8211f40008464af474e64b4257a1824a0e2cb1742c388320ba421b83c305855e7e20d85df27390d460608350af3b1014359816eaddb02e42769732a96b0e3cb4246478bd2109c0ff402b8056191c10c53cf866e52d24a4cfd30352418a44fc66f279d00a626080291292227a852d0a5217209347a84c99adda3262bcdc3d307aa122c9a68376af331034b8357978bce5512bcac4f1145d5e4e1348263229d59be00a966eaf23057c20f88baaf1f174c0f552bf8ba2165495f561f8be24ceca3b5451ac3e1b043bf9450af1b0bd497455c587625712a82c309075a5412bc5c8e128c112d639e85190bb617c445588ad11164ae429887850f020f1425a8866af13102ca4a578787f60bd4359957925d15e1617a8432af0710d4bc0d3990bf123961c284329137226c472577fa22243fcbbec67709052716b0c89c4aef70fd4b4c57798182489aaccd32b0e865662bb8c3ff03b15cfe02a893ea9c7090411f862329c520a61d788288adf178c2b7571f8e261c829a2d4ef2689555e20f971ea05304dc8144cf38ba233ca96bc3eb00421aac1ec82ae85171014145479d84221e726a0c3fd1a8120d61fd8834a327104caab5145891a451267cc40319f145ce0e6833525ae0cc27bac3f92ee13dae7b58f74a04f106420b8c2a9f4b3e9424c8fca86870d0c36e8340a04345cc810903f0572409a8b9d1932e7e45cabbbc4050f095dd61e9837aaee7004c00480acaee358dc0ed430b826a0c2a8b8cf89049a45c2bb6c5df0bb62e8ab97c0b72e5d5c062ef89e0a9db4c549cf485188362142958c9fb1aee0f9495853b388364eca798c0b71e611fce3f985f69fd71a1431b4fe98bbe1f9c3f492b3115a07d407585f69ecf5c047b38f2f01da3fa279bd4ed2eda3cdc0768feaa7a74d8c2c44af395e64f4c79780f320215dbe88890d104da3d5a906c3fb27393ece9068fb2a3230fe49ce4fb39f4a3ecc7e54f7ba3223f2c12a8f7aae935d242ae576d81c6039c795576b8b8a16dc2ac576988060762bb3c2e705e62ee2bb2c13f03895d8e2fc9761a73210e2bafc4c11fe95d76124825f1ef13bf620782ab1dfa0abab11c25b1ca13abe7579622aeb701ec1f8562589f213fc5854df7882237da9a7c069035d42de7a790d504b642da186c30d269d485e24e92169bb3073c6ec4c79880631e2757d62504d209b475757599dce10eababc0812e630fe40ed520da41a488c24892429f67123c7d9520d892e12749064ab9ac162ae24e8d73105f22742baaca3109e228aa185c52506155d4e9be846d0f3e19641a357519f12095c8b8574f8c9a19441a1519184a609b48c84f9d9f3a11baba3d2b525d1452e5848cd9011628928a1c9f314060b6c5124f9d8822052401a81e281df5d1c0774f75a29645cc1268f8a9ca7394c7ce825504d63dd27cece531efa09447ce4f6ba2863dec1248f6aa287097c1299142ae9b0fec4a6574b9eae444413390a8ae934df41a356718bbe1ec40f854a9968635fc55c430b861652a2565c623159557e620d84368a8f4df42a35301866a4c029e9caf301ce03ac7ab49d193a20bb4b98534f8e8a4f4a2a3c557067e155229ec5470a7939262078e48a5eb1cf4af74eb180623ac262bc40f18ad45f61ee83d306912da61d28b68a2ab177c9a74f6781ce038c7944df9801e173a3f9c7f303e52bce807967121a122ee2ef95f903e50cc61988df884df2f3c508960b15e509660de83350385092e125825925ea093c1338f6684b3092c13782591ecd092e45d91550496098c7b35155a2fa09347ce48bb91764552ba0cb3d2e815d1eba38ff501da3d5aba3c0f101e63ca2077d0d101de3d3aba2c62f08b55d0e328947aae57014c02a9502ae4b) (q (ReplayFast.packedGroup 6 0x12448dd46938bbe107c3f94631871a0fec23dd7a30bf1115e21692c088ab261c22b84550d2611ec31886ffa1e243dc24b8f528c63261c349847b0c621b4e248848f1eb518c64c3869308f6115c314d103093a3d5223dc6310c52115c36990ff08f64432369c6d309223d9436984910c6218a434887151ead1b4e318862908aa43f423d90f28d27261c22b8693093612347aa469388ae115487884951ea519fe24e8fb0899f133c4ed466ba9da35fa334c63b1ee11996104820b100d198e17493868cc355dc30a465b91ae1be231ec40906120eac4fd463b811654ca310c2e50dfd187639e961e8b971fac44685328afb1024223452f897e43e2283c4070fd24ae4a4c8d76899f4c5430a447f8d56020497844698a5e11a21b2c36528d111f6311964088cf1034a9f44618bd218321f7d0d31eb2039c809437f881a28d219bd11d221e124c88040c38aae55ac2ac404d8ba2182a024c8710be900ee346868f1a09004620392f30c2900162f7878c80034df402487fd00020124be0837f2a71000600080110092083402680051aea195c3324005809a115c002803b0efe0fb43be83e3041a3c5476387c30cae36847f586371d1612f4733867d1e320b3c15c8c38809b013422b877f0efa08346b88d790cfa18dc32d8d7b0eda35f4bdd8d6c809b35640028d61097635c437386cd0d56136c1f683e3009a1c6462380c3059e3abc02b942f066e200c6be40c38d9a0fb41f182d30666311c15d847c800b000406180051ae20046be08d64800b030c0028011000200ec1f78ebb1dca1134320865108c2533c19b8ddd1dde191442384671de611ee38a869288cf198433986750cf23bac7788e5d0d3a1c8c103879a88c30004752800104d23a0a1f7c0c32f823a2c12987fd1ccd030e061800507de1dfc0248d790cfa1b643868d8087df030c002800107de3bac77097bf0e423bca1f7c7fd06ff09b4b1140c39c16198c0028049002218ec01d8029018609b46a193cf1af61db46be8255267a3552061c6871d5d013615982b906663552024c0011c29004600080111dd21b4c3898ef280230834be080111e2a195c7f597ac80231ff423f400580023b74be08ef9000a000476e97c11df2115c3bf85cb07de17042dc820d0cb64edc19b97a8800b3c143b68f092f763bd2000c001009a001477c8e8704da35a2002c04d000219442be8651000201343bf877d041a001431b86791cc23a1c1298d68800b0044a538001009a3bfc0028f030d3a19a423d8641089e00ec1f683db0b72171c15780491d52533c9e78de10aba3c14297864511fa5302024ce8704d235a2002c001009a00143848f0a800b1dfc9eb400188f600ec3bf80050092194433980c30db21b8c384837f09763a740008dc9116a39dc6c0437f8e123c82061c77f0e061b02024c47b009212ec25e80c31e2a1f0c6d040c3800a11ec02484bb097a030c1bf87c30e0a36aa1bfc47b009212ec23340c38da6030c78a404980760124369837f1e2a3a2c37a8cf486ff012400280c38cd61dfc1f683e30db2036c33f82cc8093001402487051c650126371800508f600ec1bf8f151d1600046e188b51cce094c6b840018c82012426780eb0a0e451443e887b0006231499f93b10f8a0004061861d05b21aea1bfc0050dc611ec01d863d0cd61d24267862110a6215499f887f06fe1184283802d01d61cf46e947499b6e09b46a3466b916a11febd78e5104da355223ecdc31b6e09546d9400588f61dfc106847d08fe1b8c3358f1f0f86195c3648da705123a4c25e80f1000a133c6e38d7908ea1df42e085c704da09a41298f191d6639bca0e86791cca164c6fe95911e4a15a44c6466b88f600ec25d8cf688ff11f423d86d31e3e12ec74986f51a4111f623d847d099a11fc01d866b0da6212478a46d38efe5b3223fc47b08fa1b8c23f847b099a1f0c3bf86570d920a243698749097a36541368d428e93133401d8cf08da7368474580f1000911fe026847b0e3211f6266877f0efa0834328847d133618da23ec651099a1dfc33c847d0d8219ac1f683e3059e11fa335c4bb0dce343a23fce6b1d1e1bbc15c8c4e88fb19e401d83ed07c633c425d84bd08fa39ac74782cf057230ea23ec7c308fd11ee3bf87491d8e194423d8ecb0d821c3c76c447b8e923b1c0268ebf0efe11ec37186e727ae3b3a23dc04d1d7e11ec76784cd08f63b3c334803b0cd6234442c847d008a358223dc47b116a396473f82531ac119ae3a48ec70ca200ec1068cf11cfe19ac33086730cf23b3c72c869d286119ae3bf877d0c6e005c4cb86af1db21c2476786690da60acc15c893f1cb111ee3a48ec7009a3afc01d8dbd099e11ec42a88cd1cfd11ee024877d08fa11ec330866b0ac21d8c76a48cd8efe23346af8ecf0ce61b643848ed88e9339fc331c26d1ac1188602484cf11f515f63bf86c10e1e3c2a23fc70f1b55119e6ba826d1d1d0136702804d08ce11fc3b98eaa88ff119c0268e0508fe3814bde447f8ee63ada233cd491c4101366a48e21009a18f431d8ec31d965c7c76c404d8c4238aca6f865b0cc63814788803b0efa38bc75a8ea11bae00b43a4852908ce211c9d88e550afa514c6f88561009a11fa72ace5504b63572717c26b1c1538167888e2f1a92391cbd697af1c0a391e3be86831c8d5ebe12a8e0aaf5b35c4a9cce6704a6) (ReplayFast.packedGroup 6 0x4e2e2f3858c8c13179c2ca8608a6cb177c2fa5359823a4afa9abc5df1e610aee3668ea505760ae481250c1819a0b32219d0c521b60924858429b91ea23e4405884305360f2421950abab2a430412690aaa5a34cac9688ec68fa70a447f841318fa604c299ec5df0bca34b2856c295215a0a3c86b4295852a0a4c8514a2989c2541a513c67728a913f627e8a27145113f627f84fd2f2928be046808b15a927c651789eb0d6227c2734c2d31cd20b32108c2d304223ae242dc00107da216c15487050f394c560098009014d4c0e1c589daa58f05b41c4875d083e4b1a231c46303e54706009800923814b9618483ad06894b8e23b9246a5c3106416d92ee9dbf106c1738edf1e614b7e21688c0a58713fc2fc52a182c222ea94fc42d019a07ea94bc6b91c414a462169144a51f4ad49d0520b85b623ba8e0c5e91e4a03240fe51818c9a4d028a4c40d0ba653e48a4843aa2e34b04b168a34a2df13e42fc51498c8e42946b34e2187f655e421b4e1387ea5ad2700c0011c16216c7008e1304c238828a2c5e9118211540ff4cbd997a07ca8a0c3a707f63602861c7e92572276c96f8784a16f5de49d04cf5ac6e58ba152c12b19e90a8615082a507e1429603a803108a94286960908787a607a272bc2f31cae57da837c3bd2195412e02b937281eb03d495081daa00b0fec17d95f8812b276c04a8d769fd70fec53792d111f93fa628c85db0ad93ec62f394729f471a847cfc0790961115622a92c286ff11541bf4f8f88aa5d62724c4551c91084e22a82129d1311547444eb188aa3ac2773c4551dcd3da622a96109e4b11549714eb988aa3ae273cc4551cf13af622a8ebc9d7711549b24a3588aa28d23cec4550f3939a622a8e6892f711544bd4e9788aa56426cec4551b39063e22a818e9d2711549ab4e8f88aa4d62743c45529d539fe22a95869cf711549814e4788aa4f6271ec455279518de22a8636803b115400e4e39a6e2389631684b09abb00248fa4d4d8f1a35326acc54d27113546a46837b047d321e2e085c72ca65eaa5e5c26317821ac45e542638d721acc643402f805e35440008e7b1c72098c6ac4d51800238946ae825d1aa13896000825f04d238f2709c77f0c961b02361c64b0d8535a62028b449acb2c5463f96b719fd2fa6ac58cfe8d871c3c361484dadb220ea017c02f1c15010e00083ed07b60aa4a36885a805f00bc0218e208c7300047004043800209841368d50805f115471980010efe0fb43be83db2c56083c33c8e470c6e1a6402194130c72193c3848715055600bc4268e131c4a0004700829117d2097c25d8d68909b2134bdc87fd1d75213642680012152097c6b4484d891a126c3fe8d64805f00047438e391d263a3c73f8e951d2e081434e844d0cce1c8c443884d005e126c6ac4f218e2a1a6278fcd2918ba1b3c69e4f19ac8630fa788c3d308753c2e276929e9e13106c1fc81db0fd23fa48e04f058a3a16542aa4f0388aa10a413e830925b23c8c0e992d72cee0074b9596929dff101c04895ac9df30f941eb834091b3115404e88d89deb41bc7a881a320950f8622a83e1001d1f6600687d89de742dc7798f5b04a64302779c26d04aa3d321cbc39705da10e2778c3ad29653bbe1d28eeb85f210e2774c56922013b961fc94b49dc310ac0be83ad298d3b7606696149db322344364ed5a5662142767d47f11593b26066842d26a53b1e1fa839908693b0e21695289d7f0fec9fe4eb78bd6115a75ad13104da437a745c0b11d153ace17e806301f53abe1d5938a9d57370c1f84ea985fa4aea752d02f2dd24782750c425264d3a7605081009d17430cb134e8381420aa273bc15f0d2539be45685f89cd71094a744e679cce453c8ab82691ed9399e7338f9f04be46aa733d79304ba3e3a732c78d2dad398639f961e9cbb0bc49d64e598d921c5a72ad6a1292939462069494805319040144e2f858a0d9242dc3ed10b538ae249849f1f4538561d788ce9c0b42a4bae91709bfb146409395989beb3b240824df180020aa26f0d1412292094c7b44ddd819a59526ebc3af2721110e20484429ba723146984dc79f5e371c7dd4457819a115a6e4c4bd09763fea3b9cdc90ee64a443b792028ee71db43b9920a9b93482494b8771251d371e2478fda9b87008470486f31c3d36f6879975f2225216e00082aa846f08dc42d4db7ac0635fa6d9c4030526076a6d5c00107da0f6c1554da7a2de07d26cbc6b51b2d368620d83f925c136561fd8db89b0321446bed2b5129935ee87990ff091e44426bcc3f92f3d35d61fd979e844b0c241124d71a89a17ca6b6d62f024a546a6b0c86f1161357e23b84d49aab4e6421a4d4989be17da6a3c87d0be1350e09181aa9a1f02840824d058e824b9267ad6872aba14d215ac3050569313e6fa949c988f1384ace4c3ba5a22532221c3ab088530e63ae9086927f102449f499b8e7a22423cac7951a990d6618283890eba0d624cbc393045a46024c6c3b1089122461fd8890930f1004976932a927f0c241d5834491fb0feca3848fb898243f2468c3090756108c1bb48cd89be57aa462c8790bf107c695981f090ff4284852487d99fa22b243dc7f10b6121662f3858890ab0c14abe48538bce162a424c42729c9211e1ef82a8900710949df47f38ba618323e2c42d2c1d1f0e2d9843a8e930a3c8024721a36a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d40088f7512b220ec35580810a5e4df4b64510ba216537231dc4f50c75128e226844f00ca128ab29c625096159062ca95dfa67e2682976d2ed273d501e87a911d280e44024aec95d2bbe2602b1bc5e32522056c428562b8d16128274dc3a711963a6cb1a490389e613ec4815627889a114435883fb1b7223d443796110985588e0058470a9cb5394237561189e658429cac44d08a24e52b08c4e11301577e060936cab9b0bfc77155ad85d20fec27086cf272d56762e984130e6a41f421d42a58e820a922e5c1250b9658c2acac96f2b231d9c4bf5587871e5cdaabcd10b112a15b2abbd39f0d72552647a886f09914f4e22684530e7a4f4c4fc5541889a114c599873d277954cea99893aaa731e2cb5655358bd2174c30755339f1e24aa31dc44d08a218ec6ed536d889e11442f2936d03e954a60a692beaa3720e4a76c3a72e9953ae0e5845308a2178c41988952521539e17f94c18d62388229bc44d08a6114439e8536a8ff1ac441a4e7390ce39caa3ec44f08a2135c05c890ea85f1ac430a53d3aa821faa9cac6b10cc14cfe226845325bb1cf49de8706a5a30feca30876f12994af639e853091075504441529188a6113c0b0856ca51f17acaa251c180c60e740d8517188124f328a4d33b28c1451613e83d5061e0aac97f8033003944f689e92310922493a89ec49d092e485289cc5d51cfe1572897c39b25a1446643c942ea2171144229883280934cacacc88f70b52012287dc4a903ea1fd43fc886b0f9e1eb426280f70922135a876c41301424bfa86ec38f072a0e2453f4deb87f637aca3050c791b251f403f47c38a5e1f0a859c13311b142962f48c7b9e4a07fa587c3f72f092b9e0be9615037603140648e8e84af3e4c12b9178952b00740a8815701365c1a540c41303d1196e06682d0846f196c47a404f809e08dc9ca4a4f95022b9c527812b15292b9e0918127161d2a065738a81024a31ea106c20d298141f610690a4a0af08348e0501b841a4a427ffc20d22893fce10691709f1f08348a44f03841a3c0a46cc20d11b11156106845486ff08341bf4f69841a5a927b1c20d1f1d3ac61068eb09dcf08347734f25841a3da275dc20d1e493ae61068eb89d2f083475d4a35841a28d2749c20d1d2d36761068d9c831f08340c74e8f841a3a4a73fc20d1d1d25ee1068e7e8c6f08344bd4633841a18da00ec20d003918ae0f181e507a6083e2d981fe841b18cc315820f041a1a5c9d74ed38bba13946a34e2d8bde51aa6e4c79723b9355e2e995d892ff1d74014493d8bd233cc2cd8715009924b63c78cf2909f4a3c9c344eb8d6613ac95e47c39b923fca158c2b103c514be6de8dc90a5d1eee76990b48f6f0e9c4bf469f8bbe3b7a326c5e501725c2a322c5032f39190628e85950b1911a66ab80370ab5084e2af93d283f31c7434f871e81a7086c109406b8216011c3cc4053808e01b496e40458f8607fa014d0dd1ec600a4136912e80830c3cae540299ec600a4863825321b900fe02981f901a500a686e94e700523d8c71690dd01da039c7ff901b00660154a3f4029a1da3d8ca7590fb29da415c01690dd0052406c01f8041109e1eec035825f092242cc40d910a808343740208679008a24f489a40459ec653b482b867929d643ec7168641282644f4234864504be130424890b31ffe442c019805d28fd00a68768f6329d643eca769057005a38b402a88b5298a44e48858491008a01ac3db933f0c8a44f4326913504be00a48598fff006651fa326c64d008219e449640419ec6446483e80412a3541f688c8f6301e64372020cf63283a41f402094eb21f6126c87694ed20ae00b433c806b0f6e4cfc3229528a1db3d8ca7690570352068c876941d20f954a6a09913ca9db3d8ca9494cf29da42caa94cf632a3743b413490dca9db097c86e41f981ae07e4bad54e7a9ce42caa75d4eb26fa42caa75d0dd29cf097c7b154e580124dcaa70c73f11c24caaa6fc3af0ecd421e0fe81fb0b66421aa6cc00d0012066aa63c70d0f2553060e88e7f25ad52ce22f8660a94f10a413e82cd26a61df43bf8dab1c7a1afc98c54a187f24e6aa4ec39b1aa9464e4a79192914b13b445242a180020a82225c41f089534160958d04a91b073ca704469805a11a233fc4990cfd0d4616f8350a8ff0004a5046098ba218227d8c5951f613abe2118eae9e0b174478254738366536218fc64d27e100ae18f802a9d7b0f7c75e534580ae4d12119c20704653ab6b168eaca8d310a4b88544d9c7e55227c7c4111f1d4fb61fe95349ac70bd46b151a1872a539a820c4072b990c9e0008326a04717848114da9880a36a27cec7691f390cc600083309d7b0fb475e4d559aaa17d215dc30f02ee4fb215bc2bb20820adc8d05431870637a2741c4131d054036745900c8493432485a824921bd3b4e7699179049e4762769c24904c246726bcc385060a5b9a072c3f90836177c6bc843701ca3b4a806d00d202e0ae480748a585ba02ec452542f87fe0d729f0c45b2a454f661c79760a7af06dc1dd53598e6e4d629e5c5d108e23c129dfc0ad02114ec62e88cf30b364ec29dbc73d2f154ec6aef93e098770fec1cd8c3b265542b6a3087d3a676251a14ad0ad1ff60a543e98feea5a34b441e396bea7330c14b5f5097acba10d2225c16d089533d61fc8cf4a0c73f4c84b81a320c5) (ReplayFast.packedGroup 6 0x1d0c4b2939f1281243604080a11326256422684512aed21b6436888d2579220e75d87ac90c314dc2f181cb094211342298451110657044a7808110ce21a431d895310c2263a441c5e3039618ec250899d1106259a481c0c9018a007247fc453126e5664497489ba68602c426b4899885a3ae40fd4883889a114c2288743110514de29b891c90bf1f0421585d503f64b040c385bf11b2431c42e47c18192583231dc45308a2072ca4845378a6e24aa1e5c45308a217d41e588ab078a219a29bc85f0946176c29b85610c7625e4226845308a20feca4883cb0f82383c70c81a50a9a372a3e9c7d326550f2e22984511aaa0f2ca48463b881a05840ae863b08761754432c7ad126d18ee0b085db089a114443289371266175499a80810c76223a432c15d02c222640b1944310ca0dfc4d04899881a052c018893703d2109c107488f8bea3584262486582ba005402b805510ca055c468896a90cb113422790f10a9a4402430c6b90991217e25185db089e114c2b69337115e17d242ece7f288d1f9620684271fe51f06250859f1c311eb6213820f28bd19a6445959e8c77128449c84df126914de25089a90bb614dc2fa454f89424cfc4ba4537923222b2297c22d06b5128e4d484a18946153caca84a11256174ca7e945f010204744c9844d08a611443f244a38cd214dc2f1863b0946058448e44a3ab2a14dc2f1863b02da25bc211815d0392128c1d794f507aa14bc1bd463b839255e229bc93b0a9e5654250844f08a2359c32380b102ba1b6c4cc44a38a9e14dcaca84a1130a24acaef8b330946248229bd595094207542e9945f023a19a4a9981cb0bc614da2a7c985133213744c9452f8eaa1eb2251d2b910bd128629789790a9e268449585d10942128c2cd891d0392261431d89a529d624ec3e387c11355128e0e489850c76269442e8610894318ec4d28985094624742cd84db0392128449d8cf310bb1f04aef44a18c7626944c2844d08a6113c22885e32af21eb4433816d10ba25bc49084a1075e577c3b891fc8947128c26d886109964e544c94861930a219448744a38c76068426d85fb094621749a18861121e53741a6895d133224a449d48618392261431d89a509961f06a5f89988947261426d84a31242132c48747ad88a6113c885454f8cd226840ea832f0ed2153caef9533123a26144b483a10d161cfc2f1929111361dea2a7c32f081a174c0ea844f08a2153c30686112a6624742ec84db2522266444c87ad09ae0304a9f89628a9f1da419785d328be075431d844d089e153c2a69533123a25a40b0873f211e53dc9084669934a18ee3348595134255044c9863b09b62444aca85e710c223fc48185d30f822432430c63b09b6565433485950bce21842e994fd28be55643078081023a1e2c447898309e6267a447c44d08a61144299888f111a21bc47984c90d624e7c4aa48618c76247c26e89228c772444aca86690b2a113422889150c76249448f88ff257a223c431886f12421314265942a8c772444aca86690b2a113422984510ba653f4a2f8081023a18ec48487e5898a3b64299463bab2a103433485950fca113431d860721e518eeaca94fd010210347c785d30bce54fc30784cb2692105448b886d10c218ec490c44d089e58aa48bc44d08a2131248ac9112b2a179c226844f122a223c43189210ba625f448284a10d16264426587c0922b24843348595131656542e9945f023a11342298532922319a42cc859513022454488898b122e128c42f891991164af2488c9151302565433485990b2a113422889111232128c42f886b27a62494b1394fca7a71134228808b09892446488888f2579244648a89812b2a19a42cc844d08a2218c43784a3098a020404594fd122124564c095950cd216642ca844d08a225f448a898327a64af448f888f2c6a53f24c0d407130225f2a03c4f509d2262295ec44d08a64af2494c5e528f919a629789790bce19a43f9878b2bbe261434594068cd358444c98669125254ba334c993224e1e2cb08866912534e544954669921a24a422684510cd158464c996372c2254bab1bc9932c6e13d44c0c4e3130158de4c9890309b624343c58610a80f11342279406ac6b21bcb13c0810989577e3c589aaaa5f132ca9793dd0f16267caa08928ab2b14bc4bc557988a6113cabc54ddab2a2692297c52f132552fe2298451297e1784433885ca6b34ae43f489db26b251daa5fc44d089e1a2c27384a08c83179c32054ad805e173a4aec91d133225bc4c29619085626942f08453089e1144251885d2686224c26b94bf0ad924c624193730c46002423847e58f3e535cbc7463b92ba24c2297c63b0a5e589c4c289ab0fca266426e910e8fcb136c285890f1276266420d87e4a77b5e9c2c5463bac4e26ac2f495df0a5e01342858985121e14bcaef863b1256266478e895926ba219448e501b88261cd404d843b0146406a9b6c46f08da0024a564f11889a114c9958743277921960328f588fcb02e49b6452fabbe14bc49585d32c8226944c2859b123a58dc1d3893b0bd2537448784f5094621943f296352976057408e8f1103fd5376297892b2c8226942cd891d2c6e24ec3b48969074e55648b0895912c61cfc16d8419112114beb2089a52c4e26ac4c283f90c76243c28595df0b362474b1b83a7127645844b184190cd6)) (q (ReplayFast.packedGroup 6 0x4a8c6bb486981e228f44be8ce910d2153c06c878b1746260c80e486981e226145d194fd084a020451e8d3d1a3634a435885e501723c746f68c1310d209f49a196690d9a28a24c2ca3d1746036406d8f1f202e260e05b80b918951f36a6b879f11791f2e30390f481f302dc07c87cb0f9a4acc4358bf11e6125f64be80f093031044492497d9f1e33a24bcc6cf259d03c60788d3a92e31064bc340f1955a03c44b8895d147925d66f98c5c92e328f44b7c2f9122925ae20b8c2692d3106462e40f181e233a2108c27d082610b40e78d9f046a52246ce82d3042203440678f230b723d8a4b3c0db1e3e44ea078c0f11a752596660876712c759cc01444eb8d96448a23fd67f115a3c2a078c0f1155909d620284ea81e309d451e80f10f1a551c23f464581a228d223fcd29182634f42ee864481e328f413a80f108fe258c4ae827d2dae109ca74840d039e25944b385a11c3a443c3868ea106ca0ee24b3c40d0baa4f94504843b152a3ae4add880292cb5b5c21394e90ed245cc2d092ab0e26443a4b1c95d0bf222b495c932b192e5b5c2fc88ad25721da4a8785a10ece443c892871525f25ddc609447f88fe28f24a2d5f71ee22fe223fc427039e2cd44ae847f12c6102c4a249639a52581ca808bc688ff10244af827d2cce0cc4155847f0551257e6949607182509d651e8aad04ea317468d84f90bf222b495c932b192e1da4171964e92bb13b46944959a6562f1a13acc5d166a0f4420388ad11621fa495c88052bee35dc3c38c1301021aac15682151a06018c17183a904e9255628184f91a3124de2ee8d2887a33c2c69442bd857a0f42078ca3d126e03c45558ce71742006464a841b1d8e20e49598e3b1a4d1a7e1c68e4281e328f45d180f12dda34a2078c93719d103961fd869e81c73c2407280e301e25cca49bc9371a75254e00c8c950e7e34e460786b305ee4d5249bca3d12762e8c49b8aac92a34cac5764945acfe39ba4a0d67f115924ee51e8ba32e5e317249cc73f190524de2ef8063126e330c0af93a30722385a49bd365115a4ae4995893591fe325a43ec87d26c924ce9958c1c925f1cf463e8b329257572411f8059288524a61cd8986924b174ca7c843b00622482491c41129f2174c6d181491242396ca2692a4924310ac85280751181247e7499144923b179436780c127424dac51449198b42449a48bd72d11ed24561d39762833704540cd4911874e3552487c7a914dd066e02c819a920f1fa495c8906921b22ac2fa490b871e3552484c41b05b65d1c9d0490783d6101c4ed81db1b72042c01394b888d30884a928468920b3674b3449018fce23b46d986148a9f1e2c23344a38d16139c94c445391b25bea228c7e7115623b46bb94990bed07ae25181eb08a611440e4854f292123fe1d59666919b0fe40b685e308c5225620c96ba911f048c1d092e691135574b2d487788365cda101c5eb031e080a412c8251af121b61fa94b490cb079c1e9960e8a67079caf683d507a6027404b85328c5718acb09813d0266240a36dc5eb0a3a17540e681fd258242840c783e328ad19a620995368c5705fcb0796130c560f741e980c9087657ec46c463b90fa17d2226c5972c3907ae0f5892b089a2692264c5dd1199113e20b8d54889b128c264893b0bd61134487844f12f21f944d092bd111622b42fc84f91325113e99f844f13421da44b4444dac3225bc2f5845712c610742268979267e0e3c4d097230ed225644b484a185b6261a226c44d1325113e1cd932b11f2210c775444d894226a422684530bd6109c42487e503fe58b44cc80b11342062446c84df089e119433488768adb4e7c16d96f48a9f17744cc45378a4a062409c93fa8993177c31d444f889e11441e5c5dd09ad07ae4958537099222542b681eb0bb60f2c4828865089a11442f895eb115a153c48043cb8bb6113422883cb12e213e42f895eb115a25142a7c86b0826574c26243cb8bb6114c22785f5079622ac456889325725ca43b7946083d715b444a84a11216263c25089750a9e26742ea81eb0db61ae49ae89528db7113422895492dc907ae2508081011a07ac20989528adb2254250844d08a21194040856d1216263c36d88ff09891b6e250832f10da26722b6c89508ca0cbc2b686db120a12d4432c4df120d1b6e43286db09da262236dc5db08a6114436d888f12651b6ea2f85b3089e11443d684272582057405886db131121962ed888908c915b62ed8081089a114c22784511212262c27c84c510d2224c433856d0396057443248ff89c6265244ac13f0282128444a8141027a113422984510bb652442378e0e912b22544ce488f839635c2444c4f9089a1144040888e899314dc264890d2bd921860dd880d82ee060446c4533a052240c75d81fa899314dc43084c9023a113422989a10a662224449890d027e128440688959e22259a406c13f026604f408e844f1fd2057447f85319206421a264c4a108a6113c264899d126e262c2ed890d03c618ac209815d12a215b499c939e8993128444a898f127214c404e80970992220c4ba45318942113422995c103c6259c209874312a614c49dd8d728993128422684510102027404b80a11d76254c94f86b912be13244069328912b176c229844f121a57040f18413122222542b6815d0c563c444974911889a114c44592b90a62) (q (ReplayFast.packedGroup 6 0xe6cafb957d0fd20f1caf44975811250ca4a8d14d047639e2252c4c10949066e0cd82cc9277028c00e472f8e5e045c22d40b58bba02ec3678a28810702d451e8951010602d451e897512761094a9c82fd1a79257698d831292a70c141c4957c810728f405a808312a30bbc60947b3884a11fe3c69348810734ec3d98975010628f449d95bd081634a423f8950927702d451e82e318b91ece69d8a3d010625d44ae89451ca20cbc20587b3084a56f4aa389650d96445c441c9530a251ece49d8a3d010625d44ae87b3110634a24bac0b5147a0be46744951964625444b5d33b1e150116216827d082624e402288991d723aecab292c0808b05d40998044924f0ffc0ed48d590f2376a15ed31527b503dea899678816b0af407b80b50f16437a05acd3d016a101c51e96f11a3502d659a82bd01ee020caee832f016903de15e8083147a33a407b88d503d625aa46ad1eb124625aa07bcce901060af407b8a3d11aa07ac59a95dd124e4d744b2965e91ab23540988b3481ef28f467480f712d225ae7718d1a81ef33a415e808301ee2cd24afc59b009903de51e895f174603dc95a897492bf57744b485e923d6257c4b2889112520e3c633495f83ce57b44acc3d31ded131622f84c489f70e3c3e4431d8a2254d207cc4fb01f10af618e842f05790f460a281be863b34ec67483fb147a0c74bb681eb12ba4e7218ecce9147a256404183d1166a0c744af43d191aa3a5c9ae83d12292259664b87431a650c7659a8d291e1622b445b87e9257259fc42189db28c2103c21c831d192d256669d8ce9147a25d4420887107a1255620c896a9273104cb8148d59a52304c78e8d1a910717746a38c968f672514ae0813f0136220a15ec083147a0af467487b30032325446a8c0f12723c1c59849399ca2259246ac7b30106102c4cc47b381061ecc46a8a3d084a4c141e888ad0fd24ae44a895f712b12356212832f260a02d605a89888f6723540418a3d1272257420595bd0f665db44cf89410bed1eceade827d08161094b57949521a21c4c4a987b3266524e6ade840b084a119c4a28e511312254c86884f91271254e13e870d0e2639f41558623044d23560418a3d12aa34e44a98019192a1cfc2058989166259fc98388d511ee1ebc6bb808126661aac680850127512626197899092ab5af451e89551311267e560915512a126763d2888693131b1c28991131312346435c8c10932b4cec9cf49938fd24ac24c7c42729d1259e346839f0ef50af60418a3d12ce263c15e89951326316c68b8b3117421084203942d1a4d264e51e89931a35265615e8083147a0cbc49d80192dd6264636590da92fb101448742bd810628f44ca82bd0032345c59896cf19290af651e82bd015626447f842bd884e102cb579495260a346c70384f921a21c3486c8c5d166a330c64b840701163dc44be841d060a1ebc15e4995932a020a4ccd49512c926561978427260a1b2c05a90da932713e45d18b3518ba022c05b897c93232644046808b15a126465fc80891635263e66a8a3d19ce13e46188991131e2c0a4c8c4f90bf222b445892b90f9e4cac63995c1010258f466e498f811625f405d8cdc8f63177c3d8935692cf1e344b349898d8e444c35886b317f1251609e80a308c903d605c85e527d1020e556808301ea28f4493cd1b1146304a491c417198513d63be938c810703d404181eb147a2e8c27a951a909f02e427190fa89eb4acc71d8d2883d7106c5d14083810603d451e80f102620be459a8d1b2cc2376a098c5d32035020e07a8a3d01e2020c09889450fda1fa4437883b03d637cc62141eb912a312c6f78bb2826303c407a8083147a248c09882e709ea0b9c4518b4b109e2ffa035c1eb00d5014e0f58052812b07ac04a435383d60d4a119c1eb04651e860f587a0800f07ac003479983d61e62443c1eb110d22160f588848f3707ac3cd47a583d61e92491c0831a3628f44518ad117661064173892912462f1a041c0831a3628f407ecddb0fd220ec1d38eea810728f4041813105ce03f427acb8f109e342a098c99107f62d546258e3b074e35f207ec2e71be620e441f92b30f9e04c407b80fc82632b044278b2281fb26444c483a72e6e24a40408b9d1bee2d8a041ca3d131e31740418d1a816b1cf4699408383d637cc41e87df107e1f3c173965f1326249c58883a712521cf40328e9b09ea52ec07e80fb0216009c04180b50262001a4c9c735010203f46814991883610645aa498f8832105c5708c2710d3104c49243c381761b3c1e140f5955a21a407a8ce893171a2c3bc48d3884a102c13e943b272103de62e93a11a5103d659a80f111a61e2c07a80f72a02320c4c1c4092a7d03de46980f1166a03d451e8f7101161fb43e78983174634a405c84e300c603da4c1ca3d1ee21fb443784250f16191c0ae96ad2a7e233c20483831306261609193029307322c6f78bc681eb03d468d4933a5664e8468540f58f1628f47b8808b0fce1fc495988f9130a2e8c4c18407088624cc05b806305c603d24c2ca3d01161e2c0e785e9084e359c32396ad01563634720800b00f638fc8b8874d1fda048c64b4983930626142f28c4b196610846ef498996aa58f45cb49859e624e8c61347c38f8636f2469ca3d166a34f4b418d1a87871ac427d82eb272e1bf41e183bf11a503f603280fc92fb) (ReplayFast.packedGroup 6 0xab274bc71d03f21b8271ec2511ef12576212840b0c26200c4ae931b26324f1c71e495d884a09f40f78613002a2572737cf891ef209547df4e1d84a23e0a707c2af0cae0aa2665c02f07e12e162e396c507e1286e00e80b300fd284e05c8c50815f12a4057931309850c8619093aa92171f7cb1f402d943600b4512412d8182345a053cce5161227e4549402d814e242c50e8e331c624b6450d840f005a17bc287911b025a284cb638ee49217286c48597010bea22dc4218b84921700b450d890a970b0e9421c974d2e71242eb0c902712152c7e50e9126942b19d4a25490b939e28dc50c83f90bba242a509ca1309e22852575c51d0b12016ca0a4a1d8bde1e4250dc5ef0f2228162f7850f1276446a4e3d6ed1651271620b8b70937b1c1c5ca496b88323142281c50309f22c7a26bc5dd0952137c26b40e3992658bc54240a7814e038c50d8a071da62872071c0a72eaa038a096c9c709ca2722071c02d014e038c2ef841b0bee22dc421977b0bbe106c4e183f9074a3552071c12d005a029c07184ff922e4c1a096c02d014e038c4ea85f9116e210c77296191409038e4e189bd13920fd41cd85dd1aaa105c4e240a7805a029c09684ed09fe332c5c280e3161904b6096896b0bbe17dc45692b902e125ae09680a7170104b6016896b0836038c2fc8d99116e04b4575496b9c1e17bc01680a712d617e445687e9253a1e44893859716ce048c70e496b956e2af44b5932a9c870b9c5ac4e1d95465bb45304e198e2a18a2053ce0f0a3a00b42f78e190b2e05fc6ef940d251e1a049b88013001217bc28780a71c9d38663c88dbc9c1f24ec2f786cb1c1e319c70bc791227d383e2fc88ad257251843838ded8e7e324a6f5c65d0559377e0bf85eb277a50326e5d1c5205e03a47c94dc780664f7a6ded6191b1b0edc53e90ee8da71b4c51d4a0ba4ca1b9493446ff9d1e1562369c9cf2d6e283a314c6ff0da618a24dcc03903790f9e1f389cb1372048c5054d7d88365dea6b8cf9922f6094c8d34d618e2a580269cd37d0c9e092a693c2af055a00dc7234d19882610ea68bc5df2bfd340653e83b721c91a963528cf180fa12c253eca7d18cb43746324a7da1ba29f2673c19303160072641c3b721dd31ce2ef8b8a94fb0e9c1cd8a7c98cb2a1c1d08c6498cf1cfc39e8c70983b391c1574c11874a0b8421c4bf9862618bc1224bf1a94626d25cec5dd146d00b65ce8a09005a18c660e8d8e805b2e745f8802d0c6259543b48a2517f22782318ca25137628c45158a1909e218c25cec02d17e22e74b098c10986316d4a574b9d973a5954608d7010bea22b495c8a250e0e28ea5f8c4131862079c2f78791005a2fc46188c1100ae0c2c05995c09863304402b8413146a17bc3c885a7224d3076ab58f3897e31b2c5f849dd93ba1c1c4ec4c118bde1e44016850f223644347b2849514552fe661d8a0e809326ec51d8a0f024e01225f8d3c9227d012651d8049141d2ece1848380973b28944dd8a3b1fd6286200bc7610ebe005a5b1c2f905c630da5aacce1017630da1e2c3c5106514d639e853496370004ad447d781361f5a588caed151a0e145424aed871a0e64635485790ae323a570cf0b19c126a689e8dc6927713fc27684f919e122fe38982ac8faf028c0c747d18b6e01fa3ccc7fd29de4c9a23dc01b0a4a548a1abc09b0169081e17c88be82e722dc096c8432ef502d60c189a88167026c49d402d816a177c23d802d15c21da42fa88ad116e4ae442194ed0e0e2aa2016c0b508f6106c2ef81d50bde15840d0893915da0c5409f830b2b821e4404d9059003a00f40c1907f02163bb42fa8f9d016622ac45688b721fa20b495c8843005a04b43e887d70f3205cc103820b071e4b441ab4aed816a11ec570c41b0bbe5bb4647889f87ea527223dc0b50bbe336427c85f711564acc9ab8c37115a4ae42f79459039a05c496c8ca91c9633820b8d32b18ed02d605a8b81172613e42fc88ad25724cac5b387690e0e2e7a05ac171016a11ecb14889e88f705c405a961908f658641db85ef074e516a23dca9f151a2a1427c838507ea11ea54dc4b10c6a18b43b244d989f22a6a05ad61902e217bc5498cd9195213e41ca80b519ca1da41db850f21c902d65498cd909f217e445787ab0fbe22b495c88ab2686586465483950bde2b8463b9629090e338461b85dd017602d426c8cef0d9a1cf43c8877b0f021a1cb4e4ae195262b46093964c913f58642439027113e409c1fd8ad118a230ac2ee838d1aa92b461fd82e71be64e6c42085dd10e22b8244fcaa314f6177427682e72419215e65b83871a49121e2f5842d258207fc0c48eb882e3104c0f3817117022e4c5cf84f90bf239b44564171927206842f7856102fe584c57688b710862b445888b1b0a6e04fcae0879120b2026c83f810b003a00f402a80570a1e05c47b290c9221a446c243849510ae227a58dc0451be63082588c5ef19b213e43c8850f22352b4657688b71086583c20a977b15a12bb67858ae1a2de3442568ccd910ea3382555c3850e8637aa4d5c4f10be126a60bc801c8b5313dc39e86b10f0223cc47a88f7111a21bc43885f10b5616a426395b30a6926962ee8d4890eb177426f8d46816b13e42ee80b510ea17c24d0c6cf15450e1e1c39398933f015c00e499986ca13d46ce82ce9323005400481569313)))) (q (q (ReplayFast.packedGroup 6 0x5864813818f103e5e0476388fd1835207e53b8a73155629d20c7d6190a6e063c42b881d8bba352458888b710860fec21a40418082207493385dd1a9222b495c881f273e2b1a40fc5dd1a9222b43f48a62903b0fec20c91c518e1010694c8a7b008225ac905404195c617746a488b7108622b495c87e9115612a401682890ac207241fc929d2e6258c4698811d023e021cb72946111fa219c3578725103e09ec1838831204e30840c896550082032440e5299a5324ac620c920aa5470fe48e25299954610642ee83fb05c24e72933cbaf0cd62b7a905c3fb238b0e9cbc14dbd85c2232a48ac5dd1a9222dc42189151a031064680491593e60b9c48a4a639afe2ee2524ca631afe2922680c2db25d131c653892e114ad30761fb94b4910f0fe4b4240a7814e17bc3c88887007e220e4418a24910f14dc6de4885a2f6340236dc6cf0db5207695c86150d5600b4b64897b081e086c60e48018d5e207c44340a799c2336461b8a930ac2029c25485dd0be622ac45693430fd24ae440081c9080e35fcb1781db03b2250c0478087023e1e1ca4887850d5e1adc39c881d110a001c36880bf207520069cf8ac8814f12a42ee8a930ac20a246a488ad11621fa495c8805014e2c244bb852903921854a3b8d7713b6524435786b70e72023c043811f103a2004442800707521a24030802b046209c237ec12518e11b6e35a86fc831f17ac8e286db0192031451a885d07a602740c781fea38b14dcb0c8b110ada2a345428aa914e21d0c18284130142569caa7519d87ee482a8bdc5eb0a3a1b6c6cd80c901fe21722b6c3fb0ad91f46383933b13491b6e2ea85eb0db6027485045378bd614dc3e8809d012e240c0c781fc8fa317ac29b917b0a62063c48187d0a2f710440a481e28dfb0b7c37e4915922a29c2852c6b118312f965f28c3505ee2eaa5f2c2eb05ba2f925dbc915153d241633589ec8fa34b041ef87d12141220e61b8be72b9e336242dcc05114634421b8c8a3179901be17f806f05e62eda01fc02d007e0dc4aa347b584fa24121b8c02d007e4714ade8005084a09f4441840b0f6a216c1d781851ca213d48528e931b56284c15583f110065c241b8882f0da614742cb94b090b700b4002803f0f6a47146a995bd084a09f4205917b27825bfc42d83f106263fb6313862f04fa3fb473e517b805a00fc00291c50f6a56f4212827d0816184c36b870522f6467499951c5805a00fc44191c52c3223fc93351c5910600b4002803f0f6a109413e840b238a599c19882ab0e1e1c4cbaa974aa38b00b48e2803ea523102c892528f8662599a8cec2ab00665bf40f747b580421ed496b403f910600b48ce803ea307280c4f080c1146d00fe0168883007e460c01f928f0059264e95c8992a51f109c10185eb039e102c424962d08823bdca8e8e4722e100fe441803f24cf27846b0c87d141d2e166b08b84807f220c016803f0bd61f944dd8a0f2a02273a01fc883005a4674441802d007e5ab4211842709f900fe016803f110646766a98049ae02499a01fc883005a012401f9183aa1e13f68ce89e0807f012401684fd0816073c2f58427109258640ff84412b923bcc3878dab007e37ea024c883009138766ad927482df101c0b7425784ae46bc8c182531f41095e12b82691c39454e199946306d6163a28ac26722a513f644185ef0d3213f428a976ea4cf17d450188ab256628dc9d089e0a34f444485e825521a1264eaa68992a33b2864bc889baa2d340345014b27a6fa2c9c1554ea584da094c8ce4a0584da097c8b44241848255a433c8716856f0adc752488391062812843d0870b1d40ee2ee95069b97194c1a44dc78eda49ba48fd03b1b9603cc0758f3a920b08e448f83e107e1220e6e38883005a375c4824883805a371c04989052b7a354c212827d081617bc44196ff27823c44b3491a70626189c98d8fed844e1c141554883881656f413e842503de00244418af2920b00b46e3842504fa102c2f78093120a4e44b0c950f000a4834b7f93c110b63c441b489992cd200a435f870d0e1259e449d8feca41b184c401835f234d429611d90a4920b00b46e38093084a09f420585ef272248343c691c5066208d46cf890526fd48366e3802d04fa212400291c504223bf4387871312765dba8e2c3b9272146fe5519791196d2fe60068bf8942709f42058a12a34f45ec36b878ca2f7109413e840b278e0fc436c87051b55024e01080930f6b1aac3da491f862208ec48f5173a6561e0439e8b60a2e30cc415451558c965a2a8a4d6dd044d44f61f2811b1c8d432654f8b932f2232c26e3c5ef0a1e00b486480d9084e371a892c4271aa658641dc8440a217189c98f50dd8e7e10ca819d033234e039c7cc50d9a7ca02ca864c5ef0a1e2bca852c76106f9423e52b93071509421e2918764a05f1a04a255029a6562d9a80ed32b16a12b5e9958ad6a037091c2c55019855e383c3604feda772444271ed01921b6039c7b0403f87ca00fa6e3c5eb2f6d284e9998dc7055502ee05d80b7142502ee5cd80bb16b1080e00d800d2d96080a6b8d68f055d2e166b8975104d238f2398c3f1170a1cc42c64949929247f27f4d4cb0b113efe0d38f3c9e2309f42059553266506760ce8f589e13188ca434f078b922e12775d1bf1dc6497c37692669dc71ba437992609db307449bb4e9baa32) (q (ReplayFast.packedGroup 6 0x35fc5e646af915622b495987e92746146e6988c6a86034dac47f8af0815f020484b402b805a17bc015878d2a8e54fc20486c7226e1ac435c8bcb2a022b4a015c02d015e406c371802d085e037c1598561039219ac203958b2a022f34a8786af0bba12a426f8d492922587c45687250fd24ae46bb81d90c2a047c260851b1042205c3ff8301005643349be90a28d5f1abc5a340af884a09f49c8840b0bde245c456886b257259fc594932b09be02bc22e8af11b3e425c0408d870d564aac6fd93cf299a16ec70d93470b4d4626a878af0922f245c2fc499984fa4dfc96b8e0f0002266213ac6cf05be09d28c1cc7d2655129e25390bca1930b94ac450bf812212a426f90bd8e7e57ba85dc875193920de43888372b5516a65d3840d2e4616a45cf508f969e40762648b9aa0372ca42648ad49fe7137c5cd4f139322386413f8f129def17746024cbd82be0e5465e4ee389be32da3f7cd7f01221fba720c2d92c7129a6534871e9c3310340508e832aa211925e9c5dd12f9021e5c985df219217d445692b92656543c644402d810e3124016808717a6586468885dd0bea109c2f581ff02ba22bc3ef8a9f19ee32c41ca934e97a7021c5c980870842499c6884087a532021a534cacb1d2d245e26f8b9b09be177c2fa88ad0a0e2ca2101c917273d021e043803f0406280c5dc8f1d18a129269cf89f284072924043803f14d217ac01696592a3a109c101840d039a00fc7f98ef71c82396c232807b0b72055c19494e894d317e445692b911564acc53493a115af4e7c5a74a6995ae5c045344ad78f62573c5a34a69abd627b2524c087007e02ac2f7850f252e3fd23a3c8791a911ade9cf8bb88d5f2f4cbc88a68848317dc45692b914f64cdc8a94233a63e298210fcb672d722e9a043cad7005a17bc99d80870e8e087c20494832305087e52481ed26ed021e99d8ad7005a087c70c8ee30812520c043421d8d7e0872043c5f9115a4ae42f78b71224e29849cf85a7169e021c3b48ac4810f4ae43f4861513b635dca3b96c9023e1aac35786b7004e1304043873926fa08cc12091889dc738642fc88ad257240a477196af211d38662fc88ab25664e840f692e095af4cec01685f9115a4ae48df8e1914922d649cf84270bd614dc42481ff03122ee457190bb120529262fc88af0fbe22b495c901d084e17acb1681ff0312057452494e911b229ec1c192d508c929262fc88ad25722b5c9488a489c3300b499d91bf0bde386477185370ed23e745c485a7173e117c87a4ee3881a17e445692b911564d0c2f79029084e17ac3f296592c5a07fc0c493550b4e02c446c84d71dc607a423a86cd217e16d480d4e19805a087c99d91bf1c322124ae4938d217a1c248d3538d8e2a3bca85dc21b2d9138662fc88ad25721fa45c48b7114c22b14973861513b635dca3b8087011e047cb6486af0d6e130439c937d046643cc85d83331c3122fe45f8108a37f07b48df9377a2a629ea8dfc5f911564acc9d091bea6d72becbc88a56a67700b4b0c85f9115a4ae499d950f2052543c2fc88ad257222ac95993a126ab4cac647508fa11e374e95c87e91ba64cfe9cf8ad49ba735fc6e98bcca67717e445692b9005a4cdea87932b18412ea62fc88ad14f62b8c9948dd308123082524c5f9115a1fa46bf8a491ba62ea2994d2b915c64e7c9958bb9132630823a3d1270892169c3b483b8843f0014994414f8e8e053c10f50bda1a2445415c90bca2435dcc08050bfa1a642fc15c9120a65317bc286911aa63f2b146e98b66a6272bec6bf8bdca037406c2c44d438742350a973cb4f1afe2b128c1d18314f54b865518b9b0bbe5e442fa8cb7115a108c22187e92692323c6988b28a5a327246bf89eca52f28bc4e7809113e5460e8a98ae30886374c610515398565e445ac50d994f62a8c9d08a609d9f4a5c5c94bf9834a3b3a36dc4e10db52f9605d91829437391c50d48cd80122fe2229c41f11990d4e00684528097012c1a9406f97ca037c037503ba2a6524a771c4df20752c6e37a8ee2911f104c86c466f87fe223a19dc33b1635013e337804e938b106c4e25171807e020a049c0df0125425e9c8827d084a4b5c205917085170e6c145429b87ee0a6a336c3f9212d118e20d846286a719b41a94dfb9b5637ea967c3950eed3c0e2078f02a57b106420d8b58a56b0fdc6aa52b18832280a016d2b11a224ac401684e519ed4ac6016929989e2137c67d52978bbe2c42933cc490182255a539c5df14e617d2638c3fb1aa9306e1fb891096230fec488493b92765d52555c419189125ae1fc8d54910f0e34443402d92d62aac0168a7b16b2177c53985f691970bec4654aab92d630da53bd4770e4626766bb8615011e021c35786b7133929d62ee8b9a94c70fe494e81a5129925ae53192b112d529ce45b884329d9298e531802d2bea17dc45592b327423382531c02d170125ae549802d14c25ccc0608aa2903f106440f491590863402140c27f050212c2442d39f179d216e20783bb132504b6210812c903b31244518bb8831f57ac9cf86b90b56547a053c66b19b101066bf8be6805b029c0168c490832482c54f402d814e0104016818f18a21774af58bb8831f20740c7885b146d063e20c8537031e5864442481d8832245429b96191039215e1fb9470903f0b6c94b402d814e010401697230a6e) (ReplayFast.packedGroup 6 0x1d747718e8288f3304c2648d288603109ca7496d701422cb4b9184650b6607fca3988be81c717bcbb683010bea22b495c80e30e761d9c23c91528e77543c81486d19d9e1ada071d72301c616840cc90750ce3058c0b08b7086035db4180863d8bea22b495c939f18250c0611880e381421194b91950f1e2501862b1886680a3014401680611612038c117901a81c72cd456287d306010186028802d01c6073c21680cd00c2585c2fa88ad0fd234c40208c7704fa4d4c6cf840f048308d46ce406181c60144016822f048205c44a384df115a374c3f4950f0ece0182117d29f08ae1704066842d039e200c9a988d300b21b5c12240e380a200b4bb680e30bea22b43f492990081038e016976d01c6251c45687e9257208bc56b87250c7a205a117c40b2cfd038e016976d17d624d411840bf87ba27ea028c02d01c61d9c0288b3512fe2bea028c02d01c60142030c97f262501463b38671128e22b495c87e9116e176c0e4876700521d74615875912da32dc4ed84a9023e524453b85630ace08bc05f806100a119c60e489a31986101cac580291a521d6c3ab85dd0952137c6a494912c3e22b439d87e92572276c3c3811f100111e6767897f16e108c666197911745038e01680e3046209044a388ad0fd20104a878724848319ac60940e3805a09040718231966a2c243e9918881c710ac0e781c901c633a4b0b8977186e251c3e9840708a222b463b87e925725b24184840f132635dc4ed87870f0a000410d83f1066a047c25c873904fe52447928517227a338401e899d0eb211e434482310da219c2071d50f01c631ce2ed893681c717bc5f585f5191e22b426f84070fd25b24b0f80e313b620bc39b811d0ab716942ad4241805a090459a8ae31d9e2b12120c02d2eda09045c08beb0bea102c5b38c7311590906016976d048217d428388ac9d9f10849504241805a5db42fb88ab25660904674971b186d0906bb685f7115a1fa4698840b048210849508c9718e70eac4c9402d805600b454f4901907224049744bb78bba31ca016c02d007e3b3c0158a3117fa24ec1798bb69d9f021c0158cd894a329445184bf987f2177c20d85f51aaa2fe445d402d805a3adc043802b19b22e4c20d8ece94cf018cb86420385e258e2043c203005a021c75b893a94a32ff4b038d108407021c2f58203007e00ac5fe8a31080a17e445687e9257257dc5378b210fca34524daca67136a58145284203805a3adc043c087005700ac8b9820324163c744dd520b80562a8a101c03f14e100ae8b9893b241645cc015802d007e17ac101842d13e62f741ca81ff0bf2057445787df00c606ba968c5dd19c1482eb0c802aa2e700ac2f5845700593fce1c68c789bd317746a48e83116e105c1c68de882e305c46024d8d915a26920b8c66b165100ae0b8802b14c12b4e0a5931f1b1905c60b885df00562a4c4a6c5f5116e0fec42183a5129905c60b8802b007e177c4dd8a7114e713e4af54171805a00ac2ef85f5115a4ae49cf8a7108162664b3f8a56805700ac4ca8171115a4ae4015803f15ad1ede21493cc82e317bc0158ad30f6e00fc3c8912702e21da42d34171916e210c45692b914e605c2569c02b127622ac95985df274600ac01f8ad31d0757ac5ee4ad3915a4ae4531d50f15a5272611d83b8920b24144e447b780561edc4cac5f522de5c023dbc02b007e22b43f492e7116e210c45687e911564acc015803f132a106c94d8a63139e1edc56a49958056265445687e9007e01024cac02b132a22b43f4803f09be13e496849958056177c456803f102e543c6e9423d847a0b42015c02b1d0626547f989c524153a0e7418995211f3fcc2fc4e0f88520734209827d01424bfc70784f51d2636749b44e83915a4ae44ca908f005a2b5c504c429039a104c13e80a11d064bfc719800105421aac06380cb25b20c3c00e8a0922e500ae015899517014cde0a5931f82764b8606380cb00394b5600087b494e7106c76385df18362f324caca73132938ce21481cd082609f405090ed09ea383c7344995a11e00ac4ca4d8d88520b44b0d82391cfd26562ef8d8d0bea26545f34d8d805a17bc209827d01423a0c719879103c6363419a83a921dd4a663f48b091a62499eb3f840f18ed423e94c802b25c2423c2f7879121de4b543f888f915ad423e970908f24cd4b8694c908f0bde00ac970879116d243ba970d08f0056177c2f787911b1a4d9445588ad25664e8c42d8afaa533423c01583ba957b2af43358b46a4cf177c40b85f4a11f00b401592672532423a96ac3a72951423e2f794590f2238c4877908f25b2469a94cc5ef28b21e448478e3125b20ef2020c04116114a466bf8be72c623032933c02d005638cc93385ef0f2243bc2ef85f5115622b495987e92036101c0ec8d7f034a4a6c5f35267805a00ac71983830bbe17d445b8843115a1fa480d84071afe25345f34e338bde1e447188e3325b246fe1de90ef234f0e743a94e198a1a041a410c2f121ad00ae410802d084a00ac0029348904300b40158821211e266613e89991c31386e206979927ca2362410c02b005a177c2fa88ab115a4acc95c93a310424cac9cf8c6b13322f72410c42529d21034a87882115a74e7c9958bcc9333028484b49178e1a0b42410c0a11331205e45588ad25661fa49d1931288a3101c22847259a62))) (q (ReplayFast.packedGroup 6 0x104cb148a8103c61f042dc81391c8e37620d8cdbd16b1038e19885db0bea22ac9598851115a4ae4071821f13c2283c1fa96b90f0e06c4521421f9c1e38cc066821e81c70cc42ed85f511564acc42888b7108622b495c80e3141e4ac476340e381c63b1c20c9723225e3162071c0a1082617bc5b397231502078c6478d950b66038c85d4331947a24dc2fa88b7108636f44658c5d1c1e34f201ec051007a05c627c896e807b0144016803d02e20cc459a8afb15aa176c1c6841725690cc61fc8331128e22b445b87e9108651c498943319246330c7f98c1282e300b4028803d0662176c2fa88ad25724cfc028802d007a0cc42ed85f5115a1fa46bf89f300a20fe42ed85f5115a1fa40ed929d023a35fc21792910e4a072445592b310a24b9c95c9343005a17bc28394610f0e1cdc25c949106aa2ee43c8855b26fa0334184842b06920d1c1eb8ec3059a1b340b8836d06d613542b18565213d0d562ed85f286632cd460989372c1235fa01ec03d0662146c2ed85f5115622dc959882d10862144344873b139e2b145718afb04fa10b4066838d082e058c166968504560d5239dc3f90bea22b420789112cfe409a344c5db0bea22ac41684190be60f041fc91a115f517ce20c89108a372cd44918cc3071a0fe4b42883b0a0e4712198caed0662176c2fa88ad0fd217cc20b851b15f517ce2fa88b710863b1c6aa83f915e10cc649185f2807b1cec3da85db0bea22ac9598851118a22b495c8309007a2b14571948d07f61e1c3558daa807b0fe42ed85f5115a1fa40ed808111564acc42888c50612103c469803d023f103c13e8df1291900f620785db0bea22b445592b310a2231445b88430746234c1fc87e903b6020496b8435082a4a7408f811d039222bc3d592b912c24ca4a3087872d921ce425c821b0662524413f85171e4a44f401e899d0eb21a243bc48d3acfe2d62462c41916211ed61848a3d166a2fe45d187b518ba523406694a68f6b1ed426f8d288f6b1064951473b885e17bc3c891be8be7325c7098b348b531cdca3041b18d5606c2028c02d00a217bc3c880ae89fb06c427a86bf1d263674aa143c59db2055a0d8c27d0856104c0e692ff055636ac04d87b507e20b340689144815f1694893405180a200b40d88083078a00b42f985db0bea22bc3ef85ef00c616a41d481af015e05845b883ab11fe13f45ac46db8fa631aa2f9c5db0bea22b495c88af0fbe018c1d480af035e058481443c5805a06c41e2808289ef020cac88a18878b176c2fa88af0f561f4c50783c5084e1da4a74950f14760e0c50c875d1d0906c601681b109ee4a5c27c85f3166a2b54368c5db2bd517ce4628d7689ef06c48b884f90bb617cc45787df115a1fa427b8f7115f616a60b18a6689ef06c48b884f90bb617cc45687e909ee00b42f783ab11fe2ea427ec3a905c616948d444f79ee21f4c57841b1805a273c51e8947115a1fa46bf81b113e50f164f084fd1d9e23fc50141b1939e251c45687e91a62283c455882d0816273cb3f899314060e0c1d5873b143102be0d881af023a05743d64051805a014405785a92c2e33a46778ce109ee17c445684a9078a57ac5f343c5a5725c8c6728db90a320f122d4c5a90bde39922d4c02d0bde1eccbb686db11a613dc48c85f1115a4ae48a98ecf0b521b4248ccba31cee330a469ccc72f222e9a36dc5ef04651b463688ad68c43109c0508b2d08ca16cca74962d270a07fa123c0cd0c7908ce211847e815f0144057862104662c2448c8cee846700b436d82332b222bea119c6db005a091c066929f0466536471f852f815a0402123c5db0bea22ac41688ad0fd214bc0e480db11a6091c45848d3ab2230aa123c4a909ee176c2fa88ab2686091a458d591196d14be2138cc71676058c6988d7f193a306420482330882318c1c1852e8db7176c2fa88b111ae22b43f488ab2686073c49a89190db6115c94f85c111a6406a36dcb29084e2b8c06d86db0d9e2b54514840b01621104806836b288524662ed816e848f1b3c51484d5292202c42b194430052091c7454817aa1e323a310c0af00a200b469e8ce9166a13dc2138d290bba35246cb88ad1162304c3f488d7081634c42208c97075608cc62e8f1f0c4108ce213827d117d02be028802d2eda24642fa80af115a2c2467792b9285d02bebb68233015e1abeac88b70815f17d445687e925423b3c9b588170d5e0efc8a980af03b508cebb6896d174e13dca87823292db17d445692b90fd24a841df8db9126b2cec698950f19392466bb68d3d19d22cd45d18d4f115622b495987e9274634c4661950f192d18f6215863d03f51d6e20693d52a7e033422b929f0b6618f4a2f875b2709245e6478dfd1a4922fe06695d5253d1cee0b1852f8eba14ba31ec7c1030e236408040e388561f040ff81871a4e0424389891880a3014401685ef01c618f439d48018ece25fc654463d884a4d2431e80cd08ae4a7c2d9945f266a043c46c875b80b21d5e48b81068c7b1094a748383269210344cc85ef2eda18f42fa88ab115a22bc95992b90fbe2b5c0b097911b0a06ac058811d0876041c2ea84db0e1a168474182d106d641d231ed76d133218f2071c051005a17bc071873bac2e17d445692b90e764e7c5f3473bae460c063c8891881c7014401680e3060211e42ed85f5115a4ae453187670052) (q (ReplayFast.packedGroup 6 0x1ae4179808d1bde220443983cf101e36a2100c51d0b2a17442f4820125be033c2438e7f259621723d3c97b02111d4e3ae91de8e771784af24739aa4e1e02262c45f236e181c8da42eb8952137426242af873e5692097c5e1095213746af40f58836072c182828a811f1c34083402581ea2ac40478025025e1e2caa3412f825e2a7a150c78b2d5d04be097840b0f165abcb5683df14ae43643fa84070fd24ae40ed80812a960aba097c78b2ab25ab420a94fd01023e3c15089bb17ca2a8c27185e521f62a62012c08f156203d454f80250a9e1e2ca9f840914e2295c54286b90e75009654f802505d60a8409742eb83da04bca7e8aa317ca02041758a7114f626ec27185e5082a0b746d3412f94e229ec4dd8a5708061ae409742eb8f164d22097c27905ba1fba012c78b0a1629a4012871b0ce65acc34b402595960092047cab105d6023c549812f153d1be62e88558860f5b1cba6412f860e26ec551812f14c204c452b866d9bb61fa441d8eee825f4f449598839025d0c1e8b0955914c2295c20d969b150a103cb3f883b025f0e94ba6408f953e023c549410d880e430a047cab105d6023c53d841913761be417385d3082639c4494843b15520534542408f95620bacaac8a5714f610640478081074a3dd2047c4192d362a141d2840f2d3607241fd9737002219b47ba84350d561ce4047883b055e1fa442d8277253a0d34403810d060e1e9c09742eb956203d43a982eb153d21361eb82831cbd0bae5498a7105d6228c4dd42eb953e2a4c1758a708b5b16b424147b5874a5cda175c2eb22c229842e9850b18762a146c587898822368c09c875991b207a23a9ca9f14f629c440f8a928c27184cb3496ff1e211cee0488788870b10641c28305109a46721a4c30906911c9601492f922451be65498a57112a26ea35bc34b020d1a262f393508b5b412c2d64663a1523f0c13392608be72934547812b14fd16b633e87fd05a113f61cf875281eb2ac454f84fd156603d436386b1104229c2175c66b14ad03e607c808d0116291a07cc9ad012226ba07aca9f156603d407c82a19f1e298207cc5ad0be503d607a86b10b5a0a84a7e808114f626ec17580f88543295cb4189b1123a26da07ac0f514c23e3c15040f58b5a09f421286b113765a0c52b94fd010226ec0f6966915461b3407a45f393765a0c52b45ad953e2accaac85ad0d62295c53d942f11ea2a8c46b84e10d9e1be43458a988b5b5564150d391070609f421286b10042102c52b8407285e4bc44798081104e4ccc84b82a9150a0854150873f262d042e74d83e51b95025608580948ac70e0cba6455b8e6e54a227ec4fd15622a4c54f8ab307f636e447c88430cc629ec2ad841b14c2458409889bb114629c22add4e72f0e26ecaac8a708a3702cc39a44fd95622a4c54f8a57156650bcb4188f91376210c3318a7b22c24014530438b871634c21adc75d29c1047e08f803d005a0d6c68d8947115a4ae43e9870719121da468a435b807a3364016803d1a36251c45787ab06b6322408f87691a2a1cf4967950f19610d6e016803d0fa6346a08fc02d007a0d6c59083fb17f2346c2ed8947115a22dc3f492b910865cc46988b9319125b94a388cb1061202041d3891108722aac149811f17f90d6e01e84fd0a3633645908947115e1eac3ef88ad25721fa4455882d13b651dc08e8737127e32c40b1875d072a06bc1ad825b0ef10e2e09183a10715146e4a388ad0fd22c846988c8889fb00b401e8d1a8973328c23b8c9e89671f0442f80c5146a217473f83d5013a2364792956288f323b425988f2889f1d0cb6f43c18826028423c43558856104c0e7827d09f901be0378a00868f0eaca47421f80c6595a108c16302c2275a0d8c62d1cf904b626f812c82e3137c25a40e38742281a028c2830f6d00f60288171007a014401680e3042206c410f85db0bea22ac45788b725661f7c4218851068e0d541e089f310ae28621e0c42d019a07ec960815d0b66368c08e83a703550d565a7885716e10d1e2ed85f5116e210c813835504632f746808c2a843f28f46618c13071a0fdc118821e83632bb41fd81b1010628642ed844e836306c41fd8aed0462176c6aa8417196e137c6f442319246330c21a883910824acc438894b1746115c69485d91a9106c61fd8aed204e06c42ed8d548363409c6618c13192e317418283f7036221b413c85ac842308441a38231010628641aac5db071a17d46aa88ab078220b48d042318826028411885db254217d445b884306aa11e6b1481e30272240c080435591fa2dc2118c0a10826330c118838d2c52078c47e811d027220f4485853084230d1c5768210868f105c81389c514320cc60668e9c842308442ed8c70842328f464b9723225e34ca071c03d00a200b4071821106620d1c2ed85f5115622b495992b910a229241aa8ad6868f28f46098937068e0d5606684570f824a7c2d985bf030e431c7b1434787ee07ac488433181c60cc42ed85f5115a22dc95c88431b7a1ada198cc13043f25a449b8c1a842300b4028803d01c608442ed85f5115622b445b92b32572210c4288a49043e091c56b421f8d6e10646808ec717990846071847883630fdc4b4891081c70cc42ed85f5115622b445b92b32572210c42880e3036227846de88cb1406084452141b1843e28240d8421f8142) (ReplayFast.packedGroup 6 0x2eb666d897d17bd2e5620c85dd172a357c5a34b559076210495c887113ba3c2c4de4adf880a57d44874adb825e2e02563c8b710863042539c7971eca1a6475a49f5851a30824f1c40f183617d2430c13f10c25702090c41b0bbe22ac45692b30fd24a6c0fa929d2e6204a4090805290530ec42f789e30b3a5d92146cd4f105204bc5ac828d13ea0ec4a6d8da90b2e4b124fac5df29b636a44f18ae3080e243c62c49e3876204fc232895b8376025c04e80b4851b20a45aa812f1a9e20a45ac895b065e0a34563840713c6177c2fa88ad0fd20d745d6428d96b2256c1d8840914e610142ef81cb0bea582c45687e9257227ec0ed878706060c2414689f5083e201a539c32f16b2177c4e085f5065e102445588ad25664ae4bbb87372a0a2b647258ade92b7177c4ad8bb113c6243c1df8d99175d256e2ef8405121e27f45398c40905304bc5ac882907f6177c20d890d25664a6c0fa890f0396353c0d085f518e222b41c1838f0fd24ae4332809528c21cdc5718411027e56144598c249053256c0978d4f16b2177c0d085f5115a1fa495c882915b6101ca3b8b330e6e30bc5e9840f2a0a308c20f88bb012a255a5e9cbab0cd630b2414c8b3105230bc4a7917113ee36f46164095808e02540ec469382da1a4a5aac03f2a1e36a25a9c3fb121d20a65a985df185e5c9c48744df97ca403a0a1c3af02fa525441483d51aa104be0a1812f09be3084b238c36902b1e342be44df825e353a25ac767250909d63179680825f04bc26f881501b612d46a98c8f193a325c3678275179a102ca4a8c6b0ece0b943a94275991e09d464e44df896a04bc0a18b5518ee354cb57840b292a24ac3b38c97191e322463584df0eba08b48c791770e2a3e048cd4b55825e211e5e68c8f0992322240ec75d18d51cce39983128117022c0448bc0902b04bc0a18c768c3b581c64744b5825e36fa160c4df0c390afe57f8ac917a62c02097c143103a12d4b23891919520b04674876719c24b4409784e5199d04be2f888ab26863364654875d0bde333c23b812f09ae0afc3c891a52696495a160cce1083a584c0588ccf045a0b044238be6858309e416c82c1102a21c46cb44b5903a050cb2384b4914b1d7450c45af8bb6582c6bc44b5944a229425a9171128e22b4455840f19c22d542d78ca906120eb44fd45af91264d0c3ae8ccf08ee408c2d79728914b12d45f388a519c112d6b238b090822079c5128cd919ca13e4ae784b522e22f9a442c8851941374e3ae8cb69b971b3c67040f1823e2a4a043c5ef14ae26ec6e5808701e1372e3b48aa9153e36f627c84b4903b050c08f881d1525365e2ee84e50be12a265998a88903b17bca878a8d125608b40168aad0ece1d742d29194828720740a18c2099470e3c651481d828620746e58d971b7a323a6cbcc8f05c2365a6e5c1431b7f047c5424dbd8bba2bc4644853109be57ac5e645318cd22cb449c81330b6e14c26cbc5dd0832464426f8c88828720746cb81431a9e046c57141439a9e24648138da902fe26dc0a18c51037617741c1896a9b531d9c0148c2b0eba31726d3c38d185529ae6bf8a6a9a172ffc40f8d0a9b2f10bc2f7879105c2437a6bccc130eba2f7248cd615075a05f43e089189abf0b6c7384cf98bba2ca2423c40f136e583c04f821b108d046e96695c1013a025c08d4c7b936e050c0bf81bc903b31ec5018c7b103a33e48b84d4f823e29ea67cc947116e210c7774ca38eba4eda4f7c2db13dd327ea8e876a98f731ec20c8c9f22e20b846514c9f885e450c1fd8419086e20ec95c8c9e9947176c1fd939a993f29245184c7b85ce10bc7164c5f8bde02ba60dc99311591d363a6803102012fe6063808f13590c5e1fe809116224e7c47688f710621ebc18b4beb884255525d4d5ed02822182588c6b901224fe49cf4aed881a5c4a559d5af29fe1c5a3a8d32b0e8604ac3a84aab82ee5ac2547c41b2f0d29fe115957e817b02f4023890694ef10ac63d424f849e3dbc8b3825b228d29a60068009033d093e534824f04ce3dfa534d199049a3f5a533ce8d1c3d298e7d28fbc949b00e4238461b8016186a16ac65305aa1b22523c09f1c6d28d633c80ff05a128a617d8d3e9437286c17d82e118bd286e61982e519d5225e14085ce8adf146444b856e9413070c19c81bc830306040bb897a9403188c98c8e7c93af01640e149b7ac260c2c481411b9d7616d42d981ff03fa0f7406489031d62046a4d8c5970a3a24fa4d7d773015a3a3c96549ad818e586a4d1c279106126769ff810091a70bc4469497fab7e31824bbc15f072a5e8234fc4170d3d20ae682882b2081258e3b38963198925be0f992b310725e324b6c3f1058e0e024b0c68b09ce1c024a5d4450701056e2b7815b2aad24fe6ef9612926f452438c493584860e02491ce8f037924660628911826a06ea462c3ad118914c605089030a6205ec50d490b882624e405081e3020204cc97048fd827a0792469c21722a1232e94f80cd02ea05ec4bd8100918b0c24b3648a38b3a06fa440c12b110122561cd8b0e8f930e6c3e44135826a050c00e48818e8235e242fc2f519f121761c78c7888a72f8c0488b04854b0e3c229420b8a320a92104c209041620c242dc2f7080a36fa42bca4502da292a428d73d28263a5a29ac5190a691fbe28c8e72890f086c00e43cf8952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100cade84050bbe27444878b0093a3101417693fc88070014ade84030bbe17d445687e925721e1c6d98e2c92371d1c6bf4911938a10da482c5df0bea22b40e58407121e19945ff46d7865a2d3a222c425000a0ec420485ef0dae1112226c5df12090efe5bc897d168509be3c891fc84d309bc0028269076217bc2268911000a09a41d683b107060efa488c26f000a09a41d88383065a27444fd891b2b8202044888b4313b22dd450ec4f9031d27ee00285ef0899246e002826907620cb44e88383123657d41968910923727442fa88b7108610e450e426f800a09a41d883ad07060cb404185db12361da452289fb0bea22ac9598dcf04dd27ee2ed89fa948b27442fa88b7108636c450ecb43157227621dfc5df0bea22ac45692b3257228745d689931b32392c1df8a6f194928762ef89fa9237020c2ed891b0bea22ac45692b32572373c4fd8ca5199a2f3a4fdc41b18e1246e4e885f5115a22dc95c88431b622de46668b4292232d5421c46d7acce1e4228ac3092b2e014409a44d98bbe29d2134d66704d101460e9805084d317bc3c88f650bde1e44877826921bd0cb626c8005253e0cb40db8515163d16be0668e18865b14542f78791224e001426c85150bde1e440668edd085a583c3b38029253e06d42d7832d1df222fa196c33d065a3c0408045afa1de1dbc89f44d98a2a10b400284d90822079c2f78791224e583c2f7859c89b3001426c830902fa0eb4acb9615019e244226cc42d000a583c26c80828083010466c425ba2ea3e4412d91d68a2b10b4982800489b31d9c014875d15f616bc50c4005800a0c5401e85ef0a2a23fc3c888ff28b238d2002c02d000a5db450e8529023e0c5426c85f5115a4ae436b89fb0ed2047c48d44d9800a28743b484d8943b00b4002811f1439246e549891b14ae106c5ff49fb87560c2420485df0bea22b495c8a712eee27ec39b8ed714ad2876bb68a7112fa2aa2509cbe7199a3392502c23b176526d65a18adf16f11d6e2ee8b468daf296c9cf8a588a2b047c01680f981f22ab226cc02d2eda17d408f88ab115a4acc3f484d90a2a2a7c6e793128a2b00b454e8a6b14a5136652d8a451afe296226bd3c12e090b063588c4684834dbca2a41d7848228140eb4241a3b214547c941a5ac663a94b7791d8833706947df4005858215840028c5e81f315843b393e70051021e21681cf04fa367c20782411d91001600285ef00c3543c3c84005943a001408f82c10ac20c5401e806103aa1d6c04340618582158418a803d000a1d9c014811f085a102422081cf033602c406684d90bf222ac551806114260c9c389870f2e9501869a185db015626d407c84a909ae3624030419b862a00f408f82c10ac210b496081fb0b82066ca6c8e3f291a02b42978f67137513665f88a5d09b108f636b823c94bb13b45f849cba69a272c1684005800a0b042b08c5e83370f940cd4a4ba10e162a4eec2f113e50b0601682c093970b3498d93190cfa3af2228c27d081e389a078cee703c500f601e950f023e00ac2b089f5025e06645308421139603c42948450939715842f787690b4241d40b68a8c88a311444cac16d1175244e6e78857a56620a6455894688a3244c5ff8a4a81e3251c45d88ad10ae05b495c8a88807b27d401580f10832176c1d28c70805700ac01e8409025e20a422883b113ba5db422083dd166a27ec9da4829805600f42288083182620a459a866b1a3520a6197882888a300ac160c11f15590a7653a8b9f05822e6a015c03d158200ac1d889f5025e2654210829d12b604b42ef802b1652101c228890f256634940f98597028e3752482c9cb15a90a7609789f5132a0a7401f812d12090a7601f89f5025e265409687b113da27d409789950f6200acae08081007e04fc21081cb0762102413c8a49080a1ae414e49058f6224124cac02b076210244ca895b260a0f745cd8a5d1349265601f8995115a4ae456b4ac1807a00b41d889f5172a1084560895b158e165c0a381bf02ba22ea563c5df16422b6c68a4ac1805a27d45ca803d007e2b045908a310bbe3cc43fa87e92bee2ff2560c03f0bbe0cbc5fe897d1a29272e56d8c0c937f26fc4e5495b827e256cae04aa1816a06ea4dfc97d137d297645689fb158924ce5cd86cf174d210683e81c28a0f0cbc6b4890f17190a7647688f51062202c1818f1b053900f6283808313ea04bc4998ac7007a21040968b23129e342a420c4190106207c5a5894f158221044d28b96807b00f452e812d15412b1e28389f5126604bc5bd812d19b924ce28389f5025e2e3c2ef893312192a7608f8a9c8a0f141c5d789f50bbe2b1c2fa4bff880e177c4ab88bb0bea21e404a4baf93ea2ebc2834adb880e243a4eec94f22e11ec627c87b0932727a44be8a1e8a0f04bc4fa8adb13ba2e542838bfe9083103c1fd88ad116e50c44c94507881e0fec20c8ac50a0e10d41c18993115a423a283c83b1082141cb964bff903e2d3a5cac12f1725278e4b5838313c5277601688b3005a04fc1fd8419061627744a795c111b2060c0dd8383172a35524eec419007e5d049c3883b10824ae443889dd22de39c45c64b238842177c75f895718e20b6c060838317fe278c5914bd3828e165c0e04bb1818230125d7c42115ff255c0608ce092e710842ef89570bea22ec06088ad15fe25cc3f484070129) (ReplayFast.packedGroup 6 0x220a1dfc171077e020a1e7ca371b0e28c21dfc5db1276351c1c2c095108d07660b883fb03b2020cb0787c52c32105409783852ece10dc67e883a870b10bc1c241d9885e05c404a85ef0bb614640ec86cb0f221d0489f43859406450cb7b8a1883b324ec04a8a0f179a323c1e78c8882e305c40ec862b070a304c69484c91a350e161c2812f077e1114670828d1ca232da222c38510ea04ba1dfccd917fa34441468e51077d05c62fc81d9070a04bc0b88445180905c60b881d9070a04bc16d8419125105c60ec83850c5605c462587d1188505c662881711891111643a8bfc877f1324658438588ae4a7c06685b30b7e05ec0ba88d9218e23f400e42bf8e820afa0ecc385077e076460696071a4907661df81d914750efe0ec8385088a02541df87e9115a251c0418d5315c22892222c38503b20fe404a83bf088a1fa4456844d1e1630141798988889b2e742fa4445812a283c30e8bcc877f5a1c50795f717990e160ec809519f20cb2175c39f0ee908c61d78e5483b30bac09783bf07fe0e1445c817d0bb208c41d785f5115a1fa40ec811d037508c61c288b90bb20efc175823118b2303467282db083252821c2c3bf05d608c41c28d53025e0ffc0e48c59181a34cc65f8305105232fc20e89a2870b339409781c918b230341c28cbe877f08c459742eb846202543e280cd18e62cbc64981070202136c04085f710f2249a118c2eb025e0efcb4383ff0fd220ec4568231088a354c63985f48463251c097823112d25a62118d619025e21b411842eb8f8a033463982eb0d7611342f881072d0e136cb0146bb85d61f146398edd019a111436b86bb0e8e5a1c3f4883b115a21b46a48cb28e8f02545e3891b19151b5e68d86bb928e22b43f4975702010bae06682ea8ccb025457845f99a2a30342648d248be3354c04a8c96889b082c22645078a325662226cd5318e604bc94f80cd1dba057408384db0be222ac4498d91012a2072222c09519b22f9c63b953108074b443a38ce0877f406c590435b8eba2bea175ccf9020e040426d80810be222b44358b2116520bac58a432d939e2bc4b128d46857f0e243bb428d87120d6a134c305071220aa0edc3b127a9048627884e5171502fe08f8a60814f2384bbb40958242076c1348315014e04bc04a802b051a251c45688b70fd2210c68080bf29522dd205fc315014e04bc04a8ac5062a00141d88409014e00ac4a388ad017e4c12134c0950659076e4598004812b048400288b3062a029c01585db0bea22dc42188ad0fd20a3421088bb1156255c06081db024214a400281a104d2108418a800503422b34203809484d334044b941db862a00141d88121014e0a342108147117605740dd4121862a029c01585db025e0a3400281db024217d445b884304d20afc1df8419270e340459e852d10c10afe18a80a7025e001401585db03b6048413485f5115a4ae456b850684d32afc4be8ab4824304841348315014e0a3421081db0056176c00285f5117622b445b816d2572210c15f852d110a340433242bf8806340415f4403959e1c1c5644121862a0014053828d005609a409083ad0612076c2ed972f137e264c6c18737215909a618a8005014e0a3421081db0056176c2b085ef0bea22ec456815d02da222c134811d027e536c29a8af4824310842ed88bb0bea5cbc090816d116e245450841db862a029c015812f03b6251c45687e9089a0cb618a80a7025e2d3a0edc315000a076c053802b128e22b43f49769023a17bc2b0828d084222ec0ae8269116e210c6808afe84d30ec445141db862a029c14684211762255a090c4212e5e22ec0b689e6814f029c0028121065a22cc56280050242100c5e9826903b6029c196866b171e251c17683a52ec1100e13481db014e0cb420141db814e076a134c6d7014f029c4e88269000a04844598ad484d309a405383f908360c540028121039614a40d0890104122ffa134c0a704d2037c1598315000a068402340a7800a048445995bd014e2f4c2228ac91606251c45692b9273e2bf2222c0a70bbe11142fa866b000a0484ade840717a60c241d69597115a1fa495c87871b66334466a937327063322053c005024222ccade8b09062a0014ade8121014e14a40d08bcf1286107c5ff45dd8fd2025695981cb03ea082404a41218d76048419680050f6a10bc134852d16d21774bb685f5116e210c21c82ed16a62d222eec6bb065a1ed42178005024209a42968b692b820c2c46c80cb020e136c2fc88ad116e4ae442189bd087217744ec82ed082e1992430cb4916825cda3dac6bb065a0014ade89b48d77001409082690a5a177c430841b13b21aec3da8947115a22dc95c88430cca0bb497447b58f6a32e235dc41b0bbe26544ec85f5115a22dc95c8843183a1aea4ecc00512b6230e1c18c7090c3177c00285f5115a4ae4ade8a1290bb1674893475ba14a2ff235dc707180d19963838bd48a5b0eb44304445888a2f9a255c7e9089b35fc5c94403938a2dc442e8b9283b70cb400295bd17010486196840302422d24196875b065a2b6c55a412188061132023c41b080e177c0e585f51dda22ec45680470fd24ae433281d903b602543c28787024204a4036863f0a5a01ac4838833118612ac25486ba8807100c19689d9173e39b44568a750be9276600295bd08060cb44da4403800a)) (q (ReplayFast.packedGroup 6 0x4862ee883a808f0f24020829d0242011c2058cf719f659fc6c64047853a010409088cb05660f241c281a101be333c5c48c3b008d048614e812d008205ccbc4829d0242354c656828d1a0505ce14e8173025b2e2461f8cfb025a33da0b9c29d008204846678c3f19ee33ec20c817289b32d9c27f85db00550a7602083c9053a232c26c84f1081625042fa44f1853a0f2402088cb09b217d427888ad070a068406f85df24ce0acc02345dfa5d62d9a278c8ad25724c1c1e4429d89e227d40208121079206842ef84d9008217d4456829d191e13961d8872a853b13642fa88ab256613949d0829c8bbf136427f81d9120913fe5c08b67257a278a278c3c909e213643bb44f1879213c46a985de89e30f2427884ff19b2409cb4d44ff8bde1e4441b44f1879213c427f4837ac325854825910d1eca124424b90fd2262449c9be942326f2152ca01429d9726010420584d9053a2d9c98283b1028e4b4cb0f45df8bbe3b4c68845df98e613c473043c980820f24050810909b620dc2ef85f7115a4ae448581010162345c210932b13e920de02083c90142042426d894f0a6213646a38b6687932c5441b83c910822c2459495bd1da62bc2420ccf9129a2b12414c3ad1e050f264148ae316520f245624837962a2c84020812119f213c46a3482b87ea0b84ac6482995ba2c3455d812d161520969a483df232514561d685148ea30ffc3a8481d880a2c42218c41b086108ceaac82328f93179485b466587ea19923d4c3f50f911cce10d88cc83b3106c0ec4451813e114230ec9f5183d0e161448384807b0c5401e402b862a00aa08cc1190e65047e0d0811e88f7074423d43cf87b638020b8cae30d9e2ca2090c8cb025d01061c2804102e20f3c19781210f522fcc2ef84f10bee22b495c932b0c3904860908ab48f5302545e0887d16891dde3d493068e932d9c39f932b0d1e0e7c63e43cf870a30343a483cf0bbe10044874749870a187236bc39f2e750f3e1c283ce8c7724cc5ac42938c765cd414990008c77458c3a491c88c630c4c73c45ab8212041c42081c4870b16ac2ef863b070916ae0b8901d1725130e5e5913687fb0e7c10b868d22b253fc9004297922631aa020c29717ce0ff4020808d14390106020829714490ff604a8171052e130a1dfc39f042e0bbc6a0404180820ff40a09447013a18c404a8171052e130c1df86d689872dd443e8c6c87fb010414b817107fa1ddc2618b7287fb0a5c0b8809516ea31b466985df07fa243a29cc6530e95130e9cf88f510de23dc43886b9098613c4af588370bbe0204af68b78877f176c2ef8b7a852f20a42d585390bbe0a5c40e83bf104920762d58539052e2072414c5ab0a72106c14b809513d62f04bbd8839256638ec5fa4825934a17dc27c89ec903b02544f296ed178516ae29c8297008230ec04a83fb0836177c487890d178a4acc94d815d0b562f1c4898bbb18e20e0c5d44539879e0a5e29c8777052d202695987d183ea1ed605881068eef177c36b4397a5c2041a14bc53902e2025414b939f11f2210c1cb45ab8282165c0de4297a73e23dc4388296898713c422f89ab0b56130a29cc53900821dd404a81711726177c1fb8c3b121e32023bac1411b1e511c01a86308e8f344405c8a308db7209433246d1a5522252332c41711c914e6332817100820504a2385392eda025436886d78f524e7a368cc3b191119962f787910bde21722f8c59d038514e60408b93273e1ae447a886f1b0e2e6a255c3d32d51100e3a1932b277614e2196c59725f907662108c3680830764020840319b105ce0b989a48637085c5784121812a0c6c0908875157904865c18bb70242398218dc5f1156d0a5e5ae89a516bd076614b831b03b202545e685df0bea22b43f4832c86370a5c18d8664852f05c425582968be32cfc3358b5c895729d42fa88ad09562d3a0ecc41b0bbe07621e7c171169d0f2621080c109ca345a1dfc41b02e50cb66bf8c888637106c2ef889e852f05c4562418f82b207449f94171877e0a5c04181711276219418d818f1dee1b5c56a418f8be202240c78a50863705c41df8297147a165c28e8d53144a0254507839b0636377cb2a431b973a354c43289cf144a286420b896a852f0efc04a8297179a1b4435d4297865a05c41e783bf2bda079c04083f3065e176c04a893b0db61d0417985f7273a22b445b83c910124ae4421829708720c6cbbb474199b23c7467046db991e3c7464443cf865a05c4af68081077e27cc5188a4911ea1ae443783ce8da327cc27c8bfc865b0cb41df893a865b176c1df832d0da21b5e04a89f317fa2f3488c85f68da32b54196c5db065a0efcb028db714610cb61df809506591aee2ed8d468c3b02545e6432d8bb60cb22fcd297146117c656a8b291e3a2c82264c3890eba262a0dfc899026e06fa22bc4a921791136ac08838877f05c44d883bf08ae113422b83bf02e226c429984c91dba31cc4b488c315cd13266578bd70cd62bda22bc4570fa604ba22bc3bf012a3b7436d43bf88ae05c44d88533012a2cd41df8c131a3642fc694445788ae0a34097431784f2072418b4457819a025408384db08ae1b441468bcc88af0a34644444d998633a41d78ae6888b0d342b09590877f04bc75b8c9683b30e6c4b5417182e2076451d8c0d1a4a3c7468a41d982e207641df8d530f8a) (q (ReplayFast.packedGroup 6 0x2d920fec005141a31a40248b64812b07f404a428d800a328c50b41fd800a00644ef844b142d02560028c6908962d9201ec28d03fa025401e8297028231620fec28d078607f401e809523d60a5c08e8141069e0b9c4f743c3807a02547c7828d052e0504672428d807a02541468296870b4a940ff829d87a6396a14bc5d30bd222f44ac843a83fb00f404a85d31f1e47ac2f48315082618dc9ae89390876004c0bd962d023a07f420a805500ae0a5c14e8a3b05ce0d3e200873f0db632fa14ec92905ce22941cd93b6852f15843b386cb18ce177c8d1909d24aa4a040dc84b9069e481a04ac005012a318213cc0051989025601e8561012a10bc3c8816f05ce09e43b3806f23c909e6b0a827926ba327caf64279800a0b9c2178791062a478a11ac0050f2900f613c8235007a4af4721892884f309e401e92bd0ba60a5c9ae842f228600f495e8928852f0e6c2178a3b0a0e261c08e8d19228509e6002803d1d9a08d45ab89df05ce24a211acc3b007b08d41978095007a10343c594f504f20364a9d88cf03720fba13cc5610ece0c5436588a5147603643a18be5208508d65c0888326ba339404a85190ba6104c21d811d0bc6072c66c841d0952338204ac041000a1584728896280df0014b3a403d807a08d4037953b023a0cbc2838c5880df00f411a8c3500de0a645d5406fa6ba0a5c617403d846a00f4037953b023a0cbc2838b9e80df00f413c823516fe01bc5a1897916ed01be2e9841326ba10ec1468b78807b09e411a806f065e00f469b828d2a7500f6a9d811d0a0e0cbc01e8d1480df09e405b8235053a01bc04a429da6ba339414bc5d3082610ec146c11d0a0d09e6501823504f254ec08e832f0a0e28ea13cc2350802288c1468a1f26ba57b403789e9010209e49fa93ec851b288c2e9932b0a0e23d408e880b117a10ec040841300de27a413c88a0846b00146a680050e7e28fc99588f30f56259a0dfc00518c105be0028a40817f178c76f409599de036406d8dcb2055012605b815a808f00146964041800a33b201fc00519bd00f61e18d24805b015c02d944280570f4c0ff4005807a00b4020802b012a00fc13e8005008e10b40e7840f046a367c6ce82d31dfa1aac02485db127617dc45692b92dca0a3201fc02d000a01242ed809502de02fc01f841713c505be0168005005601242ed95bd007a05bc584403f851a02fc0168095000a00ac13e8047007e010421681bf009228644a388d519610a360168095000a00acade804704fa00fc020842d037e200402440bf805a0254002802b04fa011c01f8041085a06fc02485db2b7a00f44e78b0915f62cec05f82ff27b217da0dfc40f1bb205f41d68ee128a6540a020c02d000a01240158095081e06fc0168005008e00acade803d139e2b144e38b08805b0a741e5802d00820a3414b402d852e00b45078c77191e3c2c45687e907090f2e0168dbe870b376c6444297807a2bc4016c29d00590a360159171081606fe4a08946823f0f440df40bf8a06273a01ec11f007a001454280bf01be00b601687d30105081e0e6813f075a523c00087b6807b00f40158041008a2e4c01e80490bb600ac0208045017e073427c85f7115a22bc45b92b90f56210c1468b812dca1aac6d5829716ce4b641038b70852f1aec024428d80820114ade832f1ca22d9c5cf82bf16e100f605f803d01be24ec17c8d7481cb09f421484f51b3a04ba01ec0e5007a3944670403d809200ac14695bd007a0a5a146ccd9195213e4349412f84fa10a427a932704764b5474982aa81cb072c0248d9909da02e4785841f2ce222ac07284a919b2394465840e5a686176c4338565079502fe14e89bb005600f405f95bd141d02fe0158041008a09f42098049039a283c51280bf027e42b41f480011d0102fe0158a0f13c21edc4898a188093010402391708057047c024802b070a04ba024c02b025e00f6020804710c100ae14e803d00562d6201ec02b009202fc01e8ac513c229845b38d310fd222b49618b88817f01240158ac5005601048b887d3128e13645b384e51159012601580bf008200fc8b880490056251c45b88431be62e0472886ae80572174020917110ca00ac020917110ae4d5a015c04122e221940158421008245c40d089cf0fa62412015c02b10fa27d2015c0e500565cbc6b040e581ca010404a972f0fa6121a072c28d01ca0cbc42e40e5851a039428a885c81cb1ec40728cd88a2b104c5128515215a244c39b950514310a362d4886d051a2b8a436d72f0b521b4c50189cf062a047c21089048b5316a401680832e5e21963e989f48b5300b4041885d140601043e989470842104c50788ad117604fc95c816d1432394497285a91449217608f8a9f14f61ec44dd45158fa6283a243c85d1365014620783ad00a21454184948f2b2e121a016c02d007e0102430c7d322e1184e13e861290bb3b3c4ea484787721122420c67906f920de1ff942c8eef4ffca8581e48dfb109ca7845f587aa5dd22f7c5f30bba1bf22efc75d195107ee9b994f700ae07ea0fecebb03f917760918127160113fe9b984f180ae040220ec743296d0f2618d8ad4870b2a8c7698a98853b011c016811f155a011c002811f0fa62a12029c0c9020d000e48397310006014a146c9f52d6e31620b9cc37083a32a20b7ccef02de3362096c3b50389) (ReplayFast.packedGroup 6 0x112c285895e87fb0ff464e850b08f318442cd86cb1d4e324a1fec78f07f207242858b670bc6322423c859b0ba2257c2de83fc88f3324c365873d0a3229bc23c911687fb04341d2883b27650fbe6298855184d0f0e2518e9f0f510efe69e8d09198e34bc1acc75d25c50afe1ac8afb15c62cbc17482be86b30d643d48371985609a462c4359907620f444587ab1a0a32fc2648cfe853b006414e808286af00149958bc885af4cf46f141df812a006404183570ba6077c14ed613053a583a0efc01901060d5c3ba86cb0b32179c2e9860d03be576404a83590e2a1c3472d87cd01b20f4c1eb82cf0ffa3ecc93d912283bf077c1ab85d30032020caec85990bce3b4430641df86ae006404185990bce174c30695d9012a1dd436583590e1a077c34d81b3117a10ec25583ef05ad077e1ab85d30032020caec85990bce18341ac870d0eea02540ef94f907a60f5c1698f6705af1b2c9e4914321b5077e1ab8019010616640de813d0386174caec85e70c1a0d64386809503be02a403b83b506ae174c0178095039a0d9416b87772e4a4eb21acc35906ad0da670e8737113a356c93b43598ba6006404185112bb10d5e00c80830eea0116002804486571b2c89f431da8f6163a189ca630626496424d92228627127c90b429b800a2f8c10b8c74851b00145f182ef1441081e00283a5073e31d2075c0051a0d02d681980eb01e63cd204ac049128a00640418d5308260734103827d084a3944aa38f11013602d4146861305363fb438293111b560aac04a832b07e10a6e2128f0726361e34988938a851b012410395471ca2104c212827d128a00640418d53039a1664017878d07e23fb414d8312840f012400c8083040e16642f385d32bb21834145c78b0a21081e02480190106354c06c820684ab1c3c6b842078a1e076e579816e812b24e4209843b03c60d5c61840498826006404181cd009216642f3863703ce060c04a827d040e015c02a96f30b1e162c2e3836914961d3c311867529923ecc93d81db2259081e04a80490032020c2f385d30b32183431b81832bb21e3c386823d09720b4402e8a4a83b7431412a90da812b104c02481e70032020c2f385d30b32183404a95d90e2a076c36583b50d35076e2cc91eb03b607f606c83ee83b7036436593c90d3640ec896861f0d1e149a04ac0490ba6006404185e70b32576a024c0050826079c022c6cb2dd6385a01ec00523c500660248411007a076c00280492bba104402281e7118a00640fe4045800a0124aee8411007a09f4022820700320c5404a83c2809300f4024828d0a9e0a2c18e8a0f191232745e6868d10b50c7601e8049051a1034212953b026604f4a7e854f039a09f4728879d26360c4c665428d85160a3418e8a0f06e2322218ec28d05160c72146c03d00920a2c2e9813108264d7421d811d18ee0a3420d8a0f0bc61cd40408c8918fe213c647431d940e31b46378f1d17790a5e13e884c85170a2c197803d009254ec08e8f8f052e100439f8507197e2e7c182838910464b1a14bd53b023a0cbc2a78dd7075e1b2c39f85071a6e0ff4606428b863a0efc2b0803d00921d9c24383590e7e0e6c276828b0b364d740f395ed07a60f5c27c92df19e624f4a0782970ed60904389875d006a3ecc89a8bf30d7233da27cc9c5169e0bcc448428b8e7e0e6c2b087670d9613e40228297060a1d7420b8ca31e4e30341458d14852f2f7414b8cb089f32dc46518b9e89db15843b388a513c24edc2168a3b146e166c0fd92e3145513962f494bc86b3121c02483bf0836178c1cd83f506b25cdc2318cbf02ba05042cd81bc877f121c02491eb077e4d7461d89e117262d3c78e8b9a877f01248f58c3b13c21cfc8f585d3173e141c383811d11e623d445e843b104e202c0408413077e2d3a25cc1cd08261cd404d812e890f0124512848726ba1d045f344878e7e10042e984b919ca2f9c2838a6f023a23cc47a88bd104e202c04083be863b01243c7831d09da121c272875d18762dc2276c4870bbe13962b0848709b31d9c01442bf857e239c3324487809200f4243878f0d965b4225cc413087604742838ce4890f10a48f585d30282166c0f395ed0f1e0f5c30685bd0aae502c32c874b263659a21e5c5e303961fba024c41d000a15840248962869f00145d2429b802a4f040f740499ca21cfc002816f0082012405b839b1a3e0a5e17986b9011a0a6c9cf40b7800a305a024c005007a010420080452e3a0e6c9798784807b00f405b95dd184202dcaee803d052e283c1978f8f2bba39445b38c93009231aa14bc0b72bba00f41a791eb0796112c0a082968897324c6518c6a879702dc01e83ca869f02dc01e834f079602dcaee803d16ce0fec05f43cbabba31da1a7c0b72bba00f4507428d96c21c1c0add3bb0a6902de002803d016e18741e889fe816f00f405b815b084e4c1420e415b8ac200f405b815b0ece01bc3c8841d0ed207f402082e723c907f60028a21051a28e20adc005117216cc9668c9a816f001401e834f07960cbc69a803d069e0f2c19781fd02de00141d8813f0ac21d9c03796f9016e265c5b640b7800a02dc0ad8cc483fb00140fe8c90879702541e5434f9ca2001401e834f003205ba20ec00519350f2e00283ca87a3001400c43cb869e00641e1c0050ed228e21a7c00518ea00141fd8a0d017e)))) (q (q (ReplayFast.packedGroup 6 0xa1c15181e90b6622e4282420f899a1884a2187ad019242cc1074621899a025c04e8ebb041e041c282c9472dad083e2668621019a263c064837f01fe3e3c2d0820e899b109c20681e303d216ccb2c81ff018a115409e94d885470424143c7c1048e109c04e88d90142025c792861f061e0a1c31a862d0ec624d2107ce1b084e037c7c7840d00de1d9c92d820f013a236404b861f05460a1c35391350c4a18b493f847326c24d449149195248e12ec24684cd0a09083e0f181e9270a083a4a3cf8f0f1a1c542d286d1131e3e3c1d584b311aa1b2c8e6927504da3f3a368cf8f11c913ae2d088d509d5187e213840d039a187cb2c81ff022a11541f885b928bd187e213840d0b66170476c945e89c702cc06f851309c602c457944e389c6037c289901101a2036c482911489c7470c36884e30c3d250e2ed885701821872462ce0f1189250646a913e925b24b43e9493b808224e41cd841c92730f440b74933803204fc0418185037524b61d38040924f193c32a871e81a7103c1f88e8901a6027c48948a3914622bc21a491d872621e248dd73d2825245658d8eeb0dde1bdc943491387aa5882487c4290ec22812486cf8f099100160028b2a920b0014b514901800a25fa47ec005143523be0028a2891cf00147224025800a0092229c00508a5239600289628077001401d48e1800a326246ac0052dd52336002971c9187001456148bb800a5b6a45bc0051d2122ce00296aa915f0014b4f48ad800a2a2a455c0052c89228e0028e74914300147264505800a141244fc00514bd22760028a6c913300145da4895800a29e2449c005134d22360028a3e911700145104885800a3432441c00514591426002850891030014614487d800a31a243cc005194d21d60028d1290e700145524871800a32ea436c00519c521960028c5490c3001469a485f800a303a42ec0051a75216e0028b9090af00145b24855800a2df2427c005152121360028cd6908b00146754835800a2f22411c0051909203e0028a82901b001464847ef800a31d23e9c00515611ec60028aae8f53001452a4795800a2f623c2c00516991dfe0028c008eeb00145fd474f800a2f8a3a5c00518291d260028c088e8300145824707800a2c7236dc00515dd1b5e00289cc8da3001469546bb800a2c92357c00519691a4e0028a328ccb00146224661800a313231bc0051865187e0028d1c8c27001459b45f7800a2e622edc005191916a60028d3e8b1f001468f4565800a2fba29ad5ed0282166c40681bc8a4f002400a82b185622a0228bd05920fe068c7b244ed8f1e54ec3c640e58d561afc01080e489af41d426b90128993174c96681de897311dc273923a894317a44608d9b1ffd121e3be877f0c650e461d183911421112e1fd82e1074610c21fec3d329350fbe2e98da286e303d402040bd817a07ca1adc0b105ad0afe61f8cf7123a33ea15ad2e1020103d600282b501ea0afc64a8b3107364c1c47688f9105a210c9d9919d1742316c76e929f198201bc42242bf81ea0ad415f8b3522c247ac64b93b10736255425083ee857f03d415a81eb192e2cd41cd8c791a3503d607a82b50f220afc20e835b1dba01bc3b382ed23c90d6e002839b18c215b468f42bf800a13b420e40f581ea45848f582b50ece0ff41b882bf22c247ac8138895107a1eac41f88d705ea17a44af84db06b6112c35a8527275233ea225ccb1099233da1adc39b06b6262c58a4371a2c247ac813844b097224a48b082db06e1112e2f491eb20ae166c4af850b26e60efa07ac2b501ea112c243851717362e4c293c2f507ee138404886b50952131c4398843101e1b4228bc39b0836217c1058d150b360a242348202890f0bd4562841b112a20fc46b8b291642138435a93a91629112e07a82b515e22d9c17a841b25de322207ac2b508960e6c14480f5260e23cc47c888d108634149d98b9f174e166c2e8850b0c16042408385bd00ea26ba07ac2b508962cec56283f7090e2b8c59480f5165e0f2c2548b2081eb142c2cd85d112be18442de8289164203d457d842902122fe44d74487873615b4590447980ae23c2225caf1193a2d9c285841b090d0ad600282b51a76112c23c82b50a2e45848f5895512520ba462e451787362cd498388f910864ecc5d145159dd200a2276c39b09da140e0028b3888f3112c15a80051a762cd469e839b260e23e442193b311e6209c2858ba323d617a4661895f110234ca15ac44b08f24c1c47c8843056a140c0028c17119620ac6304503800a0e6c276d30711f2210c9d98ba4856b11e498388f3111a341447c884311da072427691eb22c2140c49682b48a0745842f491eb0a16257c15ac82d07360fd462c8cbf204e23bc3ae82b489db0e6c23c930711f2210c9d98749171112e65978ca315f511e639f932b11e61eac36b8b148897325c0028c9b07fb0ff43718af108f247ac496844a88f311e426d84ed0d9612e45b08b5f16ba2d6c27cc6b1095252ca25cc4b90e7a44fc303912289db166c2e8852903921b8c25c8b5f16ba2d6c2f086b1095256b4330868b08ee20d45a8845d0a2e16b42aa9323248512e60d085e3074a048223cc6e308f112ae325941e88f31e3c23c43fd992e00141fe8c9a8243106c1fc93b308c6048441c44878212041c04080b11aee50a46f243fd95e20ff48f585e9193a) (q (ReplayFast.packedGroup 6 0x489c5f546a787d6225a257c0f518cd09fe61895d880ff09fc04c807f095e406230ec3a12e2d065628e819528224d7c23d85570c4a11c22d7d5dd004913ee28e852502ad12e6214895089470bec1e1c2f10e9d00b627d86e30f1a1b8c06d89010786187434996af23c200b492984a3251a53fc17284b88947125c7f1402d8dc600b49b8937b08fa4a34379929287870f0c48085ae87871b8c349842d019a1a9c98c931b094609f473486e30f261b8c28683c324d21cee358858e89471b8c3c984a30d251a9e37187930d263b24251461d8d261b8c30e86cd12023b24353879309471b8c25146a7885a205230ec6e30c3a109c40a461d89f616be37180db0c3913ee37185ae8193032437184fb0d4e16bc06d46a78dc6032435385af12011a9e06486e30c3b1e4c89d44fb81921b8c34984271aa607ec28683c30212041c066890101b648ec7e18491092e486ca68926089732264469861c894722dc363850d24d20f0e27384f311090326064859923d61b8c34986a706b2166c82b916101b64dcc39d85990ece0ba425c8cc31a52128c1e188db192e210caee8b3507f213ea25cc753196e11dc25c860724a51cee37186cf1e3e1d8c6518d2481931b8c06486a706b20ba48f591610e761d9c3b28f1f239e1d8a3b2d16101b6472a3b1c6cf196d1c863908f8a8eb73e2c8dd8497238d1a9e064873b20ae47ac064835922c21a4c3718dcb01b61a9c9b9875b0b361d9c2ef928b24a24de491a84911fc1177e2ef8ce88e77166439d475b819247ac82b93730d2633843b38ce90bbe4b8a349c69301d51ceeb0c817f18f60ed40e1464585d21b8c32246d1a0ae17a42e990b3027a240c85046a78d161a4e37191611e32036c89d86e301921e3a322cf19289118d637991e08c431d74656461f922e34a2064c3590bd21b8c34c80c911721a3430f964313420b940348f8c8c3f458437180db0d3244aa064c6e31ace03248b0823f0d323bca2e5c57d108d13e62c18a9b0b9d131601a8108889b4e046f54395965211dc58a4359889a0d6401783950ba2359c06280c90bd2073cb0c851d0b9e12c471c86350c5a1d947d84395889a359c058807722c2314462e8c3f0bc2139c23b8ae3189250bc254936686b3113403b835922c200942e58395098a31245718c2b095250bc0e4961911da1cec62e439598b20e54571868d125d13168b08c58889b45842628c5922c231441ac802522c23124254861f22c2317461f847709ce1a2c226841503f65dfc88086072219113627c83a70c3e458462e8c3f08ee139c2f0844d15c60fe46d48435085620e444d88c0889b0e9c8b0955909661da45dc8c2b18422c3c0b1844c8c3f13e41ac84c5004a458430f859518b1187e8b096191856458430f8c590ba214748bd8ae3110e043441d461fa7ba3162262c35922c229ec34984f922c213143109619204e1914813861f15b11a4e26286212c32458429b8c2b070e3082310d16118b9131626285cba2c23142262c51909f218843498359004a14a48b08c3f08be172c57195590f9a2ee417a84c48d270d643108025095213848b086e30bc2146427c869315c65564358947f0d8e3bea349c1c910f658c2322c38d19ea2b8a310d161189113e68b08c3686b30d648b08c510c4218ac5718c4909f230fa310d16106b2415c61f8c511892317429491eb08be11dc9b98c5d18561d9c345875d249a4de49094359a2c2188462c905723d645842cd89b126e61d9c6158c5106b23172310d161187d13e627984f88c3f369c67a456b88363b6a289c8b7226d05e60bc81372b951416875932321d1138e39f873d178913364eb82448867184c14c86da81c33d747fd80e120290dfe28c8ccd267215aa0d4cef51e7e06a482242a3a52e022459041d18eb61acc35c8d20838f05840b18b6e80ab008c0e883d9039e109402a92e10196003c2208031004a0634b2883ab06d602120c6cdcd1a96068c6f3405583a6073c06a80551a9638241298e02810b212c0c6800907c1008e15183af07d6109401182cf1cfa015433c83e114cd008e21283d9088e008c15183af292e021438481c6810b1a6401d8e1e80470a8c1d783d906821a640119497038d008e1ec83410d32370c1f58425059e342415183d906821a641d781d103a6109402a855f003a003c2238035010a181c01143418f1654fa151c42507b211020c6c84b2d1a071a03dc3e900020d0203bcf8f00f605bc03b840d0a6e449203dcf8f031a103421380770bd607fc3eb81e90b72078c6a980250fca58b4424961904f221841c3841d00f6018c84b892b2b4606fa0c6cf8f0b1e02dc78e804681af22041c3861c80f70734773807b065101de36884271f1e103403b94430f5a07fc2d99335006201d40c680d706aa191475c861f02724ffc162820f91aa1b2c21940d7841e020c00c80772886109c0ff85b3266a01d43d68f8f01ae0154468816f131e00c40df841d05461cfc17193cf2d1a096a151c2870faa3daa143d0dd0839063603b9443084e07fc2d9933500ea1eb4018820f081a396c0c68eb904fa187a0c6cf8f084e07fc289840d288616cc72d933501b62414b6584e3111a220c34984e1222901de10780830032109c20681cd031a0a1cb2c85b30b824cd4a2f80311e4a01dc1f88cab08810a1e1078083003206347c7837f2a1e13aa107c40d041e) (ReplayFast.packedGroup 6 0xebca87842907ca09f4162838103e305740ea802507c234c436b87e7267a07c2097c265087e023c02a8429025e0d84665412f84ca10fc0478055085213d409782cf005e0d92097c26502ae062c195808f00aa032c063843f025e0ebca87842905961c3438287091b3a0e041e4830f25c211ac261958f0cbd04be214812f01ca0b2c8a28380811f09940ab832b0852119c460808f11b65ab2047c26502ae0caca878429011e111c1eb953d06bf2674083870b03ad023ea878265133a055c0c5832b08ce14241af81d5075e10a421f808f135a0b4c08383eb07da1c5438984c328ee1cdca4584b90cbe11ac29744c3804a075447b87af1a620f82233d50f08520dac166880305a20f5c4ce953f0e124eba1cac0cd28860e541b583d70cb6023ca9f432baa1e0ebc3c696bd065600921f9c1a529fe0922195d0df065642d4470950105e220d2195d5af0a250c6e40787b1053222720c5c15703aa09941d7950f02aa1b2c0c5831b0656235423383f31019119ea8788d50d9607541d78155024a419a1cac429019a510c1b590c08657062ca87839506550fce0919066872b062caa3831b02ae075413283af2a1e05542038383072a142c1e4873f192604946b6904904be411a1cad50f2a8e1b1c39f84c2863709941d78024831709940ab818b2a1e2354a3b88f30f561b2c0ea83af07060c6a191c055020d0c6e0aa85a70ef641843478a4e83170994a8786cb02ae1e2c0c586070d321c920c5c78b2a1e1b2c0ea83af02aa0e0c0c58c9d0e7e4cac47b87af06361d44095905d04c224ba18dcd31154d062ea8786cb03aa0ebc0aa838303162aa4a808c928317009439e892f024a417c37b905c82af543c0ab8af103160c6c3c5815716761cfc4b388df25725ae4590415782ae062c18d878b2a1e266427686c70646327439f839503a20fca1cad337020d0c8e1ca873f0802062c18d878b04ca13b408e899902ae45841c1888303a21e0c47688f32566209c19183c7113e17943e843f38d9644ca1cac18b29fa020418d878b1332543c5e5839511ea21bc6448c47191d0e564cc950f19124e7c5e6415784ca0ebc0c58025063600bc3c586990bfe18142658607087e543c1ca81cd29fa13b404b809d01fe51a414284b10b9e044c0ab85430e490e5658a868d00d23f2a18dd50f08ce551c56a83f308ce543c578950f0316551c28583c908ce2b5418d873f22da1b2ca95839487934ffc08443958e7e0f2459a8b15072a16b4347915f22ba0c8613a94128317062c23385028317570c13283832a1e062c3098c9d13322bb439f840111c21d2c45b86c7275645ac47a86cb0642202cbcc83cd2b69062e132843f075e543c0c5815d1182134c28181cd13322bb470d802511aa1b2c275841d042e42c2275c6cb11aa0e0c214883506ae1d2420088f32d7e049c41387ab0ef60c0c1928261070240b474a8e2e89a7057446082652a1e02c428484eb0db61aec46d8ad5133a085c31c90af09a61ff485344eb84ca0574058850911820ebca878e1b09d6169c9d2418b84ca0ebca8788d30a0a02c4281818b0eae230470d88d50d96168484a475786d61d5a0c5c0b104ca23ac1b5819303160b4446c870d020923ae4cc950f15da230470d88d50d964204841825f1e91236e106920c91a7091c28145058a0a0992460c265075e543cadd80cb0a1114161c1950f0a0626641a7841d016e163c39f933d0802085c35c8d73064223b41e3958284cb543c21494e908924e441328ad50a061e2c1f9cb3b05322bc2132c505104609949ea83d72a7a02c421483d506f6057476183f308924e44460834f0e7e4c1c47688f32566209c46983c7055d234e99e81f6855f0abc05b48c18f1634bc60c8ba7042e0e7c2f2873f260e23b447992b3104e56840fb489f85323012282d50f10461b8c346873f073e1412441c299169d208ea879391179a543c22488230f16327435992db11ea235c64782f112c231fa411d50f08391b5ea80889e84cb1124a87842927aa0f541bc82cb0816267436b88830f16208c987826490474f5420588830f160742132c82304ca453c135916484cb099412e91d29107543c21493d507aa0de4165840b11061b5c4ce88b71ccd220e9ea840b2a1e10a41ea8379059626743849404904746ac8ff826122ad1c1e21495608daf1c1436343e1906a1b6c3358822868b0c24214807b291e0d143fd872907c21d1473c4639885210fc1af836d0c7237fc4b645098852252a046c08d1106024436b408d811a022438342a385120a8c2fc44bd897a23ac9648508917319dcaf945ef91364f2a2eec5ef0bba2b9244dcf0500724afa44bd2b100211f563ea8a0b0dce1bac94448958ba6567472f488da3d247bc2488f98873316547d883732a890e361c6839910f921e63f7886d070e21e2445c041083206fa432c79111aa564a06bc89501ae2192443c125101922168bf9205057246b211ac5031bb6163a10dc02d046a222a085c40f148e086c08582a891035a6c4074237846e18520d1d0991fb6068c832401780b60e0400b8c3c90f7181c89847ad8f5a33ba3ebc5b529490d2620783488cff1f5c6bd867f1c55212e83c8f5d0346414a423d04f1eb2068c83a47e587f647e23ebcd7b0fae126c2468fb48faf3e9c24a920e8fab4a4c94686f124d51eb66e58c368ecb240c95247538182))) (q (ReplayFast.packedGroup 6 0xbae229884c85931d04426866b0e9d0abe05b86b90b1d0a3649c85370ed216843c8806f80de12d2120c8b32af61ae405b423f87ea0ffc3a0423590761fa411a422387a2107210dc2f9051902360558ff1145e02343ba41c785660b8411f8ec483634cc4337419f82be09e20cac21b1089055e43c884e8233101c1e8835d2a221fba07cc3ad126503de110802f01f256f4212808f04fa1e2c5009391081603dc8b0815700aa032c3cc83f1023206540d881bd022a0dcc42c819e83633b64a668e8705510656063827d0bfa180c2e786a5036212c20abd55904fa07bcaea81072e42181c0de40f9884a023c13e82210f1628049c8955901ee0ee47918451212e054c970879d2baa00942c2818d1bf503de110808f084a055c9c8802f01ee166c30383b91e4611441cb40f782ae4e4413e840b0ba208843c580f90a3a2c9c2ab8555067203da07cc22102ae09f43c58425032a03e40ab827d081608843c58699164e3eca088c6191d4103e621282210f16055c13e80f9081656f40478a01022206542cd85d1005e1a641578dc307e22574b4b872d018e032c37f411181ee17ba07cc157272209f420585d104421e2c212808f005e03e42ca93dd0a3a132c59385570aaa0ce408893231d55065612089ca81f345840cc827d0ba200bc07c8b6b1a12379c83683f1032a41cc3038b27108e0ca408896970aa9065637a86f70dde41e483b84ab20f5055e110878b22c2023c0ab8285032a4f741118199038e03e45b5907320da342437a86f720f21b0c83b42b58ce24f9a0e3c2b5032a4f740479161044606640ab828507ca08840838109059216b40e3867f0a9a00d4ab192e0838f4f742d681990f161b0c07c82eb038e0d8c19190d1219e12547a74363a22a441c24a8f5e86471bbc374911285d73cfc839849520e10ad6111819527ba055c110878b22c2023c08382c50b5a0ad434c8336856b066407c8b6b1e7e41ac129906c855f1d9c1df4223832a055c110878b2b7a166c2348107058a1a649d7419582ae0a0c14283ed07d60f5c2e8822122c2023c30385ff0962173c290851d032a079c1118a69028a06f2111c0ad056906562e8815707d608842ff83ed050a0a0c25885cf0a3a16b404784250f16181c1eb844122c200940cc869907724c041f683eb108e15441cf41578ba208842129161011e0bac0ab86070bfe00bc1118025108e0664aea80cb0329088e110802f0bfe181c8b0808f084a56f40de81c52baa10fc02a80cb07e2099408a8399033d055e17585d10442109419181572b7a166c4af87d70ab2155c2e086590e5a0fc421f81c482af0baca9d8157003600349df41c7838e34f20abc32304421e2c04784251402055c947822282af04249ee808f22c2066421282210f160abc0f7824125c200d434c867f02ae03e2175c2eb06c6032c080436385d61094110878b22c2023c1b1802526be2804751810922c2181c2ff82650d322934aa2839f9f66055e5b5815686c704dc0a282b485d710940478031055e386c05680c703dd0abe21280cb2ee60b343b4840d29d2079cadd4221811e10949a49547088e0f5c157822105d604dc0a292e1224207ba175d547084a112422382af044206e4aad86c70d3215f4a8583d72692023c3cf97210d2a09944d4829515aa2efc5f6895317a108862248425088e0abc1eb857d2a8e458404782eb036e556c34c8363073e1b2c1e4860d0b6a08841e6c2131de50886534822103ad0f2634c85e729be1c921cfc5d1290254b21b1d55b22c20e7ca958a69140211c2175c2af05d60d8c0de439f940211b21b1c50b0d32132c346887a85d71094083857d2a8e0f2404782eb1cc619e40eb42eb884a15f41f942af884a023c2e54265a6de4dc20abd06d20d2098483b408f814e09944679391055e132c0ab808f2a1e0f2417583950e7e0d8a1cac27528490d8e1cf9159042e3062175c4cb07924f74365873f073e45648d6826111c64802157c2af02ae023c3aa84010e7e0bac46f92b9260e36e4590431b82463bfa157c42529d209961c18157011e1d54a704157aa1e099464e815713321b1c5e588211799055e0ab918884cb055c053950f0a9e2bc20abd50f02ae543c132827d1799099605384252a1e0994a9c8bcc84cb023c411836d084a0b3402a82cf0cf60d8ca878bcd0db2102c40841578cd63222053d50f083a163c99580a711ee1ebc0ab9789004a34c4281415782ae02da0f8c1f1011e10941ca969504c9055e05388f3104e100439f8503055e085c0ab4265a53e4d8c8604157879a2072053c157011e1d54a878999016e107439f80a683e3109423f96bd2a1e07c4a87878d2e320c6c131d501083907c62198ad48317098c41a4157aa1e04be1cf841c811f023c09786e302ae1a6434691310c0e44720abc1572a1e09941d7818b004a119c0979501080e0e0c9ee86e30d321a3488890d50dea1e1c64b8c7f11e605843ef934e825f055ca878265075e062c01284cb27ba362ca808c9d03e223c409744b9a3a61b9c8ea4467aa1e45845b3815704ca0ebc195d501004907c6212850b06821e2c38d83d70e3a192c16789c90d2d04be6478c9718fe01a423b8f54811f10a40478467025e111c1ea9547016209940ab832b2a1e07c41c082cb1566437c85a825f1ec907c6aa38395075e543c0f84467816209940ab832b072a) (q (ReplayFast.packedGroup 6 0x33fa0c3c42d009e583c54c8b1501fb03f467b416d81d604c45f94135924a0ecc7a84121a50649e43b69284809f04840278b151a0604d454c816d18fe048c1d08187171205849814187826a2a640b68c7f0742013c58a812301d60dcc323416daa1e044209ac12101d6013c58a811123d60ebc5c481351a1205b45159789011e2fcc61f835119f505b61d781351a1236b4bc48bf2826b233c07541218242333a027c1110242333c72880eb0ba6517c08e807717120d346818a99026a28ac6818a991712058408e83a900c6087cb8b8f3f0fb610849f5805b00b24acc7aa8f4d2d4e013a09ac08f187e0ea4b8a41219a0603ac1d2842f02422e2408891eb026a24942e98981082631fc3bb83bd263a2fca09ac0eb074a340c0908b89022247ac54c8b1517d22c541d28d0302422e240e780eb005e47ac54c950118fe04d420c8c3f22c24b645158e5717e504d61d28d0302422e2458a80eb23d62a641fd8435107a1f7c0b6821f145604d468481870cd633da0b6c0eb08561392090c3fb01d6106c6c085e32e6e2a642318cff02da32b40ee8b152d3604820eec5350031061e28585e927ba044421587c103fe061c3d38bf283b706a420d87692e6e33fa0d4c3a70b5d066e4e18a2f15d1022e04587b8820746d48108293020647220bcca2f163202245fb4177a6e6004c00a93e082d7211c01241679dea066c0d4414f8b7e1832036c3a3073a1fba002c0050f52203c0958872800b001444386da804f19741a140078bc6106c0e583fb0ad6530421b87e51c42597c41c883b0d5a4acc10487e903e635dc0b5816700da009c00389070f4a1e8405f80b904f612b440388330e4e0c643d14049aab2577402441358dc61a641cb4115820e076a088c4d90c42340a060c40505da4bb2057c08f0f22136c0608ddd015d03063c8802f004a24b48df90df1c624b6416483fb119a0bb421a8ad50aca1dd441f80111eea01a434788630949029e06080a70f2103060f38177118a0eb421489ad022208e409a81dd047600bc76e817901fe04540e2800f155616742f692e1029e0c3434b86330e2e1a840604179861210a44d682d307ae1fec34b817883cf0774088802f1dba10a4165870b058e17b41af81e703a60eb40808459018216740e2833b280903061d68147018206ec29e83750ee5079e08881dd05960d7c46283ad0e1605e6080852f006650120bbc4db014e07740bc8111047210a44d6820705a60f5c0f383530b3a007409981770379081e07f95ed0b3a219208ac36d06ea04520eec0a7005e242c4148370822310a408893270e1a0772088c0a70f2210a408882cf03bb1c2c0d24111814e136c1eb8111075a05e4b8981e7041d05e607a803f109a1d3c3f782eb08ad044614183d707ca029cacb82bb28ea00741a98111040e03d4b00829b29fe3782088c3e52b2e0a1414183d7085204d4b3587fb068a1ca43a28d9d022104560dd81c31d1e1672088c6830cea4c9c72c40c1833a4b140124001873e0004bc4838a8047102cb4893c50c960442000c1790f1a0004b2395bd07625e24011834f04f2011c0df80c1072658049a595c9206240d479a849701d5008e000930507be102cbc496472b7a0ec40bc870f0e121c541fe82ab020e045404c852b0376051c19f8279037e21841c9873d11090006bc481790816000498493d507be008c0ee825529c658020eec78d02f1045608481070132185a011c1790f1a000498483df08160aac9ea978902f21c3c38981072b925802000c1790f1a00bc0bc843d03ba09f420580010552027cbc482ab0e26041c05887050d5600843ce825511960e7c1c18ed907e2008c08a8286800300040ee8179087a5e2415382270e1a5742113c00104fa102ca9e8e7d00aa188c1f88733044d008e18183f1004635146da826d1b810a9e0ee827d11960e7cbc48179087a0e0c20588031d42021405880cb0e1a0fc43d38303022a3b64143c1bd069e140c20e8279152e575c430859710b90776bc483dd013e0774b4694e31de507761ee80812f120e7c0bc8503050e1c540ee93af292623920eec40711ca165c46a947711ee1ebc0ee886102561072143c3dd013e0a9c08397892b924ebc1f981072b92504c14343f387ba027cbc481072b920a9c13a8286854f0a9cb46893687bb5e241cf850307ba040405888e51aa6165c1a788d511764cf4a3b88ed256607d21eed78902f20f74a49938d02110f76bc488e4873f05e41cf890b01425e2408481012b924e343c6439f928a025400c813f2b820ec4041809b154105e61cf8179104a05ba0bcc39f02de102ca9f81bf081653d413c840b088e11241d883832a7e5abca7a83df07ba140c1a7841d11ce011c20383050e7e302c060956f10c221742cb8179292640941ef861b07e6554c1fe43f3810225eca10811d2cf607721cfc0df07e6037cb57840b29ea0e7a1f9c98d01290e2e13c816f07a20e2c1e4c73f08390e2e1c5816f0f220f241e8839f0f222394022913f0bd605fcb709416879324ec0b783d119050e2e1cf816f084e140c1df82230fa60f242f594bd07150f261c4885d02c626121dfcd5311c90e7e281834f02de0f4420e83ff1176011ca16858e872f1a3417d90d486e70574981434788120d1a1b1c5db042e1dfa1aec73f19390ca69bd858a841b16640de40d3841a034a191c425117d) (ReplayFast.packedGroup 6 0xe768258106842f446c87e843707ca1264898415b8836106442d806f0cc90496092815a824f101410b839d024e1d0caaf844e894b42148f8856923f512863fa92b30e5620e42b1449f924e4c6224ec6cb20a90f2e2e980192a12020a143c0651e5104a60348d6c80e71ad4143406b8bc6106c0e583fb1666056c1e5851911da23dc09492dd256608243d78dc503ea35dc039806b096e1ef20adc15b14dd126e19991f7040d0a1e143958889335df48864497816e19ac2c7449590fe47dca024493874a2472248c2c71485123e6189508891b43d421b910e890f091c88040c38ba2030a0a7c5b7029d11fe19093ae88ef0bbc05b435780020d5a233c6cb08bf235486d404f893a013a033c067009d115e273804e88a7137402744518a02013a226c49b009d10de24c804e8867125c0274415892a013a1fac493009d0fce248804e87e3123c02743e5891a013a1eec49f009d0e7e347804e8687178c1a142a3a52e0a8a136d36f04d90e661f686a684ff166413f43978bca1d4a0a5c14b09410e4e2098526848309042f940fd9b4a03f21c7c5e707310e3624c84bc81f314b407c421b81be086a1c5d4d7089903c620880f086e706848d3413382661b4207ac42f01e90d7e04f810886b3037c486435381be13221a8c0df03bd05ce8138172868f160c397407b87b601ea1a2c35900590d0e0e5856e867f10a496a4231885208c219dc4871c910cdebbe82a68663013c39093790eb50c8e0c980cb0472142218cc2ed05c22262189d4150a3a3fa2186c51520e90c2e13e840b084a0fc2175c2eb14850196032804e860f13a40274303922a3bac25c8eeb0dd61bc48ed42f38d0a017434440b5816a432a151c2a317f9066e10394ef0e39022e045819a81c70e9c0714187809e469c1de818685d728dc3678a0285974b8416842c9838a06740124117ae8a0b22089c113022e05aa164c04f0d22120c7d9416b837a05aa163c68b009d041621183b880fb01f408242bf944e041a15dc187009d006e00d801501b90a9e189804e850f13cc027427b9352013a136d34d28aa0b32123c477009d088e11181232ee21fac3ef91c081cb09f435f80e5019e39a2120c1a10bb908be39e8dec841f229451e41f187520e941c98a86830f22347cb8f95092a479a0bdc04f13524df40eb406980d2013a0bac337009d0336493847280df05d48b0802d0b5201bc75b929f019a041c080817b29ae0f5c02794f70b3a061ca41417582ea458403781f1005a16a41178077085a033496085b30b7a3adc94f810102f60a0c29794d9036e26ba0bdd16100de07c41914175a2c201bc0f8842d08820f5c191406f9d6e4584066806f2c2a2392043c629009d01be8b0802d0b5200940ba808700de05ec1d190cb05da02da0bdd161008105d68b0817b02ea0334012806d253e091c3a6806f083a5b4c281417b82ea458412087d282eb3adc94f9161019a05d40bd820e848345840209161071a0fec0d0826d066202dc2c782ed048109b628187d3008222cc113ce130839083e08088d906e101be75b929f22c21e4410793d700dd083e0669161048e3b740578106840f19fc02741e79f66013a0c3c7151f6504be22f804e822301f44cf40fda66a077a075c55d22721b12028c3d1025d013e0288ccf01d603f4136804f2a564f743c582270a2103f6107818701fa2c546988c7f03ce2a6408880fd162a061c4fc8cfe8223044407585d1030e03f458a89db023a013c1a385950a3a151a088c18701fa2c54088811d13b504460888cad01d6079c07e8b15257e1cdca3b8a99040e23b20c3c7f111f203ac07e8b15030e1e2c684942f19ed061e136818701d509b610780fd17d22c5211dd73d0241089e34984ca841f079c54c4207a5662e24ae393a283cf079c4c6804f01d6079ca9586cb24f644fa0f3c1e70f1603aa0f3c1e71aa6013a0f3ccf701fa2c5433581e717122fcc6849683145603dc15f41e7800215920c3d52b009d03f607e80771712103407581870f16111c2118cad082a54ec08e85d3009e33eca8485e5197a00920c3c1871a110776807889520d9076e1d49664830f03ac07e818719ee076c3c096b90e6e1cf40278c7f2a5233fa0edd4fd010223d44378c4719f5061e3588cf682db437c379913081fb333c028c0fd00a2191461f40fd81fa0144075842f030e2c542648025074e076c0278c3f05ce014461f841902da24a463f416d81d605b42ad889083b703f4515418781fa28ac3368cf682db01440c340fd81fa0144684816d030f30fc67f84191ce105b6075850b01d64f7402740fd80a20b8461f405199ee014407e866b162903f607e80eb1876076c63f40fd81d6013c5c4842d2c1e2a6407e8b150402586467f8feb195903f6075804f171210b4b078a9900a2458451582f32cc257da028cbf3030e05b45c4805118fe03f458a804f01d635949ac87f503cd03f620d80eb01be10bc2648a99040e3b1a028c0eb02da2e2413e802f030e037c217840f00a22c540e684c90f6e2a6465683fb2b8e1a7a028c16d1712013c01780fd06160144656841b009e03ac772838f10765cdc0ee420790724acc0f340fd830e03f454c41e7a7a233ea0c3c16d14562fcc5c480eb2ab22c54017841b2d3631fc207830707060e3c7818cac817b179420d80bd1bc505b60759161145605b40c341dda6b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10241d5974e84db110c496945a847716e43c681938886064c2d486990076480c8ec892d11fa20a413683c283270eac53940f98ba61754a87826f01f2169c3c8802503260dbc1b6919720c63f4c12683352169087610e833a832717542e9950f01f2169c3c885b30b6a16342c4819326f608ec9b8426f8ba6543c07c892d0ba61754a8780f904dd0af61f98fa084df169c13742a990da04bc426429fa7c616220cac1950bb509b62d4879705f63742003c3f92bf22a3c41d80070e56217a120c2c70ef108fe3ef8d42833f531c38581a50abe05ea0aac02d033e0d3a002c6cb000a0554830422fa36e46f41f98f9284370dd41b4420184fa10a496c83c483fb46d41f891ba83df0b7406f808d800202320cac03f26161aea0c8c3d106a103ce1db945a81cb01947b240cf814a03cc0c8819505f20bbc06780df01ca2ef4b0c808315a21f7422740e59302562c56a40cf85f20644079852916c6029406781cf026207f40f780e525b2055457282410e8614a424e41fd81e6562c0cac0cf00490646067819105f2213a0c8c0df1272086c0798b63014a01b406f893905f2018c0ca87ef06aa08fc6b6874081e7033c06f82f901e624e4427806d00c60ef47a840f385f2033c549819100c602945b18201019e07f41b983bd01e508060e7802f25b1039621583db0efa03920c8c2ef05f22d8c052842b019e037c5f08a6500c6080456a9501177a064406f8083085607ec1174201840207ec041822f89562f7a0c8c191121e59542f5859506965512072c0e51b5507f61de83731f36181c7d041ef85fa2c1a076c9272871029605283bb01d904dea62870b05a103b6052802500ca03b47a840f3a1ca03cc7a84111a1c6439420a8f5081db02940f840e78abe3bca052c0a505ba008c1a9822f01be0be4033914b1e55034634c8086814b0b740118353019e037c15e80a5045e039c7ac40a585ba008c1a9822f01be3cbc98a80a5206e013c1f9903d26f640e2052d4d12872188c9b8903d086640e2011c023045e033c06f81fc80470b7401188cf045e029434d80d1053e00a2068d2fb2245029616e8023119e1094982822f04ea512c991802921ce1dc488e4055a63211ca011c2e305ba1094982822f014a102c13e953900460c342f38f0701a201541e681bc80ab102c13e84251e0e06ccb90858d03de56e4643805506150346052840b04fa0b7421293052a720c3478382e3045e037c068833d0221034613e81bd170e575441780d10551029616e8425260a08bc05281bd01da11a409b8275271e4c1423f41378ba24afc37c830d0b7a1e2c30640ed814a109498286cb05ce08bc06780df1ec238f4076942127b63ff2052c2e3084a4c1406f833d02221b2c7b08e3d01da02947fe411183660b742129305045e037c09b814504da0c342f386412216321c9f88e29022238f219ec42505cd0c3606f80830ece00a417e84b484db10943c583412a560f5c041876704da0c32173c2dd260a0bf41ae878b00ce3d92171c2dd084a4c1406f832f2a7653f42a7813d012a1b2c17182fd06b90b8e06f876b1c790b7616e811985f2037c49c8351023108be03d822f05bb000423b422f80f608bc2248607119e166420c88e305c600a416e849927220bf4177875d17b50b7606f8019292a108c1ea840b06f24d3416e42e380f608bc467859908321d9ca4a840b2f360e5216ec0df01de2bccb248206845f01ec2cd83b100ce1b2c1178f6080330064041426bad5a102c1ef8d7084a33eb41f28fb88487487c91f83f31f8d0896888804f21e5047e7db83e51f89034601a93de80f708942cc807b00ce03447a883ad023d0346135825104ba3d6c7a694c31e9501ee112859b00f60b74068422580f6037c49c80d105f21cfc3f740d180ce3d8203dc0d10b32166c067807b023e1b2c1d6973d28260b8c0da8225067a5012112c30901be3c0411296ff1ecd01ee2cd86cb06a616642cd80cf00f65cf408f83ad284a103c18480272826037c24180d9040e3d9c04986010bf64c54b609677048600741be837900f20f8c454407b8b32166cb9e82e7036e06d403d8829023d0b9e2cc811f10525e9477842e381be5c9408f94251de10b7617c8c6684630c1c12390fe82ff0c1c69740cf82fe08c416e91eb0bd2033c2cc9409084e0b9a0bfc23105c60b748f58359019e037c230878b2e4a0ed4173840f2c1e05fcb0983df04b25474a4f446185ba0b8c8f58359019e037c23085b5127e0b9c15080ab096d08c616e82e3119e08c42cc932e85cf1d9c6d4802905ce177a25bcf5901da3fda088c5d10a3a551408885ce85c7033c17182fd18c512661718da885bb033c16e81bf05ce000402042dd819e02dc16e81be819f033c24c82fd0b5112d63ae8cc6893310b4b0791eb023e037c216960f010617a406781fb0d320e5413e93910816502459381e6872b1a6417e82ef18060e7c1239102819f10b406791eb2c1e0e5446782a129be00a41778d78872b033c216960f046347ac08fc76700520be42ef41198e82046442640d185f20102067c7c511ca12640be961501a2033c08f89230969047e0be84990f8a037c49c83af0462047c1ca88d5224512d606f84ad9272011224cc49901be585406780d102fa1f14216859d03f63a3c0dd83af01060be4033803f0957091c7aa44998f8a239220cc0df0105) (q (ReplayFast.packedGroup 6 0xce47d5402b80ee01b405280490bd2174c14e8133117a10ec04e80971d7600aa052c06d00ee02a40c880a501a205ba054c0d712720252052c06d00ee06440b7806f01e214cc08d862b1c0e029486b80a90eea1dfc3a488351132217c28c882b0bc2210c2d840a98d72056c7388874814b0b5422f406d80da029449c80d701a2096c01240a580da01dc1f789810272052405283c312061d9402c81070a1602a41dd86991ca502a603680a507de052409c85370eca0f0c02d87690b460cc2052c06d07de04e44c0841129f2009403b814b015204c4059809b026a4a9405895c9014a432c7a781a703b904d603b8059026a029605283912172094c7a8413580ee07c486540a980da0fbc0a48981082253e42e98077039a04d40b980a9289a382c03c8572829701b44c084b6819f05dc317848280db0094067806d004a01dc1de81c7219504d6b92876b25bd01b614d806c81a301bc0a5406d80da0344050806f026a052e18c80f0826b02849ff809d00de01dc49083b309290346012807702de03442098869026a0e8c63240d182de174c036807727fe592cb9281731e964b7c21682972dc63d4c13280871eaa0f947ab84b5059e507412e8f5080db034403687350ba61ddc146814b05363ca47a5828f13e50a6e0348024829701b439a80d102e63d3c45e94f907a6043c0a590cd07e6434c24290ce851b0094067c077019e4c32036c077004a01b4068816f019e41ba068c02500ee01bc06880d700da03c418c906e81a30094068825b80d23d3a068d5590ba604242858777004a01dc068961904b5034645e85d30bd2428406294f907a63ffc084850b007213fc068425b87660dcc3c7915b04be3e820e3c07706e505ce2e985e90709052e9c485410295055e2ea93e50eb103c603b806f02ae046c14687c10c7a1e2406285b301e2027453b41578e9e18dc16c87ef0536428ca7f87772a4a53ec2ea825b0e8621b206bc4132e4619a459680a10a6216cc01283c11322598c06b802d0b5210acb0c8a77001a00e469381090e22167c0fd81e681af0f0403785310cd25c8c03b899100da05cc1d9815701ae0b840e3889110fa1d0c43844b780ee0eea25ac70b0a2112ae38c83030b51128e25185a882ff11440bf42f585ea43ca1e2c3c51f8511de23b8f7887ef0fdc8d9449da3d247bc1f98f9888ff0fcc924447980ca009223bd18507e6462a1e2c3c5243510c648291e08207040c80143f79f120fcc8dc43458c0a52b217acf5707e643fa16dc73f2305085e7a9841521e107ae2268f5c8353081c30381e680e7174c59681a900e64cd40408c1303d61da468d8d291a66138425492f483d7174c03981a9165a325c576820280e733a40d485d3165a01cc2d78025019207ac6098d63192d01ce68d81a90ba62cb460982f507ee0e9c16d8431107e235c03941a9835234f41a28ce90a1606842e9945f0f1618442d1854d042d06a60d48d3c88d31c7423c8206868b009469e850b0b5e174c596846902822594365834488d3142c45e809d08d2166c3eb80c288d316bc4b286cb0a16174c5968345820e0b8c08f805708f222e49a842db835234f45d18345035234f42e98b2d12e2304a0d4c5d3165a07546098477174601bc4b48c5d05b611a46998929133606a464b44778a16041c23b8c971afa11dc64b85d3165a304c1fb883b25724bda23bc5d3165a304c1e180cb18ba24246944469966a1da42348c3b192d11a63b497231746304c68d8c9700de0e6c2b68c5c88c3188cb29801326e1089617382251ea6113e21b8f5a844b0f741124419a09a41441ee8f3c87ab3d44872844d21c10f361f9924e878b0fcc226923a844b43dc22682248787174c3c44395875201a40d7437987e642421bac1e711d20cf21b5cc3d28f253dc8a6435986b20f9420a8fae86b33eec2269214823f047c91e8fc507e648721aad25f089a3f521a9c437009e3f0219ed273248a10cc7e642138bce157c109885286773d9487e83f322190cd67e68333a44a013c9394329a03e2442193c2c90f3e0a9a186c6430c92486208fc11f242210547d5411f889a047a17cc4b51a790bbe2198f5685cf08947ab419da45649742268fd282a743f488d83e5221903e648780dc80c301842e880f908da535cba9862302020d2c14f40f980c208ec030826d004a174407c85b30b6a0b9c0ce8153021e59bc19442e780c20a7c34c86770a161ada0a9c06104da00942e880f9033a054c01881090a161a62171d4d7021109b60308599030a0eb40e1423ba24e18141534061927201840c283ad04761ff41be8579038508ee030818501f216cc2da858b0b2e175a030c23b01f20184136808f015e1e4435b867d0cee1c72136c06106660b8c3c8826c85c723442458eae84db018419981a50cee1a5c32883330491018607c8061015e08ec03082e30e2a110c44580f90e22175c281892d04da44dc020829f0b1e3dd42a288fa85c703e42eb950f0f2209b414f854504f50a7e2d985b5053d018603082e304761c7c0fc826d05ce1d843af836d0c66195c3dd42e78b6616d42c485a70a8a081a171c2e304da0b9c34b865105de0db412442ef84da16cc2da859306d60922173c2e304da08ec2dd85b90b6e16cc2da87610ce616242c9871b0b4e14f42a4836715960c9c1a442e38f2209bc3b086791d5d09be18487910d2e) (ReplayFast.packedGroup 6 0x25c285803d0082006c28581bf0a16207c2c7401b8a16163c28584db0036055c285801b016e142c01f86b9273e23d4437804709b612a42638081288e4cdc080403d807a142c09c801b09b60d3c03b8156807b04e4285814b007e006c26d81ed0396107c0b997990ed20cbc99e8081007a009405b815f080a1ae49cf88ed11ea4acc43781f7098e250c2548305134619820b9c1390a16006c26d81578a0602dc0b98046829704e4285801b09b6052c2818177011e00140ab878502e617da0bbc6af0f2a05ce254952082af04e428585030036543c0df8421016e0c5c20e414b827200fc285801b09b61754bcc8769081a0cbc21d8081004a02dc0a584a9217a107201ec03d077239aa0a5c50b00361abc21186b92692542c1b1871300d23db209cc50b0b1d00fe285858f0a16136c00d80b70d724e7c47a886f10c204bc01f411ba73e163a04bc50b003602da01fd575008d00f6057803f011e006c2858791012e046c15483a5007a0bb43ba812f0e9100f68d783ad0079046e9bc87110036142c8db923302361d2439e891b2471046e17686b91099025e047850b012d02be01f808f0a1602bc3c885a7073e49e2057c03f011e006c28587110e2a4de42d3922b24fa4744154811b05da1dd201fc08f0a1600fc04bc791028500fe385803f085226b409c82d104723a3c04b403f807e142c05741398196031c09c8e8f014f052c05387fd1de504e609c82c5012e3bcc0a5c7150295025e28580968273032c214850b04ca04e438a8097029700940348f648273142c04b80a78296009204bc32d014d00fe2ea803f01fe4cdc0f2403f807e10a438382cd05a61b5409c851d0202027404b8ce71cfe39ea09cc06f0a1617b42ea81cd02ae04041ed8f9f287a236201fc5d5039a01bc28583d707da0a0c14284b1027203fc04e843b02ae2b4c11c870b007e0dac2f6853f0aa2079a09cc3d72e0d00fe1918ce70afe017a00dc139004a006c3fe803f0297021c0a4d37d029100fe285817307a6052c01f827d00361c2c33c80af1cf905ce285814b004a140c01f827d00361ff41158b27010e1a1c38892ff2d224aac0408099042a0cfc4568d770fda01a44028270829700fc13e801b0ffa104c8768b270e22021a01fc50b007e04e40128041037e01a41708f4e829301a47a58f5b04c23d3a01fc01b0a1600fc0028148807f00fc2858001029602844cc81768297140c000813584c6009201fc50b0002009400d87fd007e1c5409a414980de24aa09ac06902670e7c7ad403faa1e102caa3857d23ee0f7c5938086805746f41f891b68037052c2858139004a01a40a480a1005600fcbcc813308ca040400d8f8b1ef61c44627403f8296142c0df8149014204e401280690a1605f401f8f7305c21fbc6fb838b05523dda01fc14901421efc26d850b027200940a4802b007e05f40508069029606446fb838b026a3e1201fc2e1007e05cc42a419180560094034850b09b6176c00d885702e63cca0bec1490056028409c814b062a05de080801b8826028430d801b056105ce170884d09520ae43e4414989b6142c0a5813902e605240bb850b11cd05de09c802500d23e0c38a839f1ef90526012806902ee10740be81491e9d05f622183ab170905de195850282e7142c0a581be82b71e447b241398a1600043c8813882973bcc388870b264e0b4407f83fc828705ec3fe81a48273142c000814b1216140c0a18138829b22ec4668854828709f4214870704ca05ec3859353264e03fc8aa8142827301bc285858f09260104023834f09524ecc41d850b033e163c26d886b25721854355871715f205341da82570ffa04e20a6cd9f295628d434b414b8a1600040df814b0ffa092440d81a4829705ec388814b26fa5344156414b845e05261708040828750dc0bd4139892647cc15e91ec826b2184097858e826700042d3411b825e1ae43a44095abba0252002c11b000a01dc0b781ef023604ca002c00502360684099c42b2c32020c02381fb0b4a121a002c025023601040b7800502660b7449d8235087104ce3b4835082375864037813311161e4400284b30a0600b42d4842b039e046c4968135008221741fc8e13002210d420e86ab10723dd41848047268602042f081390d9a15dc0a482470285052638f84970ce608720a1c4db09aa12a42c741398e2e5df42d28247249104d609980050966046c3e9413380de10ac3e0813302860092099d50f2c320014259850302660e0c20e84070392048c42e858f0792011c254932b2b6e178416d88ed11e6219c3ef88270ace0c9413381ac8267543c00284b30a0610ac984841d016e163c1e4831a800b04d401581332c32001209ac1332a1e586418041338856583c09a802b026504d648c9647095904ce09983af02fa17c2099c3710959046e48c837081e348ac23f8fd281af16ac496400591aa168400240d18706256c49640a98ba2153429d854b2e9101b691883cd1fb501260b794fd010254ec0a68a31147628dc024878b14860b04358873d0e7101260b795dd004a28c451b80492a76053451d84a900ee27842e984431432057c036959b09b60e5c288854f140501b61a18082809301b41758a3102de1e2c22483832a76053451d873d009101b6366816f2a7604e40a494fd0ba60a5c212879c809324e41f795dd004a3e74034812f1f2a))) (q (ReplayFast.packedGroup 6 0x29633b86b681231f4c0238091037e00141a7889307f60224008806102de0e8c21a883910764acc16b80b1015e0a24719850300a602f405240af81121f4c1fd83a3086a20ec95c8044814b02bc2d44091800a0d3c9d092b31072112a029c50300c205bc6fa87e9107602241fd83a508690046013806102de000c00d804100221ed416b4011802201840b78003003601041fd80050fea4acc3f488390212020445188e501a235dc2814011804e01840b78003003601041fd8011086a20e408392b306b5009e002834e803b02840844003808216a43c980270f26010400e8011000a09e4029834f00c205bc74c82b30b52000c281890b016e1acc36391dc80074cf42d483fb00c2001454783292bf205a40b2883910764acc10487e9017a000c16b405391de0102013c02705d206fa01dc7930075011608d80b6805b35742444011829a0016022806102de00b42d4800500a61da428180110122109c2be88e50e1e1bf442481891206291c24b40918122001400ec92d0776516a008c091003a0042048c053000a26c4472401d803a01840b7802d0b52006c00288e50dfa21240c4857b120613141034011925a1e44008406f898a506a029c00511ca0074022806102de00b42d4801b0b4e354cb0989b70f2213140af401d80c205bc01685a900360014048806f00a6239437e88490312031400e84c5091a447488790f526f60f948804091808a0014030816f18f62392037c091000a0eea008c0a50a0601840b7806f111600b42d4801b0e3e1aac0088040812301840b78045255a00b42d4806102de006c06b945a808b01840b78005008a01dc281802d0b52006c1df88e504f21bf4424818912060d7c01283e10e7e06c2022c00500c205bc45780910a06011429980f281230104030800502de01bc45081d50122089c440409180c205bc1b889b1008902361f28f4280c3024406582dd01be018404640cb80c21f4c111850280c3018404883d1010a107439f8f6080c302441e886cb0baa517ca8680910d961754a2f855300c20c84153409181221f4c032815a816b01947a84091823251aa044c8cd000a22ca01bced902a200dc0188912810b02141e88479065e0452042c0df0ba6019401283cb00320a2caec406181be143a028c3af0f1d00ee47e802781b610c200bc01700c2009c287801b0f19005e01d8061004e18142cc802f002e06140e181bd075a0ebc79081df00a25c8404293710ec21c92042c599037a179c42981e70b8a26e40c740518b3206140e183ad00a206f42f380170c825e5c44d8f050ec24dc4009802f010a024201dc185004e166403081c3075e00ea030c027030a02d400d86990196179c2cc952b0fe65424247820d0f3e01843b097210111032e01380b50036143205ac0b52a5605bc16e90de816b061405a859907965424247820d03860a7c13687612e424dc205ad719095901461b693a4804f009cab68051004e005c0c280b50212041c03a80cd0b5203e42cb832d1d1e474406588fc81f304240838075000a055c0a986b700ae03e44a04157a8da00d4a0d8473093e1f52066c017004e014405a81070212055c0af80350199057e0a994c50335055e084810700ea06142cb832d1d1e067402b8927063a05d205ac16f095a0b7449c911b1e720c1c0ca4051ae32009e0138599016a014208ac2dd08cd02d61d7879080a3009c2cc8791022a009c2cb818500a2055c3fe8207283211ca028c0270b3204540ab87fd040e195425588b50c4a188c370808f02de014405a41578b2e06141be8579040e19741254115804e165c2cc8017030a1e441d7811502ae188c13788d5023e35bca2e41578d2e51ec4204115a84606ea013c185004e070c1d7829f2bb21e42013c1850ffa009c1be83af04fe1e42048c79f08e2594c2a840278ec24dc4013834b0229009e0c28d572bb24f740de826d2e41005e00b85990bce00bc0c280270ba2147432080912a8a1d7c3b093f1063e1ff49b897090c4a004c25888190b9d02269b881e68077006c3c740278d96005c2cc81851411005e00b80270d96536c3c84027830a165c0448790802f055c01383af002e12b42cb9126802f009c1d681570d960c8413a85970076006c38e81731d2e07e40ba946f0c4e0c4421487fd002d00ee01d9278804f055c0af86cb005e064c0af815702ee1b2c1848185003605f41be85f50ffa009c0a9417da6824604329871e82ef12b4211857d0d9505ceb3e85390e3d057e0c285970385055ea958157075a1b2a0abc599286902462cc8147038100f6012803d1486101c0ed8a3a807b0754518816f0f16055c01e8091084e0a842be89f307ce4f2477f409182ae00f4012840713c228644bb8a3a807b00940b7878b146202444f0803d0c1228f40b08a191b9e1fdc3ef8394812305bc2e8878b0bd2109c15087c7088e15f4a9589f309b60f6c7568091094e283a0abc03d02de233c1d8878b0c2216642cd8a3d1432283c1348a3a8297106c4b741439486115c51b4139855a27ca04bca25296a2862044c3af038500fe5178bf501122c5a01ec03d007e0094034878b1ec900fe01e803f00361e2c1e582a3007a233c3c583b1012d00fe01e88cf07621e2c01f809782861c44135403f807a1e2c00d83cb01563cb401e88cf00361e2c1e580ab0762401c5598ff104be3fba01ec50f0037) (q (ReplayFast.packedGroup 6 0x44041f2910e835306a405a41df848e0e7c92141dd9d1e030a0edcf090d6d000670a8000812b025400041d5868a00020e5c213000101ce03980008393083400041a983520002054c0a90001071e11d800083830f2c00041bfaf2e00020d8c48f0001030e0618000835b2e1c00041a785e600020a7c14f000103de07b8000834b355c000419f844200020cec27f0001066eacd8000832b26040004193868200020c8c7d70001063e4af8000831714d400041898f9a00020c3c7cb000105fe3f9800082fb54e40004177aa6a00020b9c641000105be49e800082d354b400041658c1200020afcfb10001056e7828000809b01340004157aa7600020aac64700010546a798000829b1aa40004143abba000209fd4fd000104eea958000826b4fdc0004131a3d6000208dc4cb00010466aac8000822b4a9400040f9919e0002079c8bd000103769ee800081af179c00040d38bfa0002068c5fb000103362ca80008197166c00040c78b320002062c5d1000103062f48000816f1e2c00040b58c220002059c60f0001028e30680008143182c000409b8c0e0002048c605000101fe301800080c31804000405d8bfe000202cc5d30001014e8da804f1f15011e34395e0808b19dc3fe834b05a1010602080451f8e10dc7ec4045809e11349314041a45e3eb41ee921e80770fd42198fc6800f36b45a74005a2523fe426090f6800700042e984130876000402280050006556404a8131077a014c003855f14fa00ea003c41304fa011c2148ed90082001a029c04500820004aac80950826174c0f4888f0b45011e0009559012a000c1de8131008a01049f5800507d20f8ca29837b14fa3832003c0b3000d01060009559012a01040018005047229f41d9805d002a01140988025007635640298186808b000420985d3087600040029559012a0114004805d00b2264427d859510a50116000851b00020014aac80950826073400680150a4a04ec08780450002179c34186850b250116122802f040100160009559012a00940009559012a001400183b7008a04c402389492ae64d7c0cc952b1321011e0009559012a001400183b7082609f402382552c01011e001878e808b00040229559012a00940028003026229f41db804700a702d4000819901060edc53e860704224222023c0012ab202540028003076e29f402280250c0e165436580b527924822022c0012ab202540028003076e29f4209827d164e0f52020c0010826559a01dc08303321d9c25240058002104c2e980050875009e0bf8142800f1cd40004005800200140518734800b0004aac809500060ef400084130ba607a404d81cd04fa10a427a9559012a0b3c166845506fa0ddc1f4830f04022a5402b838f28cd000e000841304fa54ec2a7939100060014b6193190b0a533415540058002153c209827d00064e440e683cf06c9000e00093912ab202541dc4001800a001c000804500c205bc013850304665c8c0018279070e2182001c0030839009e001841d000201142d481230e76133a00ec67d002313c49b84003808a000c01d950f00060044ad880450f1a014a008c04500221e3422140118006011406d8905000201142d4806102de1e340aa909a8007001c207804500c205bc00180c700fd000e008800700c205bc13e8045000610a4383945901a5001e003806102de00140478027008a16a400e806102de00040aa8503055e4cf445d81f30fea4ae430a401d808a00143d98006802310940228814800b00140204007837e01142d480b705be01142d48047058e1e348ec4005885e00040d0809080030014022806102de0004286801c8003011436388b70002372402284a3000300140128045000204fc276898c80030114002802500021b1c45b832f0d96235494a4005804a011400395c50a060014461800700c205bc0008011011e109405087850f2a20d420383570e7e107c182838911da55c4418957d256620b408e82770e924b1c42f935b0b2e06f40ae95e32ba902860038011084a01840b7808f0a06000402380450b5202840c592db11ea235c178868d2bce1bec8e984db0d9a11f4ad781071cfa0b1472e40a1808a0a642d44011837e01142d482e5008e4aea003c011000e005c0504007875a005c00340a180c20dc40b74007869a140c02285a9000a01840b78041069e03d447780068113108c957949480a706fc02285a905ca239c8bc40478d3201160298011000a0d3c13c88bb0112140c030816f000a0d3c023933d018206fc9d087f52572011400080a10fa6119408e8cbc818301840b78005069e006c4cc8045101223b2044c053000a0d3c45d806102de006c04487f5267a1f42044c7e91aee0204030816f00360422029c0532a1e0184029816f011e06fc04480c10a06107400288ab016e0c5c2c740c180c2014c0b7808f037e02242069713083a390405b40bd8e7e31f49d5405380a60102044c0530082543c04480bd018204d428140c1881601840b7808f0112006c00280a12e46343c0f183932cc6037205ec08900a624b4427879100a601843f795010a06104c0b780a10e7e006c371972303c621b4365811d08064024937838d05b5022602997890081014e030816f00360014044801d0a060d3c61d8053083a02c425082d68113022405b858f074a0302057c01b0e3e041c084946d08d1) (ReplayFast.packedGroup 6 0x14ec04fc00b001200bc2588df8808f011c02e80d1224d02467ac911d009e43d2023c04700c2024489340478036011c04f809b0d320604064d1310187062c7b2409f8302006c04f869903cd027e0a78f9f0c5a189403c8181003638e4241805b2bfa4c940d64047808e026600d869880a3026c19d4047813e011c2e485c7030203fc00d8051004a026404d8087090a15d43fe848326e651e42d6862f002a403422d853f109605b4631406d8de601b204cc181035a028a028c09f008e060400d811b0146044c0f3811701320324a7b80c300a2070a064c18103ce1ff42c0801702d6070c06483b4813306040f387fd022617242e381510a3a16040b581c3019210f404c8e8682a306040f3811308b64dcca7b832f01865e24bb941178c4e147c29181168237060404d811b0c5e053413d411b818e032c04d818108b600549b9827a81ef0fc42198fae813f027c00d8d22813f006c7848181013e120c043409f80fa028c02385c90b8e06040a88086808f52b401086ab295a06a405181cd03a6006c04f80ad0f1e060400d80f70236036c02386990042014c3748f16813f008400d809f03a106a6a56809b1c61062e02790fc830350e4a6b937d006a51b431280c51f3e062c068853b295a01c60e683d907d60604038418b8352062ca6881a929ae05cc01280691eb506a6a1c86251f3e188ca36937d29ae4dc449880d7027614740ea81cd07b20fac0c0c2ab2ee505ce065804282b705941ce911b221a10547b24115924e11c2085c0c1016a02cc06285a281c700343d3407d81c601f40ad809b0216060478486bd254e081a085c07d02b612140ad809b01c6009c87f8f5708661a6488840e382b6026c38780e300fe03349c08206819f002caf8407f8e1e038c0ad809b040e056c06785a30d560084069807f005e042c47440e380fa12140ad40cf8e1e01f40ad809b019e032c0db9381040e4d34b00407d82e6056c03e802501c604520d0d31526e5045604d80cf0e1e081c9a68ef280fb04540b9815b013601fc38780e30342081c3558021005e01f42ba41a182b605cc04d870f01c604540c3c39d040d045607181730e0a1c3c05b815b01a601fc04d802f040e04540d9818701064d3480682d115e606a20c3c02f0d56008410380cd0aea0684355802f0ffa3e8c0c3900d05a2393c4fb89c1074e225a0d9c02f02b6026c03f80d302e61c3c355802101c60454103805703664dd42ba41b382e61c3c071815b0136412c1034115822a081a0d4c9d3228227da0c3c6a12be23e8c23d800b114d038e355817300421c3c05b815b01a601fc04d802f29aa4df49c0865528da060407980cb019a152c29d80ef004a020c2e786a10d92106427b834901c6273c77a8123030e27548a08a06830f4fbc0ff417382e6056c069807f013600bc6918187040e00940659380830f081ca6a938111d20634085c53b0016042a03ecfa300fa57c20b9c15b0136076c0ad809b004e05cc498977d05cd05ce0ad8027013603349c0869905cd04560e7811503fe015c825842d28ca15d20adc1b302b602dc34c82a702e6056c05b851082e705cc0ad80b71e12061c35b417382b602dc34c81b303cd056e35e81b3054e05cc28881b30f1e1c3c00d81a902b60e720d9d37d0caa51b40d9817303ba061c0de41dd887e3a6c36341d7a38e3e2c21991ba838f3f4493b8433248d06f609a81738e261c3c0b941b3aa2a0b22029c053238d061e34c809b223a144404d818b1e120d2c080946d030e3d620b9c175054e05cc9c041ad9eb244740c3c04f030d062e7ac84332201060626288e882ff0c1c2298a3082e70374498833682d3031c0adc0d7038e02820a5c2ad0f860a545fe41458bca052c512414388ae0c1c5214141882e561a096c41b1ce1048628e81ac821757c42e740f58b0e0da2067c0cf01ba4e02067c0c7016a1af415340998012031c06b8183038606f402184f10902005404c87fd0036005cb909427039a05fc01780cf059611640ea8523263203d431840cf818e035c00a8183037a010c2789427005e5c840bf8119039a002423781c3002e03d43989485019d03d621e83b4819f026419a801b03a103260d98259275d030e0648043037a070c061801b187a033c1d883390f1e0482067c4830c4653343169373001200540ac81cd00b200bc067805d03ad032602181bd0386030c064814701ea51e41da95e1023503d60b9902f02b503263cf8a4d1262442c0b940c38086041c08482a700ae01d474782e28133037417182a68087079c021805f8592070c52686dd0c4634e410d84cc808704b40f3937d02ea006c0a0838b018a017c02e80c3008600841ba833d13720514235803528a21614784938f0d82040474d810b0a3a1a8c1e980f5059e186c0648cee80870e2c062804326fa1aac156943901321964b298143037a15042a8839907b22c9a0a1c6ab055a06cc0c08c570769030e0ba805f00ba079c0a0838b018a010c00d83af023603dc21f80c901b62c9c1f582810732154428e81bd14d223a4af0405f8282017c0f3838b02d216f4062817500360dd419e8145006a545c085951280bf079c0a0838b02d216f49be817500361aac15688c901fe50e401a80990cb24c6406181dd26a606cc02f9463024105060ba801b0d8e074419e412d83ce050c0c48141065e062c09641e3a1ea)))) (q (q (ReplayFast.packedGroup 6 0x940138f570d3201942489110807f14ec062943f0b9d00ce01980cd003e020c2a680cb004a031405980c1007e03b408a80ef0fb227840b080691e7d011e7ad83f51ea900fe01280e50d32009424881a30d3253dc00e40338196033401f80250a9a01bc0198423084e0ee40cc8166806701bc9be80d10a9a00fc0ab80cb004a14ec2a5801f018a00cc0be844701560f64a568047052a27cc03282872802022a037d37d007e15342a5917d0af9010e1638f5a807f15342a580cb003e0334041802526fa010c1de83bb0ed20d24055806912623d547948247007e17e2021c0cb004a02a48df4033803e144200ec043003a00cc20a8fda8087499492084331f9100ce1fa801c8063001405183f6803f0014066839d003e1a64002806f040d007e0028109000a01bc1038071000a056c05b806f01ee01f401780cb004a010c06688dd274e01e418a80ad0012007c018803301320fdc1e2802b21520a44333869d040a0c3410c87ff0f361c8c08f94130a7a19e4463818c815b032c012800502b603dc03780b700f202b432886970cf200141fb847704a63d5a056c769000a056c07b807d020e01d40568daf2e7e381203cc00501c101c6002815b016e01bc07b80cb004a0384062800500e201e42e2806f008603fc00480e301d63894a0940ff8ed200140ad80790b8a01f406280ad01fe0e6495540ff80f21944712869680e300140ad807d08b21c62037c00502b601f4262806f26fa00bc06280430a7601c207bc00502b601f40178043018a01bc07b853b26fa1314038c4710c4a01c47cf85ce81ef0014066839d01bf085c1f280de81c30ef41b9849c80df00140844043800a010a036c06d0196031c00280e1030d01b600280c7057e032c037806c81c30014171406d80da085a057c005020e081c05794ef00fa1c6202bc0cb000a0b8c08380c70d32081c02b93511e121a0402a82f9008101b61f280c700da037e2268f548147028c1f2844d1f0d028e7c284152361015600280a30606041ca778207000a028c18186e3098a0152051c6e30d31026604c80a31eba1054889409981324412006c06101a2031c065846d08de189c312800b001a12c422d94ac8147447c04d9136814312c4a5640998132117405083350146026c7ef804f01364a22051c0a101320d4c1aa40a1813202840f5911281433c8405080df2efa035c33b834b26f6388c07080f7014615c407b8013295a12c4312869681ef016498a40a181320284002977d027619dc1a587fd0d321c2c5188137025e0adc4fe40a18ffa19dc04c8fdf089a463412686970ca242a204cc0990142388c87c80cf81ee24c2050cf151d96193c7b4409981323ea47e680a129ca152c0678fdc8133026488f8931014302842bd94d51095028649880a11e1e388c07bc0d726da031428e85cf08c211c400580091c71033e6b794d28143009404fc0cb018e539200ad37309060054ba2409987ba1a1c1999219013648ca036c005073900ee01d8fb907ba48fa023c0cf11d1010e069815a8057090c128844d082a484a00ed24f07ba3eea00dc3f908c5004605b80b4801f004400284c50212006c00791f502e9006e06294d68023004400282a68023001405281e2801f001405080d70739001604c80470202003c00280fe801f00ac023801109fe4d143168cf10235001600e8005001e193c32a95e1013601b2007c01d008e0404015800500362934238800b001e33c4af8862d0086026c34c806d8292027c0a84043aed61b7caf0400f808e11c4004800f001a2934015801b023624c4021869902d6007401580c5000a05cc0cb80c1014601f4af04043818a034429d94ac803b011c080801b0d3222d4089801b003a1a640a781e68057006c34c8005005603dc0368043013600740a44043808611b4029806d01ee00ac002801d22561ba4894406d808611b40f380f70056010c2368005013605b40368fd5245a0fcc925416d813600ac8ec40f7805601f4898402b808611b4002801b02da01f47848181002200ac37680f68303006c2c2416d82da060419a809b003a09ea0c0c0050de6060400e802a8303026c00e81fc82db00140b6809f013657820b6c00502a2026c19a4151a5261bb48ee4149813e4a2208bcd11025e3492021c043013244c4002801b2632010c04c809f0c46045c37691dd270200440154117800a006c98c80430132027c31192932702004407bd23707e2494a04fc09f0dca18d204fd28d0dd24762021c01b2632001404d807d0d325782002c0470202010c45a80990226010c00d930f0086027c00d80471a4203dc04d801d000903de02180f703ce006c98740f7803a010a04fc04300365b5200ec0470039010e04c811701ee004402181490049010e023804302e6031c236846f0c4e1894006845b013d045e07b8099002203fe0a7809903cd0046023801081ef006c69080470c5a045c03080d1013603fc07b802f02a21ff427f84f10ae211ec007809f295a0b2c67882b7162643f20a8c11700c2011c06880ff0132021a07bc047022e033427f801b00c2034407f809b1e1202646908005800a03dc886414f813609ea08bc1170ffa02643418623029e11b40f3414f8ffa010c0af81e7149a11c40b593c30591046e06b80c50a3a52b208bc0990122044e9be93ae813f0344030809e81ff18b4311846d08e2) (q (ReplayFast.packedGroup 6 0xebc063868d00de14740e590aa80df1b2c9e4916723ae097c7eb406b80be00bc1d88051105e0ebc06380d7031e064436581cb00d64f24127406b818e003a02fc0c7005e0ebc01190d280a300bc1d780c701ce079a017c001018e003c017805100d500be02f80c703860714087800f005e035c365806f027e025409e939303c20d1c1b4406f8d96043c0ac803901ea079a035c511064d017e06381c3030606140e2805f03ce161c1b4814704ea0914b00405f818e017a030d667001e591c06c950f00020184175802309bd0186000800f2c8e036406d8be5207d016e3b3802900b33c7c3ae82f90ec630aa028c0010196003c2888001019604d41d892c48097012c692805116520cbc03b802502ae1da45cd811d191e05841d0873f080218740d583c70fc501460258d2500b22a8c0658051001e28da028c05100b22a8c0238d2f1b5a5e24602405980a2540440b40518ac222c2025c445196e543c6478507023a04ac0ab8b28808f0144023805900b6323c2218cb70096349400a8983022e3144428849b0e7a08b48c3405b809634940008025008e00541d0805b1a52022c59483ff0251016e18a804700b2000402d81050891016e0258d2500020094023817d024e3012028c047002a016c000804b0b46022c012845d00c1012e00f805a808f016400a800100a205dc670804702ca012c0354047800200941d38059002a01440bb804680a32ca400080252b16016400a8d2502ca042c028406b80e6020a02dc05900b501865948d250e7a22244fc405b802a02d202cc05b016e0004028805900b600040128061002a030400f804c80c334a41fd8d250c3e05040928cb7032a2ca202dc059002a000406e80251a4a0e9c0a080472c3232da02cc0b719c10146694804b99c22a8c8a08b9a808f349443b8b9a808b003c01fc0150a2100ae00a8017800a144200ac001014d004e2d1800e8017069c9a8805b070100267a380e920150006000801500561c44002801326fa534400b80150056004c8fa800b000a4de40b7800901aa534479b401380260054015977d0e2a03c2015c013005624c404840358ece22940e3402b8056019c1cf8fca805700540098005147a077c51b40158002005405a803503c605d438780ef26fa00aa01ac013269a0004007801520964dcc2419479047a393c8b4402b801e005e1498138802b000400a81e329a205d200ac013001e006400781a08027004c063800f002a073402c80fd012a062401a93930235005600b8013002a11b48858013002a364c9bc80c70e49005609d8017018e02dc00a800f139e003c203851d018a043441d8096802b00bc0098017018e035c0628093019e06fc0af910b2c4613e2009c013018e0242009c0c7002a1c5407880c7001e005438a81c10e161c4400987fd298a4deca658045262a06c40e481c32e865c841d882ad2e4a040a00ac0c702d2078ca658017289e0672009c0c7018a14742aa801701ae004c50a83128027031c0f380c70242051c062851d0aaa09d400b80d726e201bc009818315d6321c9f896530afd003602380788003032c0638001029a027c9b9977d002a02a4316801300e2034403080a0800300ac065803f001a026c000400d807e012c718800c809700ac06580019b26000201fc0510063037c17a402b800a031c06582e3015e0afc015806b023d00ae01580cb000a0b8c06380af057e00c4084806d02a602dc38784af0132046404e822921520a44271402b818e001406582e3015e0afc0a980c7000a032c17180af057e01b405b88dd0e1e0f1404c869d0c7e031c00282bf0062041c03693a700561dbc15d81b7075a00fc2ef968905c2012c23b406b818e032c00282e3015e032c48d4033818e027c019400180fe032c06380a9011a00a43b38001026201ac06380290ece04c403d808280d7020c4f08a37144a28ec4e785e3048e0dfc035408d8152031c041808d000204c4051807b022228dc3b78247221102a6063809f2efa0892051c0c7010601fc065808d02620eb4369807b819608c403d8ce1173604b4692408d89ee08c46e9408b80b202dc0cd408785f200a203fc1a50031011e023841507ba440a03cd0ff05de4442038ce1f1c22013c6a54035806a00e4079403f807e42341bc8f44807f00fc20a844d211501be6b58f0d009e3b02032c171167500ee01d92631fb2105492640418082010e00f82e280831214103403f811a3d02019d77d187a010200fc0cb053600cc066801f00524e9c6b78086803f00cc7a9803f003e026c05b8f570d32113a00fc01f0d3204ca00fc0cd003e032c01f804301f20ee4211844702fa103405582a31e51010e204844309ee010c0c984991e9d010e34c804305f100fe06680cb006600fc7a980710ed2019434c806e80e30ef427e8f50807f3d4c068803e80cb00cc7a9806500df3d6c21b806f05cd01960328f5700df026c7b240658066007c06680c509b6037c05984890cee1c3c98a86970ca2052a01fcf5701be10dcbbe8f5a8067032c01280691a96007c29d854d0066034c0178079007e00cc00f807114620194066807f013201bc25f8f2880e3007c29d854d0066034c0178079013601bc03883f51eb653440774079818a0734a238d190b9e00d49c94071819a352c7aa904b1c9e00fe01a803e80df00cc04d8f5680cb00cc04d80cb003e) (ReplayFast.packedGroup 6 0x44000400b8006003c0038001006a030400a8ba702c2002605c80050002008c06b80c109ad001e0028003000200c452140038006437c00180d321a5000e00280d70006000401a800700ba034c27b950f141e443c1d086f70dea02f2003c00500060004003842305e25ab44f94007800a030400189e101ae000401a8a3d02c2008c0cc907e8007035c0008003009634a2001c005002e002406b84d9000e03040018b4f00021b8c00d842500260eac5b3800b2a16080a001c0010dc6006c21280230182170c2e0830b04fa23fc5b38003006e002a00dc0050182036406d863b0176405a00cc00501ae020a004c0050012005e05c84ef01ae000401a80832d4e1fe43e78eb2801b5a9c0b0823f0fed00262778009000f0004060840b081a001c5624009800a030406b8001006a2e8c3ae8b7100122d9c1d0842300160474009800d0406018cb2682fd0d1a2d3c3f087cf100a03ec13980b117ca08ac401401388820002006d4cf1d51002e06b8001006a03045d18157158a048c1058b9f003e0bf482d4009aa1e0006006800b001200040608ba6801b001400580c113c2030400580171735002e002801303b2035c00480190002020c06085d917ca07d43fc92b3102620e4005800d00362cec63183f9017d006e00280130182035c0048019000207642ec8be503ea4acc41c87f91026002c00680db01b2405c6d08064801b00140608be50012000406d80d90019004e00280d7001200640008013148634bc6778b3b08360fe4a168d2080270014009841b144a338400bc4ef0012009c0148009004e449a009c00501ae002404185c1002e004c5128ce100362f9c00e8829100100760028a2519c231dc41b8cd880370bdc4ba4013800a00fc00e8a37002e035c00480830bb217041528a191052283c1cd8013003500fe002801d146e27cc0a2801382ba001400480270002050c009802980ba443a00ec005002e0fe42ec95cd0e8e4ada00bc00501ae002400c89cf16121934594400d8f5a405a005c00501822f945128a4305d60b0c501400980120ea40124009800a009400480d70106002c8a08a248017001406b8083001200940b08063002e06bc05c87db1daa3382004c0050012035c04180c1170200944f083a7001600ec5d382ff2c7620fc41e88050fbe003410f868d00c629fc139400d800a03045d389e12c7620f43d587550481002e01280c101ae06643b38b7102c630e2004c00b0012034c00940098016002402e80128013003400e800b000a05d40d380d701060304825802920262f941b582b5114a0024849400d803a035c0068c3d02e9003606b8c3d002a003400ec03b0d31002e06b80c10fb206641b3836106de00740058041007e01748fa81e2807f001401f80d701821f6400e819906ce0d841b7800b016a010606980d123ea054a005c0d70cee002a00ec0d7003a53dc0ba80150019007606980d1090a007201dc005008e0054000802502fe00e60348f5680630054008400f808e34ba002c039000a003c0184039800a02940028225001f003c0028042805b1d9c04340138076009c0168013002a030c34c9130805b535428b8024802700ec0098687003a00e40228fc9086e3ebc343801d004e01042d185791fce4dc42c8802c808b013c1ee92211ade49c43b685cd24dd01060b284828073004c343801d00761a0401c804f07ba488493897b11b8d00e6343801d0d023f247f384371f5e5ec4016c76d1fc9004e01d80451f923f6c009867706b2007c9bc4013808a3f6c7e4869900263eec1a580451fb61a6401687031fc63f240208f3a805b01147ed8fc90d32004c7dd802d1f5e026425d803929de247c0838a30807301147ed871b0d31004e23a801300720d62022c03b004e0a6a020c4d1008d00ee02280b4807305949bc403580460092016d37902ca00b200bd70f1b09003600b800c8067009c0124013802600cc04140138002004c00f800e8067091c023402f85fa2772013c0010d32009c04d802f013e0322017c027013605ea011c023089200d4065802f0002026c01994e50d320032019c0350136000434c8224804f02a400640238046000401385108047000434c83af0762009c011802f00be00cc01c820f05f2538cab4845100b6198a01cc0010d320ebc013802f0066083c17c806708a239ba019c03500021a64019803a804f00d40008027075e015a013c027006a00140008699008206ea013c005004600d400081b50212041c0aa80750d32185cb004023806a008c0ab81b91cd5008e01a80cb005e0004011800500da023c0cf95bd00fa1b2c3b3805505f20d749364023806a00bc00080270072375caa384f70046026c8684039800200d401380cb0d8e02ac01c91131fea27c451781791a421cf416391172642444201cc0010a2100d6028803500a6016441793ae806b00e401a40598762018201cc051005e0ebc0e18449007201740ba848b269a022201cc053075e0714728950f0072070c0878159001e0004288818e806b0144017800f269a020c0eb80230069014e02881e7005e4d3402983af2882122c044405380a2079c01785ad005e1d9c02881e7269a0a9c002800101b60164029802305d63f84129919e80b3000406d82f9041e016417e932c80bf537c017c02f00a3000434c402f8002017c0358005148600bc1d88051105e))) (q (ReplayFast.packedGroup 3 0x28da003c0050006000450780230655000600080050076001c5188a4300061ac4024950f139e50bc47a88d7003e1a34010804d09b61c048648237005e280c3668425272209f473e8f091bf5001e00280030046001c024950f007a273a003c005007628c452186b114761cf43c088f30f56259c5074003800a289401d80051462290c0018025000e36546dd88f8800f001401d82fb1485000e01d842f004e00ac09a4001800a035c00080350182000c007800701a6006401d8a43174e00b40b096a708861fdc64e87df074200340d780851675001e00280d70106002c0018001006a03045d38161001e0024003400b8016) (q (ReplayFast.packedGroup 1 0xac7ab40058056003c01c800502fd00062288000800700ec09a400180760014518800314861ac40008a0f0e7e4eac47a886f000e273c09f8081188e) (ReplayFast.packedGroup 0 0x158005000600040194005806a000603480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37125 : (runProg 6 (evenMask 217) (s37125,get4 s37125 0) p37125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h46 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z6952 u44 44),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),Z4822,Z7720,(R Z774 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5483 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2472,(R (R Z6296 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3697,Z7317,Z247⟩,⟨(R u93 Z1077 93),(R Z4981 u100 100),(R Z7830 u44 44),(R u93 Z1077 93)⟩,⟨Z1811,(R Z5618 u102 102),Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z6458 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3991,(R (R (R Z7454 u16 16) u44 44) u80 80),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1225,Z5141,Z1225,Z1225⟩,⟨Z2049,(R Z5774 u100 100),Z2049,Z2049⟩,⟨(R Z2866 u64 64),Z6614,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4559 u100 100) u103 103),Z7586,Z546⟩,⟨Z1412,(R (R Z5267 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2230,(R (R Z6028 u64 64) u68 68),Z2230,Z2230⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6816 u68 68),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R Z7100 u44 44),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),Z4854,(R Z7747 u64 64),(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3737,(R (R Z7398 u16 16) u80 80),Z287⟩,⟨Z1128,(R Z5030 u103 103),Z1128,Z1128⟩,⟨(R Z1839 u44 44),(R Z5654 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2713 113),Z6496,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,(R Z4155 u102 102),(R (R (R Z7470 u16 16) u44 44) u80 80),Z466⟩,⟨Z1329,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z565,(R (R Z4671 u63 63) u127 127),(R Z7629 u64 64),Z565⟩,⟨(R u60 Z1429 60),Z5298,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2291 u124 124),Z6080,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3321,(R (R Z6838 u64 64) u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7169 u64 64),(R u1 Z90 1)⟩,⟨(R Z984 u84 84),(R (R Z4897 u63 63) u127 127),(R Z7775 u64 64),(R Z984 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5552 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6366,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z320,Z3784,(R (R Z7417 u16 16) u80 80),Z320⟩,⟨Z1169,Z5067,Z1169,Z1169⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6542 u44 44),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z498,Z4319,Z7490,Z498⟩,⟨Z1354,Z5210,Z1354,Z1354⟩,⟨Z2171,(R Z5954 u68 68),Z2171,Z2171⟩,⟨(R u60 Z2962 60),(R Z6769 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z615 u68 68),Z4754,(R Z7662 u88 88),(R Z615 u68 68)⟩,⟨(R u29 Z1469 29),(R Z5434 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6146,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R Z6858 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3654,(R Z7275 u44 44),(R u20 Z149 20)⟩,⟨(R u20 Z1002 20),(R (R Z4936 u63 63) u127 127),Z7804,(R u20 Z1002 20)⟩,⟨Z1733,(R (R Z5580 u63 63) u127 127),Z1733,Z1733⟩,⟨Z2575,Z6420,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3860,(R (R Z7434 u16 16) u80 80),Z354⟩,⟨(R u20 Z1206 20),Z5109,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2033,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2033,Z2033⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6576 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4417 u63 63) u127 127),(R Z7546 u44 44),Z519⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨Z2189,(R Z5992 u68 68),Z2189,Z2189⟩,⟨Z3045,(R (R (R Z6790 u16 16) u68 68) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z715,(R (R Z4783 u63 63) u127 127),(R (R Z7684 u64 64) u88 88),Z715⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z6204,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3436,(R Z6879 u68 68),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7035 u64 64),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4829 u102 102),(R Z7731 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5489,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2482,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2482,Z2482⟩⟩,⟨⟨Z261,Z3707,(R Z7352 u64 64),Z261⟩,⟨Z1095,Z4995,(R Z7836 u64 64),Z1095⟩,⟨(R Z1815 u100 100),(R (R (R Z5624 u63 63) u102 102) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z6470 u88 88),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4023,(R (R Z7458 u16 16) u80 80),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2056,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2056,Z2056⟩,⟨Z2871,Z6624,Z2871,Z2871⟩⟩,⟨⟨Z551,(R (R Z4591 u102 102) u103 103),(R Z7596 u64 64),Z551⟩,⟨(R u60 Z1417 60),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,(R (R Z6041 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z6821 u68 68) u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R Z7112 u88 88),(R u1 Z42 1)⟩,⟨Z934,(R Z4864 u100 100),(R Z7752 u44 44),Z934⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3756,(R (R Z7403 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1142 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5662 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6504,Z2731,Z2731⟩⟩,⟨⟨Z477,Z4175,(R (R Z7474 u16 16) u80 80),Z477⟩,⟨Z1336,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1336,Z1336⟩,⟨Z2136,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,(R (R Z4707 u63 63) u127 127),(R (R Z7636 u44 44) u88 88),Z579⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5418,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2302 45),(R Z6098 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,(R Z6843 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z101 1)⟩,⟨(R u20 Z990 20),Z4907,(R (R Z7781 u44 44) u64 64),(R u20 Z990 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5558 u63 63) u102 102) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3817,(R (R (R Z7422 u16 16) u64 64) u80 80),Z331⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨(R Z1949 u46 46),(R (R Z5708 u100 100) u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6550,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z502,(R Z4333 u102 102),(R Z7501 u88 88),Z502⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨Z2175,(R Z5968 u68 68),Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6776 u68 68),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4760 u103 103),(R (R Z7668 u44 44) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R Z6168 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R (R Z6862 u64 64) u68 68),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3671,(R (R Z7293 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z1006 20),(R Z4958 u103 103),(R Z7811 u64 64),(R u20 Z1006 20)⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6430,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3866,(R (R Z7438 u16 16) u80 80),Z360⟩,⟨Z1210,(R Z5118 u102 102),Z1210,Z1210⟩,⟨Z2037,(R (R Z5742 u63 63) u127 127),Z2037,Z2037⟩,⟨Z2844,Z6584,Z2844,Z2844⟩⟩,⟨⟨Z529,(R (R Z4467 u63 63) u127 127),(R Z7556 u64 64),Z529⟩,⟨Z1393,Z5247,Z1393,Z1393⟩,⟨Z2209,(R Z6000 u68 68),Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z6795 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4802,Z7689,(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5464 u100 100) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6238,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R (R Z6886 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7074 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4838,Z7738,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5495,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2486 u80 80),(R (R Z6310 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z267,Z3715,Z7362,Z267⟩,⟨Z1108,Z5007,(R Z7842 u64 64),Z1108⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6478 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4051,(R (R Z7462 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R Z5151 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2878,(R Z6644 u44 44),Z2878,Z2878⟩⟩,⟨⟨Z557,(R Z4607 u102 102),(R Z7612 u44 44),Z557⟩,⟨(R u20 Z1421 20),(R Z5280 u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z6826 u68 68) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7119,(R u65 Z66 65)⟩,⟨(R u20 Z943 20),(R (R (R Z4875 u63 63) u102 102) u127 127),(R Z7758 u64 64),(R u20 Z943 20)⟩,⟨(R Z1627 u16 16),Z5536,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3761,(R (R Z7408 u16 16) u80 80),Z300⟩,⟨(R Z1147 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5679 u63 63) u102 102) u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u62 Z2748 62),Z6518,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z484,(R Z4215 u100 100),(R (R (R Z7478 u16 16) u64 64) u80 80),Z484⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨(R (R Z2157 u44 44) u46 46),Z5839,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2934 113),(R Z6735 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4737,(R Z7643 u88 88),(R (R Z591 u16 16) u44 44)⟩,⟨Z1451,Z5424,Z1451,Z1451⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6118,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3339,(R Z6848 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z113,Z3642,(R (R Z7196 u16 16) u80 80),Z113⟩,⟨(R u20 Z994 20),(R Z4912 u102 102),Z7792,(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6404 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3824,(R (R (R Z7426 u16 16) u80 80) u88 88),Z343⟩,⟨(R Z1197 u88 88),Z5096,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,(R (R Z5717 u102 102) u103 103),Z1987,Z1987⟩,⟨Z2806,Z6560,Z2806,Z2806⟩⟩,⟨⟨Z506,Z4343,(R Z7508 u88 88),Z506⟩,⟨Z1374,Z5222,Z1374,Z1374⟩,⟨Z2180,(R Z5976 u68 68),Z2180,Z2180⟩,⟨(R Z2997 u126 126),(R (R (R Z6782 u16 16) u68 68) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4769,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5444 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),(R Z6186 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3412,(R (R Z6867 u44 44) u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3677,(R (R Z7298 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u20 Z1013 20),(R (R Z4965 u63 63) u127 127),(R Z7817 u64 64),(R u20 Z1013 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5601,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2600,Z6438,Z2600,Z2600⟩⟩,⟨⟨Z369,Z3875,(R (R Z7444 u16 16) u80 80),Z369⟩,⟨(R u20 Z1214 20),(R (R Z5126 u63 63) u127 127),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2041,(R (R (R Z5753 u100 100) u102 102) u103 103),Z2041,Z2041⟩,⟨Z2852,Z6596,Z2852,Z2852⟩⟩,⟨⟨Z534,(R Z4519 u102 102),(R Z7570 u88 88),Z534⟩,⟨Z1401,(R (R Z5257 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2217,(R Z6008 u68 68),Z2217,Z2217⟩,⟨(R u60 Z3061 60),(R (R Z6805 u64 64) u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4809,(R Z7698 u44 44),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5469 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6252,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3458,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R (R Z7079 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z908,(R (R Z4848 u63 63) u127 127),Z7743,Z908⟩,⟨(R u29 Z1555 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3721,(R Z7387 u64 64),Z276⟩,⟨Z1117,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1117,Z1117⟩,⟨Z1830,Z5643,Z1830,Z1830⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z6489 u64 64) u88 88),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4095,(R (R Z7466 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1317,(R Z5158 u102 102),Z1317,Z1317⟩,⟨(R u45 Z2084 45),(R Z5803 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u88 88),Z6660,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z561,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7620,Z561⟩,⟨Z1425,(R Z5287 u103 103),Z1425,Z1425⟩,⟨Z2275,Z6062,Z2275,Z2275⟩,⟨Z3317,(R Z6831 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7138 u44 44),(R u65 Z70 65)⟩,⟨Z979,Z4884,(R Z7767 u64 64),Z979⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5542 u100 100) u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,(R Z6356 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z309,Z3765,(R (R Z7412 u16 16) u80 80),Z309⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨Z1934,Z5687,Z1934,Z1934⟩,⟨(R u62 Z2754 62),Z6534,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z491,Z4235,(R (R Z7484 u16 16) u80 80),Z491⟩,⟨Z1349,(R (R Z5186 u63 63) u127 127),Z1349,Z1349⟩,⟨(R (R Z2162 u44 44) u46 46),Z5853,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z6742 u68 68),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z607,Z4744,(R Z7652 u88 88),Z607⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5430 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R Z6854 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z998 20),Z4922,(R Z7797 u44 44),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3830,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z350 u103 103)⟩,⟨(R u20 Z1202 20),Z5103,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2001,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2001,Z2001⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6568 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z510,(R (R Z4367 u63 63) u127 127),Z7519,Z510⟩,⟨Z1383,(R (R Z5234 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2185,(R (R Z5984 u68 68) u88 88),Z2185,Z2185⟩,⟨(R u60 Z3007 60),(R (R (R (R Z6786 u16 16) u44 44) u68 68) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4773,(R (R Z7677 u64 64) u88 88),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6194,Z2382,Z2382⟩,⟨Z3427,(R Z6872 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3684,(R (R Z7302 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4974,(R (R Z7822 u44 44) u64 64),(R u29 Z1044 29)⟩,⟨Z1782,(R (R Z5608 u100 100) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z6450 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3879,(R (R Z7448 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u20 Z1218 20),Z5134,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2045,(R (R Z5764 u100 100) u103 103),Z2045,Z2045⟩,⟨(R Z2861 u64 64),Z6608,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z542,(R (R Z4551 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z542⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨Z2223,(R Z6016 u68 68),Z2223,Z2223⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6810 u68 68),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z767,(R Z4816 u100 100),(R Z7715 u44 44),Z767⟩,⟨(R u29 Z1503 29),(R Z5475 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6270,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3464,(R (R Z6940 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R (R Z6975 u44 44) u88 88),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4825 u63 63) u127 127),(R Z7722 u64 64),Z776⟩,⟨(R u29 Z1508 29),(R Z5484 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,(R (R Z6298 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z251,Z3699,(R Z7340 u88 88),Z251⟩,⟨(R u93 Z1082 93),Z4986,(R (R Z7831 u44 44) u64 64),(R u93 Z1082 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5619 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),(R Z6460 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4011 u100 100),(R (R Z7455 u16 16) u80 80),(R (R Z402 u68 68) u88 88)⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨Z2050,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2050,Z2050⟩,⟨Z2867,Z6616,Z2867,Z2867⟩⟩,⟨⟨Z547,(R Z4563 u100 100),(R Z7587 u64 64),Z547⟩,⟨Z1413,(R (R Z5268 u100 100) u102 102),Z1413,Z1413⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6817 u64 64) u68 68),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z7101,(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4855,(R Z7748 u44 44),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5521,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3738,(R (R (R Z7399 u16 16) u80 80) u88 88),Z290⟩,⟨Z1131,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1131,Z1131⟩,⟨(R Z1840 u44 44),(R Z5655 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2714 113),Z6498,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,(R Z4159 u103 103),(R (R (R Z7471 u16 16) u44 44) u80 80),Z471⟩,⟨Z1330,(R Z5166 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R Z5819 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6690,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,(R (R Z4689 u63 63) u127 127),Z7630,Z567⟩,⟨(R u20 Z1430 20),(R (R Z5302 u63 63) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6082,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3323,(R Z6839 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7170,(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R (R Z4900 u63 63) u127 127),(R Z7776 u44 44),(R Z985 u84 84)⟩,⟨(R Z1654 u88 88),(R Z5553 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z6368,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z323,Z3810,(R (R Z7419 u16 16) u80 80),Z323⟩,⟨Z1172,Z5068,Z1172,Z1172⟩,⟨(R Z1945 u46 46),(R (R Z5697 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2782 u126 126),(R Z6544 u44 44),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z499,Z4325,(R Z7494 u44 44),Z499⟩,⟨Z1355,Z5211,Z1355,Z1355⟩,⟨Z2172,(R Z5956 u68 68),Z2172,Z2172⟩,⟨(R u62 Z2965 62),(R Z6770 u68 68),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4755,(R Z7663 u88 88),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1470 29),(R Z5435 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z6859 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3656,(R (R Z7277 u44 44) u64 64),(R u20 Z158 20)⟩,⟨(R u20 Z1003 20),Z4952,Z7806,(R u20 Z1003 20)⟩,⟨Z1734,(R (R Z5583 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R Z6422 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z356,Z3861,(R (R Z7435 u16 16) u80 80),Z356⟩,⟨(R u20 Z1207 20),(R (R Z5114 u63 63) u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2034,Z5733,Z2034,Z2034⟩,⟨Z2840,Z6578,Z2840,Z2840⟩⟩,⟨⟨Z522,(R (R Z4419 u63 63) u127 127),(R Z7547 u44 44),Z522⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2203,(R Z5994 u68 68),Z2203,Z2203⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6791 u16 16) u68 68) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4799,(R (R Z7686 u64 64) u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z6210,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3437,(R (R Z6880 u64 64) u68 68),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7061 u44 44),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4831,(R Z7732 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5490,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z262,Z3708,Z7353,Z262⟩,⟨Z1096,Z4997,Z7838,Z1096⟩,⟨(R Z1817 u103 103),(R Z5626 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2645 60),(R Z6472 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4031,(R (R Z7459 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R (R Z5148 u100 100) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2076,(R (R Z5790 u102 102) u103 103),Z2076,Z2076⟩,⟨Z2872,(R Z6628 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z554,(R Z4595 u102 102),Z7597,Z554⟩,⟨(R u20 Z1418 20),(R (R Z5277 u102 102) u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,(R (R Z6042 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3310,(R (R (R Z6822 u44 44) u68 68) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R Z7114 u88 88),(R u1 Z43 1)⟩,⟨Z936,(R (R (R Z4867 u63 63) u100 100) u127 127),(R (R Z7753 u44 44) u64 64),Z936⟩,⟨(R u93 Z1591 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3758,(R (R Z7405 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R Z1143 u88 88),Z5042,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1885 45),(R Z5666 u100 100),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2734,(R Z6508 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z478,(R (R Z4187 u63 63) u127 127),(R (R Z7475 u16 16) u80 80),Z478⟩,⟨Z1341,Z5173,Z1341,Z1341⟩,⟨Z2145,(R Z5828 u103 103),Z2145,Z2145⟩,⟨(R u113 Z2927 113),(R (R Z6724 u44 44) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4719 u63 63) u127 127),(R Z7638 u88 88),(R (R Z588 u16 16) u44 44)⟩,⟨Z1440,Z5420,Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z6100 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,(R Z6845 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7191 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z991 20),Z4909,Z7782,(R u20 Z991 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5560 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z332,Z3818,(R (R (R Z7423 u16 16) u80 80) u88 88),Z332⟩,⟨Z1193,(R Z5093 u102 102),Z1193,Z1193⟩,⟨(R Z1950 u46 46),(R (R Z5709 u100 100) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6552,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z503,(R Z4334 u102 102),(R (R Z7505 u44 44) u88 88),Z503⟩,⟨Z1359,Z5216,Z1359,Z1359⟩,⟨Z2176,(R (R (R Z5970 u16 16) u68 68) u80 80),Z2176,Z2176⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z6779 u16 16) u68 68) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4761,(R (R Z7669 u44 44) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5439,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,(R (R Z6863 u44 44) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z163,Z3672,(R (R Z7294 u16 16) u80 80),Z163⟩,⟨(R u20 Z1007 20),Z4960,(R Z7814 u64 64),(R u20 Z1007 20)⟩,⟨Z1758,(R (R Z5597 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u49 Z2589 49),Z6432,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z363,Z3868,(R (R Z7441 u16 16) u80 80),Z363⟩,⟨Z1211,(R Z5119 u103 103),Z1211,Z1211⟩,⟨Z2038,Z5743,Z2038,Z2038⟩,⟨Z2846,Z6588,Z2846,Z2846⟩⟩,⟨⟨Z530,Z4487,Z7558,Z530⟩,⟨Z1394,(R Z5248 u100 100),Z1394,Z1394⟩,⟨(R Z2210 u44 44),(R (R Z6002 u44 44) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6799 u44 44) u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R Z4804 u102 102),(R Z7690 u44 44),Z722⟩,⟨(R u93 Z1496 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6242,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R Z6894 u44 44),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4839 u100 100),Z7739,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2487 u80 80),(R (R Z6312 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z270,Z3716,(R Z7370 u44 44),Z270⟩,⟨Z1111,(R (R Z5011 u63 63) u127 127),(R Z7845 u64 64),Z1111⟩,⟨Z1824,(R (R Z5637 u63 63) u127 127),Z1824,Z1824⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6480 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4073,(R (R Z7463 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1304,(R Z5153 u100 100),Z1304,Z1304⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5797 u102 102),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2880,Z6654,Z2880,Z2880⟩⟩,⟨⟨Z558,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7614 u44 44),Z558⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2241,(R Z6054 u88 88),Z2241,Z2241⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z6828 u64 64) u68 68) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7120,(R u65 Z67 65)⟩,⟨Z953,(R Z4878 u103 103),(R Z7762 u64 64),Z953⟩,⟨(R Z1628 u64 64),Z5537,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z302,Z3762,(R (R Z7409 u16 16) u80 80),Z302⟩,⟨Z1148,(R (R Z5053 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1925,(R Z5681 u103 103),Z1925,Z1925⟩,⟨(R u62 Z2749 62),Z6520,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z486,(R Z4219 u102 102),(R (R Z7480 u16 16) u80 80),Z486⟩,⟨Z1345,Z5179,Z1345,Z1345⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5842 u63 63) u127 127),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2939 113),(R (R Z6736 u68 68) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z594,Z4738,(R Z7644 u88 88),Z594⟩,⟨(R Z1460 u84 84),Z5425,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3349,(R (R Z6849 u44 44) u68 68),Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R (R Z7197 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z995 20),Z4915,(R Z7793 u64 64),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z347,Z3826,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z347⟩,⟨(R Z1198 u88 88),Z5098,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,(R Z5718 u102 102),Z1996,Z1996⟩,⟨Z2810,Z6562,Z2810,Z2810⟩⟩,⟨⟨Z507,Z4351,(R (R Z7511 u64 64) u88 88),Z507⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2182,(R Z5978 u68 68),Z2182,Z2182⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z6783 u16 16) u68 68) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4770,(R Z7673 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5446 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6188 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,(R (R (R Z6868 u44 44) u64 64) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3679,(R (R Z7299 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u20 Z1014 20),Z4966,(R Z7818 u44 44),(R u20 Z1014 20)⟩,⟨(R Z1762 u100 100),Z5602,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2602 113),Z6442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z3876,(R (R Z7445 u16 16) u80 80),Z372⟩,⟨Z1215,Z5127,Z1215,Z1215⟩,⟨Z2042,(R (R Z5754 u100 100) u102 102),Z2042,Z2042⟩,⟨Z2853,(R Z6600 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z536,(R Z4521 u103 103),(R (R Z7571 u44 44) u88 88),Z536⟩,⟨Z1402,(R Z5258 u100 100),Z1402,Z1402⟩,⟨Z2219,(R Z6010 u68 68),Z2219,Z2219⟩,⟨(R u60 Z3067 60),(R (R Z6806 u68 68) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4812 u63 63) u127 127),(R Z7704 u64 64),(R Z747 u16 16)⟩,⟨Z1500,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1500,Z1500⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6254,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3460,(R (R Z6936 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3551,(R (R Z7080 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z926,(R Z4849 u100 100),Z7744,Z926⟩,⟨(R u29 Z1556 29),Z5509,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z281,Z3722,(R Z7394 u64 64),Z281⟩,⟨Z1119,(R (R Z5021 u102 102) u103 103),Z1119,Z1119⟩,⟨Z1831,(R (R Z5646 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z6490 u64 64) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4117 u63 63) u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),Z455⟩,⟨Z1322,(R Z5159 u102 102),Z1322,Z1322⟩,⟨Z2107,(R (R (R Z5806 u63 63) u102 102) u127 127),Z2107,Z2107⟩,⟨(R Z2890 u88 88),Z6666,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z562,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7621,Z562⟩,⟨(R u60 Z1426 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2281,Z6066,Z2281,Z2281⟩,⟨Z3318,(R (R Z6832 u44 44) u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R Z7151 u64 64),(R u65 Z71 65)⟩,⟨Z980,(R (R Z4888 u63 63) u127 127),Z7772,Z980⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5543 u100 100) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6358,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z310,Z3771,(R (R Z7413 u16 16) u80 80),Z310⟩,⟨Z1158,(R Z5063 u100 100),Z1158,Z1158⟩,⟨Z1936,Z5688,Z1936,Z1936⟩,⟨Z2757,Z6536,Z2757,Z2757⟩⟩,⟨⟨Z492,(R (R Z4251 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z492⟩,⟨Z1350,(R (R Z5189 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2164,(R (R Z5856 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z6747 u64 64) u68 68),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4750 u63 63) u127 127),(R (R Z7653 u44 44) u88 88),(R (R Z612 u68 68) u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5431,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6130,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z6855 u64 64) u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R Z7231 u44 44) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z999 20),(R Z4928 u102 102),(R Z7801 u44 44),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6414,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3832,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z351 u103 103)⟩,⟨Z1203,Z5104,Z1203,Z1203⟩,⟨Z2030,(R Z5725 u103 103),Z2030,Z2030⟩,⟨(R Z2836 u103 103),Z6570,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z511,Z4377,(R Z7521 u64 64),Z511⟩,⟨Z1384,(R Z5237 u100 100),Z1384,Z1384⟩,⟨Z2186,(R Z5986 u68 68),Z2186,Z2186⟩,⟨(R u60 Z3008 60),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4774 u100 100),(R Z7678 u88 88),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1488 93),Z5450,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6198,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3432,(R (R Z6873 u64 64) u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3689,(R (R Z7303 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1065,(R (R Z4978 u63 63) u127 127),(R Z7824 u44 44),Z1065⟩,⟨Z1787,(R Z5610 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2612 113),(R Z6452 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R (R Z7451 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u20 Z1219 20),(R (R Z5137 u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2046,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2046,Z2046⟩,⟨(R Z2862 u64 64),Z6609,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z543,(R (R Z4553 u100 100) u102 102),Z7580,Z543⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨Z2224,(R Z6020 u68 68),Z2224,Z2224⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z6811 u44 44) u68 68),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4818 u103 103),(R Z7716 u44 44),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5476 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2466,Z6278,Z2466,Z2466⟩,⟨Z3465,(R (R Z6941 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R Z7017 u44 44),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4826,Z7727,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2475,(R (R Z6300 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z255,Z3703,(R Z7346 u44 44),Z255⟩,⟨(R u93 Z1083 93),(R (R Z4990 u63 63) u127 127),(R (R Z7832 u44 44) u64 64),(R u93 Z1083 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5620 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R Z6462 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4015 u102 102),(R (R Z7456 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2052,(R Z5779 u100 100),Z2052,Z2052⟩,⟨Z2868,Z6620,Z2868,Z2868⟩⟩,⟨⟨Z548,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7589,Z548⟩,⟨Z1414,(R (R Z5269 u100 100) u103 103),Z1414,Z1414⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z6819 u68 68) u88 88),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z7106 u64 64),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),(R (R Z4858 u63 63) u127 127),(R Z7749 u44 44),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3739,(R (R Z7400 u16 16) u80 80),Z294⟩,⟨Z1139,Z5037,Z1139,Z1139⟩,⟨(R Z1844 u44 44),Z5656,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2719 113),Z6500,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4163,(R (R (R Z7472 u16 16) u44 44) u80 80),Z472⟩,⟨Z1333,(R Z5167 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2901 49),Z6696,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z568,(R (R Z4691 u63 63) u127 127),(R Z7632 u64 64),Z568⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5306 u63 63) u127 127),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6086,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3325,(R (R Z6841 u44 44) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7173 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z986 u84 84),Z4904,(R Z7777 u44 44),(R Z986 u84 84)⟩,⟨(R Z1655 u80 80),(R Z5554 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3811,(R (R Z7420 u16 16) u80 80),Z328⟩,⟨Z1186,(R (R Z5072 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z1946 u46 46),(R (R Z5701 u63 63) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2783 u102 102),Z6546,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z500,Z4327,Z7495,Z500⟩,⟨Z1356,(R Z5213 u102 102),Z1356,Z1356⟩,⟨Z2173,(R Z5958 u68 68),Z2173,Z2173⟩,⟨Z2982,(R Z6771 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4756,(R (R Z7666 u64 64) u88 88),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1471 29),Z5436,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z6860 u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R Z7282 u64 64),Z159⟩,⟨(R u20 Z1004 20),Z4955,(R Z7807 u64 64),(R u20 Z1004 20)⟩,⟨Z1735,Z5587,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,Z3863,(R (R Z7436 u16 16) u80 80),Z357⟩,⟨(R u20 Z1208 20),Z5116,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2035,(R (R Z5737 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2841,Z6580,Z2841,Z2841⟩⟩,⟨⟨Z524,(R Z4435 u102 102),Z7552,Z524⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2204,(R Z5996 u68 68),Z2204,Z2204⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4800,(R (R Z7687 u64 64) u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5460,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z6218,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3439,(R (R Z6882 u64 64) u68 68),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R (R Z7069 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4833,(R Z7734 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),(R (R Z6308 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z263,Z3710,Z7354,Z263⟩,⟨Z1105,(R (R Z5001 u63 63) u127 127),(R Z7839 u64 64),Z1105⟩,⟨Z1819,(R Z5627 u103 103),Z1819,Z1819⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6474 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4035,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z414 1)⟩,⟨(R u93 Z1287 93),(R (R Z5149 u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R Z5791 u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2874,(R Z6630 u44 44),Z2874,Z2874⟩⟩,⟨⟨Z555,(R Z4600 u102 102),Z7607,Z555⟩,⟨Z1419,(R Z5278 u102 102),Z1419,Z1419⟩,⟨Z2238,(R (R Z6044 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6823 u68 68) u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7115 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),(R Z4871 u102 102),Z7754,(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),(R Z5533 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3759,(R (R Z7406 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1144 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1894,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1894,Z1894⟩,⟨(R u62 Z2736 62),Z6510,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z480,Z4196,(R (R Z7476 u16 16) u80 80),Z480⟩,⟨Z1342,Z5174,Z1342,Z1342⟩,⟨Z2146,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2146,Z2146⟩,⟨(R u113 Z2928 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4733,(R Z7640 u88 88),(R Z589 u44 44)⟩,⟨Z1442,(R Z5422 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2305 45),Z6102,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,(R Z6846 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R (R Z7194 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z4910,Z7785,(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6398 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,Z3821,(R (R (R Z7424 u16 16) u80 80) u88 88),Z334⟩,⟨(R Z1195 u88 88),(R Z5094 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1983,(R Z5712 u100 100),Z1983,Z1983⟩,⟨Z2787,Z6554,Z2787,Z2787⟩⟩,⟨⟨Z504,(R Z4336 u102 102),(R Z7506 u88 88),Z504⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2177,(R (R (R Z5972 u16 16) u68 68) u80 80),Z2177,Z2177⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z6780 u16 16) u68 68) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4763,(R (R Z7670 u44 44) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3393,(R (R Z6864 u44 44) u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3674,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z195 1)⟩,⟨(R u20 Z1008 20),Z4961,Z7815,(R u20 Z1008 20)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5599 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z365,Z3873,(R (R Z7442 u16 16) u80 80),Z365⟩,⟨(R u20 Z1212 20),Z5121,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2039,(R (R Z5746 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2847,Z6590,Z2847,Z2847⟩⟩,⟨⟨Z531,(R (R Z4509 u63 63) u127 127),(R Z7565 u64 64),Z531⟩,⟨Z1395,Z5253,Z1395,Z1395⟩,⟨(R Z2211 u44 44),(R (R Z6004 u44 44) u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3054 60),(R Z6801 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z724,(R Z4805 u103 103),(R Z7696 u64 64),Z724⟩,⟨(R u93 Z1497 93),(R Z5466 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6246 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3455,(R (R Z6902 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R (R Z7077 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,(R Z4840 u102 102),(R Z7740 u64 64),Z883⟩,⟨Z1553,Z5499,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3718,(R Z7380 u44 44),Z273⟩,⟨Z1114,(R Z5014 u100 100),(R Z7847 u64 64),Z1114⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6484 u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4083 u100 100),(R (R Z7464 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1307,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1307,Z1307⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R (R Z5801 u63 63) u102 102) u127 127),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2883,Z6656,Z2883,Z2883⟩⟩,⟨⟨Z559,(R Z4631 u103 103),(R Z7616 u44 44),Z559⟩,⟨(R u60 Z1423 60),(R Z5285 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2269,(R Z6056 u88 88),Z2269,Z2269⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6829 u68 68),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7122,(R u65 Z68 65)⟩,⟨Z954,(R Z4879 u103 103),Z7764,Z954⟩,⟨(R (R Z1629 u16 16) u64 64),Z5538,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z306,Z3763,(R (R (R Z7410 u16 16) u64 64) u80 80),Z306⟩,⟨Z1149,Z5058,Z1149,Z1149⟩,⟨Z1930,(R Z5682 u103 103),Z1930,Z1930⟩,⟨Z2750,Z6528,Z2750,Z2750⟩⟩,⟨⟨Z488,(R Z4223 u103 103),(R (R Z7481 u16 16) u80 80),Z488⟩,⟨Z1347,(R (R Z5182 u63 63) u127 127),Z1347,Z1347⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5846 u63 63) u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2942,(R Z6737 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z595,(R Z4742 u102 102),(R (R Z7645 u44 44) u88 88),Z595⟩,⟨(R (R Z1461 u84 84) u124 124),Z5426,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6122 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R Z6850 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R Z7199 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z996 20),Z4916,Z7794,(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6408,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3827,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z348 u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z5101 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1998,(R Z5719 u102 102),Z1998,Z1998⟩,⟨Z2817,Z6564,Z2817,Z2817⟩⟩,⟨⟨Z508,Z4355,Z7516,Z508⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨Z2183,(R Z5980 u68 68),Z2183,Z2183⟩,⟨Z2999,(R (R (R Z6784 u16 16) u68 68) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4771,(R Z7674 u88 88),Z671⟩,⟨(R u93 Z1485 93),Z5447,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z6190,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3418,(R Z6869 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1015 20),Z4967,(R Z7820 u44 44),(R u20 Z1015 20)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6446 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3877,(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z374 u16 16)⟩,⟨Z1216,Z5131,Z1216,Z1216⟩,⟨Z2043,(R (R Z5757 u100 100) u102 102),Z2043,Z2043⟩,⟨Z2856,(R Z6604 u44 44),Z2856,Z2856⟩⟩,⟨⟨Z539,Z4535,(R Z7575 u88 88),Z539⟩,⟨Z1406,(R Z5259 u102 102),Z1406,Z1406⟩,⟨Z2220,(R Z6012 u68 68),Z2220,Z2220⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6807 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4814,(R Z7712 u44 44),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5473 u102 102) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6258,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3462,(R (R Z6938 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3553,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z927,(R Z4851 u103 103),Z7745,Z927⟩,⟨(R u29 Z1564 29),Z5515,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3733,Z7395,Z284⟩,⟨Z1120,(R Z5023 u102 102),Z1120,Z1120⟩,⟨Z1834,(R (R Z5649 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4119 u63 63) u127 127),(R (R (R Z7468 u16 16) u44 44) u80 80),Z459⟩,⟨Z1323,(R Z5160 u102 102),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R Z5807 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u88 88),Z6674,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z563,Z4655,(R Z7622 u64 64),Z563⟩,⟨(R u20 Z1427 20),Z5292,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6070,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3319,(R Z6833 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7152 u44 44),Z88⟩,⟨Z981,(R (R Z4893 u63 63) u127 127),Z7773,Z981⟩,⟨Z1639,(R Z5547 u100 100),Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z6360,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3773,(R (R Z7415 u16 16) u80 80),Z315⟩,⟨Z1164,(R Z5065 u103 103),Z1164,Z1164⟩,⟨Z1937,Z5689,Z1937,Z1937⟩,⟨Z2764,Z6538,Z2764,Z2764⟩⟩,⟨⟨Z496,Z4314,(R (R Z7486 u16 16) u80 80),Z496⟩,⟨Z1351,Z5208,Z1351,Z1351⟩,⟨Z2165,(R (R Z5859 u63 63) u127 127),Z2165,Z2165⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4751,(R (R Z7659 u64 64) u88 88),(R (R Z613 u68 68) u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5432,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6132,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R (R Z6856 u44 44) u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R Z7235 u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z1000 20),Z4931,(R (R Z7802 u44 44) u64 64),(R u20 Z1000 20)⟩,⟨Z1712,(R (R Z5576 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z352 u103 103)⟩,⟨Z1204,(R Z5105 u100 100),Z1204,Z1204⟩,⟨Z2031,(R Z5726 u103 103),Z2031,Z2031⟩,⟨(R (R Z2837 u103 103) u127 127),Z6572,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z512,(R Z4383 u100 100),Z7533,Z512⟩,⟨Z1385,(R Z5238 u102 102),Z1385,Z1385⟩,⟨Z2187,(R Z5988 u68 68),Z2187,Z2187⟩,⟨(R u60 Z3009 60),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z696 u46 46),Z4777,(R (R Z7681 u64 64) u88 88),(R Z696 u46 46)⟩,⟨(R u93 Z1489 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6200,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3433,(R Z6875 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3690,(R (R Z7305 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z4979,(R (R Z7826 u44 44) u64 64),(R u93 Z1070 93)⟩,⟨Z1788,(R Z5613 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z6454 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3946,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z379 u16 16)⟩,⟨(R u20 Z1220 20),(R Z5139 u102 102),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2047,(R Z5770 u100 100),Z2047,Z2047⟩,⟨(R Z2864 u64 64),Z6610,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4555 u100 100) u102 102),Z7582,Z544⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨Z2225,(R Z6024 u68 68),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6812 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4819,(R (R Z7717 u44 44) u64 64),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2467,Z6280,Z2467,Z2467⟩,⟨Z3467,(R (R Z6943 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7026 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4827,Z7730,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5488,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2478,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2478,Z2478⟩⟩,⟨⟨Z256,Z3704,Z7351,Z256⟩,⟨Z1091,Z4991,Z7833,Z1091⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5621 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2628,(R Z6464 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z4019 u103 103),(R (R Z7457 u16 16) u80 80),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1278,Z5144,Z1278,Z1278⟩,⟨Z2053,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2053,Z2053⟩,⟨Z2869,Z6622,Z2869,Z2869⟩⟩,⟨⟨Z550,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7594,Z550⟩,⟨Z1416,(R Z5271 u100 100),Z1416,Z1416⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z6820 u68 68) u88 88),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R (R Z7111 u44 44) u88 88),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),(R (R Z4860 u100 100) u103 103),(R Z7751 u44 44),(R Z933 u84 84)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,(R (R Z7402 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1140,Z5038,Z1140,Z1140⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z6502,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4165,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z475⟩,⟨Z1335,(R Z5168 u103 103),Z1335,Z1335⟩,⟨Z2133,(R Z5823 u103 103),Z2133,Z2133⟩,⟨(R u49 Z2913 49),Z6701,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z573,(R (R Z4705 u63 63) u127 127),(R Z7635 u88 88),Z573⟩,⟨(R u60 Z1432 60),(R (R Z5309 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6088,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3326,(R Z6842 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R (R Z7188 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z988,Z4906,(R Z7780 u44 44),Z988⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5555 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3816,(R (R Z7421 u16 16) u80 80),Z329⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨(R Z1948 u46 46),(R (R Z5704 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6548,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z501,(R Z4332 u100 100),Z7498,Z501⟩,⟨Z1357,(R Z5214 u103 103),Z1357,Z1357⟩,⟨Z2174,(R Z5960 u68 68),Z2174,Z2174⟩,⟨Z2992,(R (R Z6772 u44 44) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z618,(R Z4758 u100 100),(R (R Z7667 u44 44) u88 88),Z618⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6156,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R Z6861 u68 68),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3665,(R Z7291 u64 64),(R u20 Z160 20)⟩,⟨(R u20 Z1005 20),(R Z4957 u102 102),Z7808,(R u20 Z1005 20)⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z359,Z3864,(R (R (R Z7437 u16 16) u44 44) u80 80),Z359⟩,⟨Z1209,(R Z5117 u100 100),Z1209,Z1209⟩,⟨Z2036,Z5738,Z2036,Z2036⟩,⟨Z2843,Z6582,Z2843,Z2843⟩⟩,⟨⟨Z525,Z4451,Z7554,Z525⟩,⟨Z1392,(R (R Z5246 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2205,(R Z5998 u68 68),Z2205,Z2205⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6793 u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4801,Z7688,(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R (R Z6883 u64 64) u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4837 u63 63) u127 127),Z7735,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5494,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R (R Z6309 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z265,Z3712,Z7359,Z265⟩,⟨Z1107,Z5005,(R Z7841 u64 64),Z1107⟩,⟨Z1821,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6476 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4047 u63 63) u127 127),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z5150 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z5792 u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2877,(R Z6636 u44 44),Z2877,Z2877⟩⟩,⟨⟨Z556,(R Z4603 u102 102),Z7610,Z556⟩,⟨(R u60 Z1420 60),(R Z5279 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6824 u68 68) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7117 u64 64) u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z942 20),(R Z4872 u102 102),Z7757,(R u20 Z942 20)⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3760,(R (R Z7407 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R Z1145 u88 88),Z5047,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5674 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2742 62),Z6512,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z483,Z4203,(R (R Z7477 u16 16) u80 80),Z483⟩,⟨Z1343,(R (R Z5177 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2156,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4736,(R (R Z7642 u64 64) u88 88),(R (R Z590 u16 16) u44 44)⟩,⟨Z1445,(R Z5423 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R Z6847 u64 64) u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z993 20),(R Z4911 u100 100),(R Z7786 u64 64),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5562 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6402 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3823,(R (R (R Z7425 u16 16) u80 80) u88 88),Z340⟩,⟨(R Z1196 u88 88),Z5095,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1984,Z1984⟩,⟨Z2797,Z6556,Z2797,Z2797⟩⟩,⟨⟨Z505,(R Z4340 u103 103),(R Z7507 u88 88),Z505⟩,⟨Z1368,(R (R Z5221 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2178,(R Z5974 u68 68),Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4767 u63 63) u127 127),(R (R Z7671 u44 44) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1480 29),Z5443,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2328 109),Z6182,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3395,(R (R Z6866 u44 44) u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3675,(R (R Z7296 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u20 Z1009 20),Z4962,(R Z7816 u64 64),(R u20 Z1009 20)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5600 u103 103),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,Z3874,(R (R (R Z7443 u16 16) u64 64) u80 80),Z366⟩,⟨(R u20 Z1213 20),Z5122,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2040,(R (R Z5749 u63 63) u127 127),Z2040,Z2040⟩,⟨Z2850,Z6592,Z2850,Z2850⟩⟩,⟨⟨Z533,(R (R Z4511 u63 63) u127 127),(R Z7567 u88 88),Z533⟩,⟨Z1396,Z5254,Z1396,Z1396⟩,⟨(R Z2212 u44 44),(R Z6006 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3056 60),(R Z6803 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4806,Z7697,(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5468 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6250,Z2435,Z2435⟩,⟨Z3456,(R (R Z6932 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R (R Z7078 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z894 20),Z4844,(R Z7741 u44 44),(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3719,(R (R Z7382 u44 44) u64 64),Z275⟩,⟨Z1116,(R Z5017 u100 100),(R Z7852 u64 64),Z1116⟩,⟨Z1828,(R (R Z5642 u63 63) u127 127),Z1828,Z1828⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6488 u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4087 u102 102),(R (R Z7465 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1315,(R (R Z5157 u102 102) u103 103),Z1315,Z1315⟩,⟨Z2083,(R Z5802 u102 102),Z2083,Z2083⟩,⟨(R Z2888 u88 88),Z6658,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z560,(R Z4636 u103 103),(R (R Z7617 u44 44) u64 64),Z560⟩,⟨(R u20 Z1424 20),(R Z5286 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2272,Z6058,Z2272,Z2272⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6830 u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7130 u44 44),(R u65 Z69 65)⟩,⟨Z962,(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z7765 u64 64),Z962⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5541 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6354 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,Z3764,(R (R (R Z7411 u16 16) u80 80) u88 88),Z308⟩,⟨Z1154,Z5060,Z1154,Z1154⟩,⟨Z1931,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1931,Z1931⟩,⟨(R u62 Z2751 62),(R Z6532 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z489,Z4227,(R (R (R Z7482 u16 16) u64 64) u80 80),Z489⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨(R Z2161 u46 46),(R (R Z5849 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2946,(R (R Z6741 u44 44) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z601,(R Z4743 u103 103),(R (R Z7651 u64 64) u88 88),Z601⟩,⟨(R Z1462 u124 124),Z5427,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R Z6124 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R Z6853 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z997 20),(R (R Z4920 u63 63) u127 127),(R Z7796 u64 64),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6410,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3829,(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z349 u103 103)⟩,⟨Z1200,Z5102,Z1200,Z1200⟩,⟨Z1999,(R Z5720 u102 102),Z1999,Z1999⟩,⟨Z2820,(R Z6566 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z509,Z4356,Z7517,Z509⟩,⟨Z1382,Z5230,Z1382,Z1382⟩,⟨Z2184,(R (R Z5982 u68 68) u88 88),Z2184,Z2184⟩,⟨(R u60 Z3003 60),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z688,Z4772,(R Z7675 u88 88),Z688⟩,⟨(R u93 Z1486 93),Z5448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6192,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3422,(R Z6871 u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3682,(R (R Z7301 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1042,Z4972,(R Z7821 u44 44),Z1042⟩,⟨Z1770,(R (R Z5607 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R Z6448 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3878,(R (R Z7447 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1217,Z5132,Z1217,Z1217⟩,⟨Z2044,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z2044,Z2044⟩,⟨Z2859,Z6606,Z2859,Z2859⟩⟩,⟨⟨Z541,(R (R Z4549 u63 63) u127 127),(R Z7576 u88 88),Z541⟩,⟨Z1407,(R Z5260 u103 103),Z1407,Z1407⟩,⟨Z2222,(R Z6014 u68 68),Z2222,Z2222⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6808 u68 68),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z750,Z4815,(R Z7713 u44 44),Z750⟩,⟨(R u29 Z1502 29),(R Z5474 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6262,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3463,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3559,(R Z7095 u88 88),Z35⟩,⟨Z929,Z4852,Z7746,Z929⟩,⟨(R u29 Z1565 29),Z5516,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2498 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z285,Z3735,(R Z7397 u64 64),Z285⟩,⟨Z1127,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1127,Z1127⟩,⟨Z1837,(R Z5653 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,(R Z4151 u100 100),(R (R (R Z7469 u16 16) u44 44) u80 80),Z460⟩,⟨Z1327,(R Z5161 u102 102),Z1327,Z1327⟩,⟨(R u109 Z2115 109),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2892 u88 88),Z6676,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z564,Z4659,Z7628,Z564⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5297 u63 63) u127 127),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2290 u100 100),Z6078,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3320,(R Z6834 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R Z7154 u44 44),(R u1 Z89 1)⟩,⟨(R Z983 u84 84),Z4894,Z7774,(R Z983 u84 84)⟩,⟨Z1645,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z319,Z3774,(R (R (R Z7416 u16 16) u44 44) u80 80),Z319⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨Z1940,(R (R Z5692 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2773,Z6540,Z2773,Z2773⟩⟩,⟨⟨Z497,Z4316,(R (R (R Z7487 u16 16) u64 64) u80 80),Z497⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨Z2166,(R (R Z5865 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4753,(R Z7661 u88 88),(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5433 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6138,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R Z6857 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3653,Z7269,(R Z139 u68 68)⟩,⟨(R u20 Z1001 20),Z4932,Z7803,(R u20 Z1001 20)⟩,⟨Z1723,Z5577,Z1723,Z1723⟩,⟨Z2574,Z6418,Z2574,Z2574⟩⟩,⟨⟨Z353,Z3859,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z353⟩,⟨Z1205,(R Z5107 u103 103),Z1205,Z1205⟩,⟨Z2032,(R Z5727 u103 103),Z2032,Z2032⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6574 u44 44),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z518,Z4403,Z7536,Z518⟩,⟨Z1388,(R Z5239 u103 103),Z1388,Z1388⟩,⟨Z2188,(R Z5990 u68 68),Z2188,Z2188⟩,⟨Z3041,(R (R (R Z6789 u16 16) u68 68) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z714,Z4779,(R Z7683 u88 88),Z714⟩,⟨(R u93 Z1490 93),(R Z5456 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6202,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R (R Z6877 u64 64) u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z244,Z3691,(R (R (R Z7306 u16 16) u64 64) u80 80),Z244⟩,⟨(R u93 Z1076 93),Z4980,(R Z7828 u44 44),(R u93 Z1076 93)⟩,⟨Z1789,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6456 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z3979,(R (R Z7453 u16 16) u80 80),Z383⟩,⟨Z1221,(R Z5140 u103 103),Z1221,Z1221⟩,⟨Z2048,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2048,Z2048⟩,⟨(R Z2865 u64 64),Z6612,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z545,(R (R Z4556 u100 100) u102 102),Z7585,Z545⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨Z2229,(R (R Z6026 u64 64) u68 68),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6815 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z773 u80 80),Z4821,Z7718,(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5482 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2469,(R (R Z6294 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3488,(R (R Z6944 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37125 ok37125)
