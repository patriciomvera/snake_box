import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s35321 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1153055660595642472) (lf 90117)) (node (lf 96218610196615) (lf 94568603549726) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238779568160) (lf 8265105220901695832128) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 8781695092272004923406) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 14362001475) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 12885540928) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 1130512368188047382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893033) (lf 140751985098774) (lf 893033) (lf 893033))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 9298113863140357341214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1130512370469748792) (lf 135804653068487) (lf 135804653068487)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 810743595673223214) (lf 106115288703129) (lf 106115288703129)) (node (lf 778271) (lf 140754334679156) (lf 778271) (lf 778271)) (node (lf 3391803) (lf 8560181064089500958776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 105564391079976) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 1130531059214909452) (lf 1663171) (lf 1663171)) (node (lf 860201) (lf 8707601874500905631764) (lf 860201) (lf 860201))) (node (node (lf 112711552835723) (lf 107212987498526) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362461201) (lf 14227767374) (lf 4362461201) (lf 4362461201)) (node (lf 5839167571) (lf 138001997414432) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 1107975676205760544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 94567664025616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 7084360464600666636328) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866671256) (lf 1062957274601717828) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260675) (lf 1044953871812460580) (lf 3260675) (lf 3260675))) (node (node (lf 999886538786652302) (lf 711652309242986520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 963865983540854830) (lf 1548459) (lf 1548459)) (node (lf 17248821465) (lf 972878683977482252) (lf 17248821465) (lf 17248821465)) (node (lf 3227975) (lf 1153056756886061112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 783715955561054232) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 118757658837006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1153049057888632852) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 878297596391964716) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 7822176178857304195102) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1130511269615927332) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 118760409694240) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 7084261372214724771856) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 1134999473396187176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 140750777180230) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 972878685722312742) (lf 3277077) (lf 3277077))) (node (node (lf 87046201075363972919787536) (lf 8264916047727113371672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362575917) (lf 7822284277342989189172) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 9003074034455920082956) (lf 1990851) (lf 1990851)) (node (lf 3473751) (lf 1062968272603676742) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 118757658886164) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 9076536757075279380502) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 18143082831885) (lf 864786796906020910) (lf 18143082831885) (lf 18143082831885)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996332616565440534) (lf 1130512369261789222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105719864) (lf 1062977062656868384) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7896026205551422750854) (lf 810727102998806544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8781695105466144456742) (lf 3309861) (lf 3309861))) (node (node (lf 99517145063557) (lf 8264961083723387158552) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 100060793208886) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 972868788506902542) (lf 15638241445) (lf 15638241445)) (node (lf 3195235) (lf 1099005866923688040) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 9076897092324469669996) (lf 1204357)) (node (lf 127005875364007) (lf 105563719991326) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 698140415009931276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 138551351017536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 1130531059885998102) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 9076861016248450646038) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 117660831105102) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 7084324435803647606824) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1062950677531951160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 7305739405685070168100) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 253979) (lf 100065759117336) (lf 253979) (lf 253979)) (node (lf 864792845495992472) (lf 819750794927980590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123160269340830) (lf 8559928838321111941132) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 1062968271664152632) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 810737552788455440) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 1098963530625744908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 9002839851673342902292) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020234769) (lf 117661971955796) (lf 3020234769) (lf 3020234769)) (node (lf 16309215443) (lf 138004279394336) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 1062940778772611104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 105562780467216) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 7084369471799921393704) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 140750642962500) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 140751985213476) (lf 3514795) (lf 3514795))) (node (node (lf 18144022437905) (lf 9297870665461944008728) (lf 18144022437905) (lf 18144022437905)) (node (lf 1564843) (lf 9298077843139431333934) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 8781532961585907662860) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 1062968272469459012) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 963877532842246168) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 126457193447558) (lf 1062934733740933134) (lf 126457193447558) (lf 126457193447558)) (node (lf 68726792233005) (lf 9003083046053221351444) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387275) (lf 864785697394393132) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 6715389548831227346974) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 138003206144036) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 140750642249760) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488019) (lf 6346436645261274316816) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 8265096200508301541416) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 138004280311912) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 9076626837863919976486) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 783709902878392344) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 1008905279020531764) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1153055654421626892) (lf 7315726437) (lf 7315726437)) (node (lf 3440987) (lf 140751985492038) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11342585991) (lf 12885450816) (lf 11342585991) (lf 11342585991)) (node (lf 1062944631225090188) (lf 123157382692916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601103884) (lf 1062934734143586324) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909359) (lf 7305739397988488773654) (lf 909359) (lf 909359))) (node (node (lf 9731956877) (lf 1008901984982138926) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 7084369466302363254814) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1130531060959739942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 1071986461069115424) (lf 2056427) (lf 2056427))) (node (node (lf 31338296188951) (lf 819734301850910736) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953443865) (lf 8264961094718503436332) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 1071986464089030764) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 1153051258119880742) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113757855906) (lf 864774696573861912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516143) (lf 963870381587415094) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1153022669206519822) (lf 16443547845) (lf 16443547845)) (node (lf 3375473) (lf 1099008065946943596) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1153055660998295662) (lf 1204359)) (node (lf 8486322021408760414342) (lf 116558836432926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441906360) (lf 1130494775330652172) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 1153052356020912142) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 14362001480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 140754333909014) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 1153056754604359702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 6346364587667236257808) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258007) (lf 7895981175048344272936) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509781) (lf 1107986671322202139) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042624) (lf 9002839860469435924516) (lf 17249042624) (lf 17249042624))) (node (node (lf 1269899) (lf 10201186328) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 864786790799114286) (lf 516157) (lf 516157)) (node (lf 1585320401457348640) (lf 1062926485121400844) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522881) (lf 1153049060304551992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 107212048023568) (lf 1155205) (lf 1155205)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747289221) (lf 738675560569667598) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638233256) (lf 972886381095862292) (lf 15638233256) (lf 15638233256))) (node (node (lf 918828891648401546) (lf 878296496611885096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 368657) (lf 138552827412566) (lf 368657) (lf 368657)) (node (lf 46734814781461) (lf 138004682096672) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513849524) (lf 882806686598234144) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84022336846697872777953286) (lf 116557896908816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 8264961092519480180776) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 1044943975603830854) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 9003074047650059616292) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793617) (lf 7084306412609045069848) (lf 53328528793617) (lf 53328528793617)) (node (lf 1466523) (lf 1135002771931119662) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1044953870201847820) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 140751985475652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (node (lf 3020251173) (lf 11677581358) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 140747891392526) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 882787994900365334) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 107213927071788) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 774706002561171486) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1130533259848810532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805122822326) (lf 1107994367903711264) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532423) (lf 6420241635954756255760) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 783720897994670124) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 138005085618292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 8781532975879558823974) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1062927584633028622) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 8781713137456840015942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342651525) (lf 13691543628) (lf 11342651525) (lf 11342651525)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 85222217744406) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 972885281718435862) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 98966985883700) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 7527136360068471586846) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 1130537658029604902) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585662906428) (lf 1108016358136594464) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1261038684137005078) (lf 79170072281104) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 94298575369917379513745432) (lf 7896071249239915102252) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510338127) (lf 1130537662861443182) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 1153055656166457382) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9298023787849274884120) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 918839882334961728) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1153030365788028942) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 140753462034542) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 94569274638376) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 1130512367516958732) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 118757188173844) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483274) (lf 878300893987373086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 385069) (lf 116561923440716) (lf 385069) (lf 385069)) (node (lf 1671312) (lf 101165472088096) (lf 1671312) (lf 1671312)) (node (lf 7852433461) (lf 118758261948448) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 684626313432203280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 783718698971414568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687700) (lf 118760410406980) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304157438144) (lf 8781532974780047196196) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572614550798358) (lf 138548666662936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 417835) (lf 7896071250339426730030) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 7305649320498383061004) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227973) (lf 1153051259327840312) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 15637749925) (lf 11543314476) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276495052932) (lf 882790748645785614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 1071975468502990868) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 878300894658461736) (lf 25840603766799) (lf 25840603766799)) (node (lf 532497) (lf 6715371534432717832222) (lf 532497) (lf 532497)) (node (lf 119311307530437) (lf 17181925408) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1062950674377408544) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 6198817656675055681552) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 7896071247040891846696) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1071965573368102982) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 1153052357497307172) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 9297915701458217795608) (lf 53330676293657) (lf 53330676293657)) (node (lf 2056347) (lf 7084369478396991160372) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 140751985016844) (lf 1892515) (lf 1892515)) (node (lf 3424597) (lf 1153051260133146692) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 11678277678) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 138550143057966) (lf 7315365933) (lf 7315365933)) (node (lf 15772246155) (lf 1130494775867523092) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598604) (lf 1107967979624333334) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783705509597364358) (lf 1135001675037114412) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 828753601303609382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852597305) (lf 130856380121120) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 7084333429808762830864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 8264925065921484406828) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (node (lf 3277089) (lf 1062968270456193062) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 864791189248278582) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549)) (node (lf 3473761) (lf 1153052359779008582) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92368641507460) (lf 1597518) (lf 92368641507460) (lf 92368641507460)) (node (lf 61026049810471) (lf 123157516910646) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611405) (lf 828747553654112278) (lf 15906611405) (lf 15906611405)) (node (lf 131407344877742) (lf 1044953870872936470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 9298077834343338311710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 140754334040102) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 140753998102560) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877015) (lf 954842291477528592) (lf 14563877015) (lf 14563877015)) (node (lf 106115288719529) (lf 1135001672419442732) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 140753461534830) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 8560172056890246201400) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 1134990677303214104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864796144030826654) (lf 1008911876090347584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927751) (lf 1098997065864609806) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 9076861061328427384936) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 1153056760107286632) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 95668115193886) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197744825) (lf 9298167936022699835476) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 9076842997451894620174) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 116561118134336) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 118757658902550) (lf 61028197556295) (lf 61028197556295)) (node (lf 202317522370664) (lf 8781695096670051434518) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 138003206307896) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 8781397866791225835556) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14564139161) (lf 94568200896536) (lf 14564139161) (lf 14564139161)) (node (lf 101716973658265) (lf 7896017207143898185774) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321431) (lf 140753998405750) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 8781541992974418231352) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 11274879016) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 1062934733606715404) (lf 1728707) (lf 1728707)) (node (lf 7047028777) (lf 972878684514353172) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 918821190502735902) (lf 95117487743109) (lf 95117487743109)) (node (lf 532527) (lf 14362001486) (lf 532527) (lf 532527)) (node (lf 14430150867) (lf 14496784416) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 140748494503968) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087250813060) (lf 95667175669776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091751) (lf 7822230227550390878248) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 1071964473856475204) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 1062968270321975332) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459926) (lf 7822131139562495524888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 1008901980485648430) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 8560117989505461846028) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293511) (lf 972886384317087812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 138003205963790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501005) (lf 9003074038853966594068) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 810742501865848876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 8264898036627138740254) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 891802896575283236) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1062957271447273504) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834823) (lf 711647910793822224) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 8265060171711282511912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 140754334302278) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 8560118003799113007142) (lf 3211543) (lf 3211543))) (node (node (lf 10625756967207516176400) (lf 9297933715856727310360) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8389140541) (lf 8265006135112823734324) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 9076861010750892507148) (lf 1990819) (lf 1990819)) (node (lf 3490135) (lf 1071975471858434118) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 12080234548) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 138003206012948) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 972868789043773462) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 107214061240366) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 9297942726354516951070) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 118758397141030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206715971502136) (lf 1071984262045827104) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1253401) (lf 7822230214356251344912) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 7084369473998944649260) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 9003056034351061729318) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499013) (lf 9297978751853001097240) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 963870381587365942) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1153012773601722382) (lf 16443613413) (lf 16443613413)) (node (lf 3342691) (lf 1108013066178445416) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1153055660864077932) (lf 1335429)) (node (lf 127005338427527) (lf 10603790366) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151800) (lf 85221546655756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1153051256509267982) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 16912769148) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 13690830920) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 1062934734277804054) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 1153051257046138902) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 774711499716657192) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 1130533261190987832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 972878685588095012) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 221195) (lf 105563317338136) (lf 221195) (lf 221195)) (node (lf 833265998702641304) (lf 7822239238048180518958) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 8781289767206029213708) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1071975470918910008) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 819744752043212816) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 117659019165736) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 140747891376140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542568) (lf 1153022669609173012) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 774698310208405636) (lf 1008895937332641822) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 368681) (lf 123159530176596) (lf 368681) (lf 368681)) (node (lf 14430134419) (lf 129752774836256) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 1071947978161569824) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447000599) (lf 9664266256) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 819747496393097256) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 140754334285892) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 8781695104366632828964) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749209) (lf 6420223625954293252120) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564827) (lf 954858784151945262) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 972886380558991372) (lf 1925349) (lf 1925349)) (node (lf 3359055) (lf 1071975471724216388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 1071941932995690510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639757) (lf 1153052356423565332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365063) (lf 107213927022636) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 7084324430306089467934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1044925283906158628) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 118760543928352) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532435) (lf 6420223621556246741008) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 9298113868637915480104) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 129756868862060) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 1153022670817132582) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 783709903281045528) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 972859992413749262) (lf 7852597349) (lf 7852597349)) (node (lf 3473755) (lf 8707908146763358076998) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11342651527) (lf 13087801408) (lf 11342651527) (lf 11342651527)) (node (lf 1062952877763674252) (lf 138550545711156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980293) (lf 1130537656821645332) (lf 13758980293) (lf 13758980293)) (node (lf 7449731119) (lf 972878684648570902) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 1135002774548742190) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 7822239229252087496734) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1062940781927301158) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1099008059235991584) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188949) (lf 819734302253563920) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 1130534364192292972) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 9076870032243798425638) (lf 3309863) (lf 3309863))) (node (node (lf 8412490009117514285188) (lf 7822284261949826400280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516127) (lf 1008906378532208694) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 972885281181564942) (lf 16443547813) (lf 16443547813)) (node (lf 3457393) (lf 1108015265201700972) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1153056760509939822) (lf 1335431)) (node (lf 8486322024707295297670) (lf 117658348077086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 828747552983023628) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 972859992816402452) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 878296495940796446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485289) (lf 15033172040) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879339913230) (lf 90170355646496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 747687700647411744) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 6420151563962208682000) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 8264916056523206393896) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764505) (lf 140754334187576) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304157438144) (lf 9076626836764408348708) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 7527136368864564609070) (lf 499763) (lf 499763)) (node (lf 193520556818464) (lf 1107962482066194444) (lf 193520556818464) (lf 193520556818464)) (node (lf 3547567) (lf 8781713129760258621496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 954870333050617872) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 98967589650476) (lf 15637749927) (lf 15637749927)) (node (lf 1026937276964839618) (lf 747682759824424974) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13355938164705535279146) (lf 1153030366190682132) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 918828891648401540) (lf 783718705078321192) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362412049) (lf 138553498501216) (lf 4362412049) (lf 4362412049)) (node (lf 51132995510293) (lf 135247849324571) (lf 51132995510293) (lf 51132995510293)) (node (lf 1103514964915290292) (lf 891813885987192864) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517438318590189256710) (lf 117657408552976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 7527136365566029725736) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955020955674) (lf 1130531063107223622) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 9076861023945032040484) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293663) (lf 756688305516773400) (lf 53330676293663) (lf 53330676293663)) (node (lf 2056371) (lf 7896161322331974303790) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1062968268711362572) (lf 1925351) (lf 1925351)) (node (lf 3490127) (lf 1153049061109858372) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 13087604776) (lf 1171591) (lf 1171591)) (node (lf 7315234859) (lf 116559910174766) (lf 7315234859) (lf 7315234859)) (node (lf 5302231115) (lf 140754333843470) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 118757322391574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 954857689941966892) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 7822194193255813709854) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1071946881670430756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913385) (lf 140750776483872) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782210711) (lf 7084324422609508073488) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 7527055302971760164908) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 138005219836022) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 972886382303821862) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 6715425574329711493144) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 9298167918430513791028) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1071934784021987342) (lf 7315693605) (lf 7315693605)) (node (lf 3375457) (lf 9076861042636729712710) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342651537) (lf 13691805772) (lf 11342651537) (lf 11342651537)) (node (lf 3154436111) (lf 12214452278) (lf 3154436111) (lf 3154436111)) (node (lf 14832738501) (lf 738675561106538518) (lf 14832738501) (lf 14832738501)) (node (lf 131407344877742) (lf 1153029266813255702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 107214463942708) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 864777995108745246) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881943) (lf 1107976778201088038) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585126035516) (lf 140753461166112) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10268893333) (lf 954842291477479440) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719541) (lf 8265006130714777223212) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 1108016358136594459) (lf 794719) (lf 794719)) (node (lf 3522869) (lf 1153056755678101542) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 9298077831044803428376) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 7822338327135587500096) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1044953870336065550) (lf 7047274567) (lf 7047274567)) (node (lf 3375481) (lf 1108019663248212084) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 95668786282536) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 118757658820620) (lf 680003) (lf 680003)) (node (lf 860263) (lf 1044916484389994516) (lf 860263) (lf 860263))) (node (node (lf 9887797121270329483268) (lf 878301993499017246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362461225) (lf 117661435084876) (lf 4362461225) (lf 4362461225)) (node (lf 15034056848) (lf 107762541953056) (lf 15034056848) (lf 15034056848)) (node (lf 68727329169461) (lf 1044925280483049504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954846693886673028) (lf 9297843639466133225488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 783718699374067752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905638552) (lf 138003206406212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162371) (lf 972886382169604132) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798350) (lf 6420178589958019465240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11584834534455200006170) (lf 8265006131814288850990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821471) (lf 972867688861040652) (lf 17248821471) (lf 17248821471)) (node (lf 3293509) (lf 1153052358839484472) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (node (lf 15637881001) (lf 112161729380396) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1130511268139532302) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1098997066267262996) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 819747502097350696) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 7084306415907579953182) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 747687708499165220) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896983) (lf 1071957873766367264) (lf 7986896983) (lf 7986896983))) (node (node (lf 118207768879251) (lf 6420178585559972954128) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 1153055656032239652) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 6420241640352802766872) (lf 53330676293649) (lf 53330676293649)) (node (lf 9224227824150015983770) (lf 819754093462863924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 9076842996352382992396) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 1153052359644790852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 100067638165556) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 882790749048438804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598572) (lf 140747554947094) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206245908614) (lf 810743601377476654) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 206716105818216) (lf 134154915053600) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 7896026205551489900690) (lf 783705504831881232) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 810742495758942252) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1071984265065775208) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 1071975469710950438) (lf 3178789) (lf 3178789))) (node (node (lf 99517413531813) (lf 7527091320773662916632) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7822284278442500816950) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 972867688995258382) (lf 15906709733) (lf 15906709733)) (node (lf 3490145) (lf 1153056757825585222) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92369178378372) (lf 14228414548) (lf 92369178378372) (lf 92369178378372)) (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 882790749182656534) (lf 15906480269) (lf 15906480269)) (node (lf 7449976937) (lf 1062968269382451222) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 1135006073083625524) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 954849988058923038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 882806692436803640) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 6789149506826970382372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007063) (lf 1134986279256702992) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 1135001672419491884) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054815) (lf 140754334629998) (lf 6376054815) (lf 6376054815)) (node (lf 3522871) (lf 8781532985775163473976) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 9298113859841822457880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1108004265119367182) (lf 7449927719) (lf 7449927719)) (node (lf 3506553) (lf 1153051262549065832) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 9076870070726705397868) (lf 1106053)) (node (lf 100616656707719) (lf 98966650126366) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197728441) (lf 698136016963354636) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 1153049057485979662) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 138003206029334) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 9076843001849941131286) (lf 16577896691) (lf 16577896691))) (node (node (lf 29138736029715) (lf 107215269199936) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772796951) (lf 6420241649148895789096) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 1044936279022436408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 9002758795676143108132) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 7084369475098456277038) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101321375) (lf 140754334695542) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 1153030368606601272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 774708755769425936) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 112161460944936) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 1071941932861472780) (lf 1613893) (lf 1613893)) (node (lf 7047028777) (lf 8560117993903508357140) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 107212987547678) (lf 112709673787525) (lf 112709673787525)) (node (lf 385041) (lf 15033172046) (lf 385041) (lf 385041)) (node (lf 16309199059) (lf 16846094368) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 118758396182560) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 8264952085320225423400) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 1130537660042870852) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 1098997067341004836) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 7895918115857467949080) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056381) (lf 1135002771931070510) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 9076626823570268815372) (lf 827459) (lf 827459)) (node (lf 3342663) (lf 8781541999571487998020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 819744752580083736) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121538) (lf 1044920335231418382) (lf 126458200121538) (lf 126458200121538)) (node (lf 8389500973) (lf 9076861015148939018260) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 878300894926897196) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 9297915704756752678942) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1130512369127571492) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 1071964470836232224) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118207768879239) (lf 711647911196475408) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 1008898681950814248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 127557845188635) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 8707691956389057855526) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 9298023803242437673012) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1153052355886694412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359067) (lf 1098997069622706246) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 116560312827956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124496039062568972) (lf 1044920335634071572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960527) (lf 9076545764274534137878) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731791) (lf 107214061289518) (lf 2214731791) (lf 2214731791)) (node (lf 134702322573477) (lf 6715425577628246376478) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419007622332438) (lf 138003206160422) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072827) (lf 1108013059601661984) (lf 2072827) (lf 2072827))) (node (node (lf 18143619768341) (lf 9297969740255699828752) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825639465) (lf 819749695013699628) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 140753058881640) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 8781713119864653971494) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 864774696171208728) (lf 125906229502117) (lf 125906229502117)) (node (lf 516151) (lf 1008906378532159542) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 7305739393590442262542) (lf 15906676933) (lf 15906676933)) (node (lf 3391851) (lf 140753059381352) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1153056760375722092) (lf 1597573)) (node (lf 6715398561535624495238) (lf 112160789856286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441922748) (lf 738675560435449868) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 9003083042754686468110) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 16913031292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 639048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 1130537656955863062) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 1153052356557783062) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 5829855753602429288464) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 7527046293573482151976) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1071957876786708536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 8560118002699601379364) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302683) (lf 10201137176) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 7896026214343152943150) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 193520556818524) (lf 738667307118886924) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440961) (lf 1098997068683182136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 140754333827084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542568) (lf 972885281584218132) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918813498284261508) (lf 1134996726899245086) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362444817) (lf 138552693194836) (lf 4362444817) (lf 4362444817)) (node (lf 8929188018558074372242) (lf 130849265942555) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1107976775717404704) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47830836371475) (lf 112159850332176) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 7822239234749645635624) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 118760544624710) (lf 778315) (lf 778315)) (node (lf 3383707) (lf 9003056033251550101540) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793625) (lf 6641584554839210524696) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056383) (lf 963865983540903982) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 8707754992490189996044) (lf 1990885) (lf 1990885)) (node (lf 3408207) (lf 1098997069488488516) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 15771984011) (lf 11677532206) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575395639430) (lf 1130534357884059662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 1153055654958497812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387271) (lf 918841537910636588) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 774706002158518302) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1130531060825522212) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 1044943972181000224) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145171) (lf 6715371526736136437776) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 8265105207707556298792) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 138004548747372) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 972885282792177702) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 7895990173451506008088) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 1008905279020580916) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 747675606019473422) (lf 7047258181) (lf 7047258181)) (node (lf 3490139) (lf 8781695123058330501190) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10268844165) (lf 589891) (lf 10268844165) (lf 10268844165)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480331) (lf 140747891441684) (lf 15906480331) (lf 15906480331)) (node (lf 7449731119) (lf 8560117995003019984918) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187983) (lf 819754099167117364) (lf 1187983) (lf 1187983)) (node (lf 134702591025317) (lf 7896026205547059920926) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 1071947981182058534) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711436585663037532) (lf 1108015258624950304) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1261025489527685140) (lf 864770298527350800) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362543129) (lf 864785691690139692) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 1153052357631524902) (lf 3326247) (lf 3326247))) (node (node (lf 8412526037914533249156) (lf 7896071238244798824472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 8265105215404137693238) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 8781532962685419290638) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 140753327816812) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 882790748511567884) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 8559964871516177481748) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 783715955963707422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362461229) (lf 16912449608) (lf 4362461229) (lf 4362461229)) (node (lf 15101173905) (lf 91269867290656) (lf 15101173905) (lf 15101173905)) (node (lf 8389566549) (lf 828752495148040224) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 6715299469142098378768) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 6715398561528040243240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 891820488761327684) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 18144022421519) (lf 117657945423896) (lf 18144022421519) (lf 18144022421519)) (node (lf 516147) (lf 864786791201767470) (lf 516147) (lf 516147)) (node (lf 193520556802080) (lf 140746883858444) (lf 193520556802080) (lf 193520556802080)) (node (lf 3178821) (lf 9003074058645175894072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 963877532305375248) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 100067101294636) (lf 12416524453) (lf 12416524453)) (node (lf 954875284410613892) (lf 1130494775464869902) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960235) (lf 1044953870738718740) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 878297596123529256) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 6346436652957855711262) (lf 532521) (lf 532521)) (node (lf 64327135043605) (lf 138005219033120) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 118759604289568) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546404981246148614) (lf 123154966773776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 864783492666884136) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1062958374113345606) (lf 1827037) (lf 1827037)) (node (lf 3260685) (lf 1153051257985663012) (lf 3260685) (lf 3260685))) (node (node (lf 35736342700049) (lf 7822176175558769311768) (lf 35736342700049) (lf 35736342700049)) (node (lf 1400987) (lf 8265105211006091182126) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 1098997065730392076) (lf 1990887) (lf 1990887)) (node (lf 3375445) (lf 8781713136357328388164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 11544059948) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 117659421818926) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 85222083526676) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1044917583901622294) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6420178585566483398790) (lf 963864889196724268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1130534359360454692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 127557845188640) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782145159) (lf 774698305577123856) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 783720898397323308) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 17181925592) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 1153030367398641702) (lf 3178785) (lf 3178785))) (node (node (lf 88255274378863047984037892) (lf 7084360455804573614104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 864791188845625398) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1107963581577822222) (lf 7852564549) (lf 7852564549)) (node (lf 3408225) (lf 1153051260267364422) (lf 3408225) (lf 3408225)))) (node (node (node (lf 756688309946728580) (lf 1335374) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 747682760361295894) (lf 15906480325) (lf 15906480325)) (node (lf 16040935598) (lf 972886381230080022) (lf 16040935598) (lf 16040935598))) (node (node (lf 10134659219) (lf 954870335466537012) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1130538757541249062) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 1108019656671526944) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462613) (lf 963849490866438160) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974313) (lf 918828887084433452) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 1108016360619688046) (lf 6510338079) (lf 6510338079)) (node (lf 3359031) (lf 7305793459875714990136) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 954846689524039704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 7896125303430559924288) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 1062968268845580302) (lf 7047274535) (lf 7047274535)) (node (lf 3408249) (lf 140753864687732) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 98967321215016) (lf 3825541159) (lf 3825541159)) (node (lf 1614019) (lf 138003205947404) (lf 1614019) (lf 1614019)) (node (lf 860261) (lf 1107966880112705556) (lf 860261) (lf 860261))) (node (node (lf 95117487743115) (lf 864780749256523806) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154452497) (lf 123158993305676) (lf 3154452497) (lf 3154452497)) (node (lf 1835152) (lf 138001863180320) (lf 1835152) (lf 1835152)) (node (lf 112434676543674628493180980) (lf 1062939679260966944) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087250813074) (lf 86871082516496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957927) (lf 7895990182247599030312) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374647448) (lf 1044942876092203076) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572064459407374) (lf 7084261376612771282968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 95662746697774) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 1153011673955860492) (lf 15101305049) (lf 15101305049)) (node (lf 3162439) (lf 9076897063737167347768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 756694357796782104) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 11543363628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 47834058006599) (lf 891797947900542990) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 8781695095570539806740) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 1134999476013858856) (lf 43433863553039) (lf 43433863553039)) (node (lf 3691421747) (lf 7527028273677414498334) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130494776941264932) (lf 134704470319301) (lf 134704470319301)) (node (lf 974935) (lf 1107986671322202144) (lf 974935) (lf 974935))) (node (node (lf 87421443301511) (lf 6641539514444890226704) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 963862685005971496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 1153056755543883812) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808763408) (lf 7084324427007554584600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548349) (lf 7822239241346715402292) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1153049057351761932) (lf 1925315) (lf 1925315)) (node (lf 3408215) (lf 1153056757691367492) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 7305649325995941199894) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 878300895061114926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 783713201413275678) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 135254426697760) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7896026202252887867526) (lf 783705505234534416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542185) (lf 7822230229749414133804) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 1098997067475222566) (lf 3195173) (lf 3195173))) (node (node (lf 95119098552453) (lf 819738700300075032) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 7896071254737473241142) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 9076536752677232869390) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 1062977069904658536) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92369178460294) (lf 14228676692) (lf 92369178460294) (lf 92369178460294)) (node (lf 91277957943849737030778894) (lf 12885491776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 1130511268676403222) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 1071975468637208598) (lf 909421) (lf 909421))) (node (node (lf 14161207443) (lf 100066497511478) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 963857187447881758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1130511270958104632) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 7305658340891777351716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393365) (lf 9298113855443775946768) (lf 12416393365) (lf 12416393365)) (node (lf 101717107875993) (lf 8265105209906579554348) (lf 101717107875993) (lf 101717107875993)) (node (lf 778319) (lf 1130538762775740532) (lf 778319) (lf 778319)) (node (lf 3277113) (lf 1153029269094957112) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120685952352403462) (lf 9298122867041077215256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575929) (lf 8265096213702441074752) (lf 4362575929) (lf 4362575929)) (node (lf 7986798663) (lf 140751985033230) (lf 7986798663) (lf 7986798663)) (node (lf 3539321) (lf 9076870068527682142312) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 1153052362329145452) (lf 1138821)) (node (lf 100617059360903) (lf 100066161770526) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 698139315498287116) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 8781713106670514438158) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 123158187999296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104501263) (lf 1044920335768289302) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662547) (lf 1153049058022850582) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 963877535526600768) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508531) (lf 6715389554328785485864) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191327264458147414166) (lf 1130531062167699512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 1153012775078117412) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 864792845495992488) (lf 819750794525327406) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 972855594232954892) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1044953873154637880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 2483134469) (lf 2483134469)) (node (lf 7046897705) (lf 11274928168) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 1130534357749841932) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249700) (lf 8707691946493453205524) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552868493) (lf 954870333990141982) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362444841) (lf 16912449614) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 127553751547936) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 1044926379994693664) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650343447) (lf 100065222246416) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 9297969753449839362088) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1130538759554515012) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 1108004266595762212) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 8264852997332330070040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 7822338317239982850094) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 972885281047347212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 1044953873959944260) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 89620398850072) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 117661100425350) (lf 1130531059349127182) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315497005) (lf 1153051256911921172) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 819749701120606252) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 6420241643651337650206) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 118758262923300) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 1107993268392067104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 9297870661063897497616) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 1134999473396236328) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 127557845606504) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 9002839861568947552294) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 7084333434206809341976) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 98961281581108) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 9076897039547911536652) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 1108004268877463622) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268844167) (lf 12886237248) (lf 10268844167) (lf 10268844167)) (node (lf 1062952877763674276) (lf 117659824472116) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 1130531059751780372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909391) (lf 1153012774138593302) (lf 909391) (lf 909391))) (node (node (lf 2214731789) (lf 954870335063883822) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 810734799580200990) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 1044926383417786406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056435) (lf 140753058463776) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 7084369458605781860368) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 7896026213243641315372) (lf 3825639449) (lf 3825639449)) (node (lf 14832804045) (lf 140754334580840) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 9076861025044543668262) (lf 3227943) (lf 3227943))) (node (node (lf 6641602578041397330052) (lf 7527136356769936703512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 1135007169977581622) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 972878684111699982) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 1071986468182671468) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 9076897093423981297774) (lf 1138823)) (node (lf 8486285992611741450374) (lf 10603839518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 747682759690207244) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 9076870019049658892302) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 756694358199435294) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 14227767368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920480632667160590) (lf 140747891458070) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16309182643) (lf 1153055655092715542) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 6198790635077291409424) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 774711500119310376) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 8707691955289546227748) (lf 17249042656) (lf 17249042656))) (node (node (lf 1269907) (lf 112160387203096) (lf 1269907) (lf 1269907)) (node (lf 864792845361676440) (lf 8264961095818015064110) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348640) (lf 118756651302924) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 1108004267937939512) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 12416524455) (lf 138549740404776) (lf 12416524455) (lf 12416524455)) (node (lf 125908377247941) (lf 85221680873486) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249640) (lf 1153029266679037972) (lf 15638249640) (lf 15638249640))) (node (node (lf 7527046280383705464964) (lf 774711505823563816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532525) (lf 123159664394326) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 130852286480416) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 140748628738080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 9664315408) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 778267) (lf 138003206422598) (lf 778267) (lf 778267)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749201) (lf 6715371531134182948888) (lf 35736342749201) (lf 35736342749201)) (node (lf 1466539) (lf 1008901980485697582) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1153030365653811212) (lf 1876163) (lf 1876163)) (node (lf 3440975) (lf 1108004268743245892) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1130538755930636302) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 1153056754470141972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938927759) (lf 94568939372588) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 7527046288075924013086) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1062939682415673380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 1062958370958917664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 7084306408210998558736) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 7084333445201925619756) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 138004682965102) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 8560172046994641551398) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 8264925054926368129048) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 8265096207105371308084) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 118756785520654) (lf 7047258149) (lf 7047258149)) (node (lf 3539291) (lf 1153049061244076102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11342585989) (lf 1597512) (lf 11342585989) (lf 11342585989)) (node (lf 1062952877763625100) (lf 12214403126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980237) (lf 140754333892628) (lf 13758980237) (lf 13758980237)) (node (lf 16040935654) (lf 1153022669743390742) (lf 16040935654) (lf 16040935654))) (node (node (lf 1187981) (lf 878301994975412276) (lf 1187981) (lf 1187981)) (node (lf 134702591025301) (lf 864777994706092062) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1130534359494672422) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037500) (lf 140753326932000) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10330428900450345598996) (lf 8265006115321614434320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825541145) (lf 7822284272944942678060) (lf 3825541145) (lf 3825541145)) (node (lf 6510338135) (lf 140754334613612) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 9076897053841562697766) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 8265006119719660945432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 105558351347776) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 972886380693209102) (lf 1892455) (lf 1892455)) (node (lf 3277173) (lf 1108016364713328750) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 138549069316126) (lf 2751782949) (lf 2751782949)) (node (lf 581699) (lf 891797947766325260) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 828743699054985236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 878297595452440606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 13690847308) (lf 3154485265) (lf 3154485265)) (node (lf 1835212) (lf 137999849668640) (lf 1835212) (lf 1835212)) (node (lf 8389566517) (lf 891802890870751264) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 7084234350616960499728) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 7084333443002902364200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493337) (lf 1130512371275055172) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248813248) (lf 972885282657959972) (lf 17248813248) (lf 17248813248))) (node (node (lf 34636831121423) (lf 123155503644696) (lf 34636831121423) (lf 34636831121423)) (node (lf 516123) (lf 7822284274044454305838) (lf 516123) (lf 516123)) (node (lf 15101321433) (lf 7231862344203410636812) (lf 15101321433) (lf 15101321433)) (node (lf 3195205) (lf 9076861034940148318264) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 10200834072) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 105564659515436) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026932878448541828) (lf 828747553117241358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 1062968269248233492) (lf 15906726091) (lf 15906726091))) (node (node (lf 43431850270731) (lf 810740302842593320) (lf 43431850270731) (lf 43431850270731)) (node (lf 335889) (lf 6420223629252828135454) (lf 335889) (lf 335889)) (node (lf 12544308438262509879316) (lf 17181138976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041811574325428) (lf 1044936275599491104) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87421443301523) (lf 138548129792016) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322647) (lf 7822284270745919422504) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 9076870031144286797860) (lf 3293453) (lf 3293453))) (node (node (lf 53328528744465) (lf 8264898033328603856920) (lf 53328528744465) (lf 53328528744465)) (node (lf 2056363) (lf 9298122879135705120814) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 1108004264985149452) (lf 1892547) (lf 1892547)) (node (lf 3391829) (lf 9076861041537218084932) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 13087637548) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 123156980039726) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 747682760227078164) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1062931982679539734) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 711647915559436422) (lf 1008900885470511148) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93089501971846011145191444) (lf 9297933719155262193694) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 140754334023716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815033) (lf 129756868476960) (lf 7986815033) (lf 7986815033))) (node (node (lf 6715326495144419672198) (lf 6715398548333900709904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 7895990184446622285868) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 1062977065811017832) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 1044953871946678310) (lf 3211553) (lf 3211553))) (node (node (lf 88255274414891845003001860) (lf 8264952076524132401176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 140747018076174) (lf 7852564517) (lf 7852564517)) (node (lf 3440993) (lf 9076870049835984470086) (lf 3440993) (lf 3440993)))) (node (node (node (lf 83572548485252) (lf 639043) (lf 83572548485252) (lf 83572548485252)) (node (lf 7449468943) (lf 117659958689846) (lf 7449468943) (lf 7449468943)) (node (lf 13758931085) (lf 1130494776001740822) (lf 13758931085) (lf 13758931085)) (node (lf 16040902830) (lf 1153030366324899862) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013707411) (lf 963869287243235380) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 8265006123018195828766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 140748629696550) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 140753863868448) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416393367) (lf 1134986279256653840) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 94563235069996) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054863) (lf 1130538762373087342) (lf 6376054863) (lf 6376054863)) (node (lf 3408183) (lf 972885284000137272) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120685952419553314) (lf 963853888912998424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 954868679756595264) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 1071975468100337678) (lf 7986864231) (lf 7986864231)) (node (lf 3424633) (lf 140753998905462) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 100066832859176) (lf 7046766631) (lf 7046766631)) (node (lf 1630403) (lf 1044920335097200652) (lf 1630403) (lf 1630403)) (node (lf 860233) (lf 140747420729364) (lf 860233) (lf 860233))) (node (node (lf 112709673787531) (lf 878307491057238046) (lf 112709673787531) (lf 112709673787531)) (node (lf 385065) (lf 138552156323916) (lf 385065) (lf 385065)) (node (lf 1728595) (lf 108862053597216) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1071946878649925664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230218758660702340) (lf 92368640737296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 8264925063722461151272) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687640) (lf 1130531062973005892) (lf 123159866687640) (lf 123159866687640)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847))) (node (node (lf 855771350710796430) (lf 7526983234382605828120) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 954858784151896110) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 7305739392490930634764) (lf 17248821469) (lf 17248821469)) (node (lf 3211591) (lf 1153055657374416952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 774708756306296856) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1130512367651176462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 9003056024455457079316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863536647) (lf 783720904101576748) (lf 43433863536647) (lf 43433863536647)) (node (lf 7717969971) (lf 756691604051656734) (lf 7717969971) (lf 7717969971)) (node (lf 117112149942421) (lf 882795697320525860) (lf 117112149942421) (lf 117112149942421)) (node (lf 974903) (lf 140749836845088) (lf 974903) (lf 974903))) (node (node (lf 100615985504407) (lf 6715326490739862650896) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 1008898681950765096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (node (lf 3260687) (lf 7305739406784581795878) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884619280) (lf 7895981166252251250712) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4362575925) (lf 8264961099116549947444) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 8781713105571002810380) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 1044953874094161990) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 12080185396) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 1130512368053829652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 972867689532129302) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 783713201815928862) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 891803996086911014) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818168) (lf 17181638688) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 7896026205551489900678) (lf 9297942718657935556624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 7896017206044386557996) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369933) (lf 1099005862830047336) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 1108004266729979942) (lf 3227941) (lf 3227941))) (node (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 1153011674090078222) (lf 15638241477) (lf 15638241477)) (node (lf 3539297) (lf 1071984269159415912) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92369178460292) (lf 14362632278) (lf 92369178460292) (lf 92369178460292)) (node (lf 96218744414351) (lf 112163071557696) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 891797948437413910) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 1108004265656238102) (lf 909417) (lf 909417))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 1008893184392675358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 891813891691561016) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 972868789983297572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563877013) (lf 86871619387416) (lf 14563877013) (lf 14563877013)) (node (lf 106115288703145) (lf 810743595270570030) (lf 106115288703145) (lf 106115288703145)) (node (lf 6375989279) (lf 140753864188020) (lf 6375989279) (lf 6375989279)) (node (lf 3359035) (lf 972886383511781432) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362543137) (lf 9298113881832055013440) (lf 4362543137) (lf 4362543137)) (node (lf 7986798631) (lf 8707908115977032499214) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 1153052362060709992) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183c2e2497d81fa13bc2564965845e183c02b820e92c708d413248119022259434a896290231a5c34c897c8f6b204440987b4a22b004400b80d6a227090c14351118d2a2c8a3dcc7f90f71443e20e8037087144362e286e70d161542753c6030c511fde40486df0e4b1c943fb4429882a10a23cec7ff0f393a4e7498ea7042e3a6a749c225043e3a4a885ca03035a2612884c1c503a9441e53e8a0b03562632882c05500ed440e0ca8938a2030a1c33950ff878e1bba87ec6030c4d43ee37386870aa143e635486fca1ef03d408d40b383460fdc33a40b18162001c0594e0d87ea383287ac18907c6049c0cc50f383120f9c060819aa1e31a9434f85c4a1df1af438146498792192437944698fb61f743c741a3831a068a232c4650a4e11a2876c5550b1943ae27190e9a1261d32873c1b7036225fa37fc997036a2a1a208c56b0dfd048e37286fd0dfe1a142f185c4823b04740048122881f072401a85eb05da08d40f6407f88220e74207407d80fe001403e50e5808210d238fc4ab003e004428485070c22112238ec0030e3e1c72871c63b08b51136031844ca1c3164438490dfa0461f4a3a4c7f90e91113620f85030c221132116c5e1045a18aa86ec1cb064e08c410850db8b9e0752861c41f2185436619f85090582128c09044c9897a13242a850d78bba18a286ac2c90775434e7ab86d71ebd434607a815ca19f37ec6f986d71bcd1df63f3877c888f107c22350cd89461542865c24304c9312e6268c4b0aa143262f68043086d1e6e3e8879a8ebb20043ae50c78d0a1b3a223c4f7088d431630390baa18713dc22550c181ee0eea046c191011942fe04480d6a17b107c22350bb883e112285cc60d216f185414450b1883e42c2854c1dd00411cae3a985910e561f7a3a5d0a90e9542d6331828c8f6312343a7c7270e9d1d463a887b0a16718d433750b18c2a1122857c613042142b60e58212a15703d40ab50a990261f4a089c10d02260082853c2430519429620f844ca14742542c850a1883e1854226509f83961854109509d8946135a399c7f10e651eae40987aa8e831f9c3a0509b8d0a1ab23b9c72b0ee5426637286fe8f2f20043cb50978c2a08423ddc8130f751c9e39387b0a12b20143ea47c38fba1f0a849c7250f7d42463cd87d10ec1423e2b58480a11b0f34830506d831a064406b4655892a19545268977854a24aa33bc697078e1bc232ac59b092a19dc83689770ca9422e31a865aa1130d1c2034977a112101c1a38977203a0e141bc892b151a297c4c68a6f0afa06a41f286bf057a282c383818d0346205c0928b778e4a1de418b4655a0da1c3433b84950b42166c2b1865512ef24ac15b8a228cab4224203901d06f2195430c867f0d023b5c23689771db6415476e8ed916cb182c84086ca92ef178c35786e70d0e4204657855092d3182c33746558caa421c4b485e316f23b8433e8ee292d332a465386b70d5e129484085511dc611b433e8ee08cab19542d685b50c4e3b5232ac65512ee3b5431382030c0625a45adc243051125de36585b30c0a184c3058ee3051219f4121865b1dc125c630286268cab16a45bc86cb0caa25a64b482b112e11956121865503be099a4b8c97716b62ddc5b286970cce1afc807496992e225a433386bf1de142261e6892b056228e2843c5dd0d5e16d431350858b521b2a841c621144518c676a86d91d6918be31785a90c6142062da85bb0cdd2de62d485ab0cdd25de4bb82b116f141fe2be9034a0fb182c36547e99022204c3f4507b8c0618ba3f5c7270fd541e68118802a0ef15f43338702a0eb0f342035073870a101a838c381203541be1c98316a0db1254835d06514f941a61a29067875e0a42832c2b91255418e0e681cf0775417e82f8400a0c3090c135505fa02e1c2282ec6d51d69416e22b8550a0b30e8414450578dca0f5432b8700a0ab1b4c76a505380a601e400380d68e5b1cb43ba8316a0770f6481d503da07a1002828c3d10486076c827847b04cd413e0ed83d104c9413606981a4a09703f40d14771900e1dc2824c42108461542823c4a109c5411616f903ea0870b0481f504187862a5281fc24307a20eea81ec8050f1540ee15e83169c1b063409f81a297df17743134aef8bd210e23b1c75b0e531ffc3b14677892a1ca433b892a8fdb0304577467785721fb233ac6750b6619da577c66b1ba51fb63f68aef07de2fba3f6c19307e21fb25f7d03b12ea0a945ce4aef97de2bbc4bac0bb20511ca624a85a10b361ca44958975035e29f23c8c72b0f2125d62d084950b361ca449582b90fd925ce33486bf0e09250e333857d0d7e1c0a3f6caef07ee0a945c847518fda2062394c3d7075a0eac2b1870d07e20fb41f7903d12ee25c44a1896912b615fc333818901821c2440c881b0e4e1ca43d887510922124c0ce845108760494097855112ea143425484a30d9625cc2d4860b0d2a1ab470680db80a6036a81ec2a514991dbe3f6876ea0770a9456e50398cd240de2c08708a06b199c3845033831a0692818c4a309a520164038804a05f014c06b502d8f1240ae409874aa05315fc0c4866707d61c240cd9027903640963ee8750a047204c4085021873e0cf280fc527092140761bf901b8796101a80cc3d104cd405e40888130f1140562b885908b2b06242ba83dd0331164e2ca85230b25) (ReplayFast.packedGroup 6 0x17e48c3413580a204d2318c6311db51f9e20e91e28bfb01442fe47e580a246e23eec6d322311f6e0e290da8fa31b9487c47cf8af243ba0cdc189033507660e281d883af07140eb442d882a10b23e6c349207506760c4819c833306240cc41fd838e07f20fac1c703e9110620b844083f3071c0fc41f7838e07da3c9c3f72099110e20b84428ef71e4c3bd47538f261d4a3c0c7dd0f011f2e3ee87da8f671f743d947a98fba1ea2391c7d10e451e8e3e887a28e6f1f4439b4633900e18ca390c8070e410e6e403839a8f4f201c3d347c590261f123bac8130ee91d663f387588e632004398471b8ffe1c6a319c7e50c6514ce3e785328f8f1f2c29947c58f8a14ca3c0c7cd0a651c863e3853287371e041cd40038e42000a38dc71b00051c8e3918002a30b1bd42f19184a377012c8dd516f830645ba8c9c05123250d0e20f83428603107c1805165839245924b2c1cb12c91a46373869083ab174c0ea497d884625f2890c0512241438e21090e288231b9420850f38afe43ca872c41d21c947961f79074888f018c223422d8c1208b2080c18f0201083e0e5820e88b7108422d4595836616520f7c1c903dd07b60e481ec83d307240f441eb839207aa106c1cb041910d620e84348c7f1ba431f46fd8dca1bf237dc6e50df50b2e0e782ca895b108c25641e78392079a0d0c18d0341069e0c681a6833f06340cf47018dca1c0221bc41d086d10ce20e84328673018419c50dd80c2437284fc065213d432620e90c8a0af15ac82b51e388ee10da8f0c3af07520cf28efc6bf124d4776251850484df04dc010426984d20e8413742838a660e6c14187cca3b7184485d510381ca440a8ecc0170155475e02c91d58c1a42ea27ac41f09e9410e31a865885d31794174478387e6410a141c7dd0f0508461178057039625943078281050608428e9c24f01251e1e02b822f23391db63c3876ca3a314dc28251cf806643da108c211239b0c741dd51cb8c161b228e4c03722f543862b990e08f7f14cc3df84e2a15f001c06c433983960ce485742138396084c0cf519d8396467227ac61109e9466e3ea87b7900e1eda8c7c0652141462607c85508997462436444bf899612fa215c415085507ee0e381faa30f071c8dd827b231d451603081cb067245123fcc5e323351f260e391868f7f1efc3fc87c8a38f017c852519d8c2646728dfc6130d91468e31b85508fc705f48df45018a02468a2d3c76d0b4e1e1c3f150c380c6430a8b8c04d22e147162b384d2a387181c224c41f00b2112239cc7ff0e7104d618984dd026a464a8e0c17f237f00cc03d51958bbe13148ca477f90261dfc1cd51bd87a20bfa8ddc5f9091210fa8dcc309232546de0198076a36b1a1436550978396425a26cc17300f5135626a853709b110e620e8438a367031439e87a0a363181431451af828e1b228d6c3a1050d46ae1f6833b073e101a23fc6090466449a174c41d08fd0b8617482e1077517fe0e385fea187181c86151a98b6e16e401051a7863e0eea8d2c27101b117f620b83130bfa464c8c5d18b0f4511fe01e847f086d468e27d8550865f0cbc19a83ba8fc320043f085a6a343072c10851278bbe18b22ffc5ff224d467e31a865ca33b0ca410850d182ea43428cac41d232914362868658a3371a1437a86aca333092c1dd51978d0a1b228cac0410871464e0e3860103f5437630490dca32309c406e518f8f46462c0fc518d898a046a3a2c7970f3d04c60e3816906120884098874503f5462e3e8876aa31316ec33c44f389e613bc2a8518784ea07e28c2c65b0a1b16ec356450b8a1614fc286518380ca42c28c0c51322ff128c284517d8bd2130c8874aef883a2bba2fec5fd09ba11028bdc1790897015403d43438c220164225434186820e9c1a14133808e06540995173838e45ca8bcc1c704e607e406187f18ece1cf63f8873ca2ef00240028156a2eb00140ac51738bea01340fd4445883e11128b8c1c701e6059c18481fb026b04d43a2c7690fce1d128b7c23b00f90c0602f844885fb0c041cf82fca12f019484b516d8282161c28444f589ea11120afc5df0c4d056e0af801102b545ae77b8ea305aa387a8b4c1c90076079a8b3c36f06d6275235bce191d6a059c72946b181ea0462330c6b70b5a1ac232fc6610b56197a5ffc6970d322ffa8b2c5ed03dd458e19c832b047912fe25f8550a2c318d4338515f810602aa8aec6850d5d456e34285e90d5d06961d1839d0b0a0692109c3f507ee084a8acc3f30675455e2e18020a2a345446f3515581ea05628a9c5a90b5619c28a8cdf30db237e20eac1c5004e09740ea514f8d0a41f28a6c08301a9452e37287128da3420435946cd8d9a16d436851498cae1c3a825c18d209615428a3c1cb228b184c109514387de429a89dc3a904cd439e873913aa2830e841d4840c8f0b20741cd87930f0944fe18b913d902e1de63fc8778a277265c0d48a14a2731b2c36483390a0d44de19585068dff1bfc0dd81b7131544d689a81b5035e25fa89ac98b03522822899c083015944c60c880ac8d231294348512f8106035a896c2870ce944ae0e68245004144a680e83850231449e18581faa24b0fbc203512384e219ca890c601087f105c21f4ff39fe61b647c7511f8c1a19ba88ec41700a211023f7c7e70fdd446e16083baa2331b547c351178396)) (q (ReplayFast.packedGroup 6 0x4bc21e87b103394ace2d98626a5632054957c8050ced4ab63848751092118f6135808b0c7a116a955d13b080d4aa62ae86950de14a9e35f9012a54b41e437852a38dbe4a8639288168f531ea440d47818f02206a94fc7850e154a761f7840ca5370fbc14652998976154294bc6c30e0d4a5635f812b062d4a4e1f292918d7e1c1a944c58325114a3e06790daa51b145c2b085a2a5170e1403f52898a22168a943c0cf05194a163928808a50700d403d52818f86206a93fc611089149f63d4880ca4f717ac0f45279901249de39286e2a4eb37cc76a81951cf149ce22d8550a4e309941238658a4df134c2678041230d487e01f921ea4db178c357926b8b76196280dc3ed06e6406a934c4c70cc1499e01f81e6a4cb049435c833ea4c707fc143526186f218ba92fc063217949761f6837b0815496e2ec9252a2ab05cc8aa52599232244c060890ca49b178491ac03503d5488e30081f8a3e701748f9521f81f204628e4c5870345439602f91d48bab12d42ea47c78ab6124439387c689e317b4278500d8b0e40ca804c061064e46827fcc03f0bd60bd40f64feb807a10d27e9c5cf24a53ede1f690709f2f16ec2d586b289e3010c21c44eb89e213ac2a84f67898a4392799c5ed0fcd3bb62ef87e6899b010426647e7807a1f9a3e4c5fb0f913a2617581ec8baf0b442eb81d69c130b0419f4dc38c2a083a2e5c6090c5102566e182150b963fac04a8f97030603bc03e4dc38b9600c47f580951f2e060c7048fd300b2370a704c5cb00623fac04a8f97030638242f986011ff23d9c11d8e4580ae01ea704c5cb1fd602547cb8e091ff203bc8b74e098b9600c47f580951f2e060c744800f00ae014c7b38e0923261d943ae80ef00fa08d47998eed089e3edc23b8435015e13141278e4500561f6a776cfeb1d12015c7b380531c12464c3b587a3008a02547cb81830882136c90f851e9d13172c0188feb012a3e5c0c18dc381de01da2e5ceed042a02547cb822f1ece172c744804d04763fe42fa82351e66370c01382550fb61d6c39491fd1c12014c0fc82711fd6060c802c0ed215e01da776c5cb1d12370c7f580951f2e060c03e80df01da38247768081032a401402c80571fa63d9c3008801043e18bc7fc50059fd602547cb818300fa3bb40768e0901be172c7448dc30fc601ec722803502ca169479945cb9b863fac2e591c91f6e00a404a8f97030601f48bd80df006a3ccc91a82550bb2494c3af873301da382404080928b9702547cb8215046a08ec1178f331ff23d9c2e785f524a61d6c39491931c123fac076924d088e3f4a2e3c179220902562e390052012172c7b3821d012a488c317849d01be03bc07680691b863824862808100923f4c3f8c4890fe1171e80485cb1ece087404a92230c0618bc24e8627047203bc07685c71e66370c704925300921d8c8fe5009a43e3faa2e5d255012b3fac7fc86d9201245f47db85cb1fa6113c04a45cba4b2460c7b34095a01a3fac2d0809501da127204ace091ff240347f585a10db240248be8fb70b96127406f80ef1b8600a4040849708ba025421452599ff249648068feb0b421b64804917d1f6e172c11380ef01da370c704802923261d943cb861f0852117424b5259a01a3fac2d0849ca4af014c07480832439488e9118ff90be217cc80291d71fa5488e9118f6724ab08cc31752238c02488a929c02704aa4422928c02d059e075a927c035047245ea926c05100aa3fac0bc8077000e008c01a80311e66370c12a9109234b46943ad41fb809a0c240fd45cb9fd617342e58fb722fa4022925c5eb03d9492616083f3067d491e29a8508a48b0f448305243822a40c2920c13b020148fe10f8273163148f602a817700f548ee2f081ea8e6b0fbc80e45a5832a020412a8027008e071407980930e5e1cd439b87390e361d643b080c30b4a06f414d9108a4731d7c3998092a46f08ec03d5235844a085c1118ff91ece43747cb5233832a2472918d1a1041e07b43c181eaa45f17b40f6522d879a101c915c3a904d548a62f681eaa44f01540bb8074a44b00d40f35223a3863f4a910c03700f1487e2d0900ca43b180402891a58e5246940fc51f3850a183c8564e5fa3e6397a90dc37b080d46ee1f68408a367012c8dd82772365486616082f6a42f184c107521585921a42909c24b0b894846080802095fb065426e8afca41f1d6439f520d8b661962905c53f09a1482630192078bb618a2902c5650df50c7e18f815ca407183485252018ac213428ffc10f020117562ea842aa3fb09cc0fc51fb846601ea8fcc03723ef177c21b47f184e61fc28fac3f1033d47ce26e8f26a3e32eb40978b889df718148cb47418e823c3410f8efa8e8b1d1422051ef886e10d42f484d2a3db16140d044cd899a2bba8f5c0592179204e02c8812a3d3115c04651e7998633142a8506987e641a2391c7230ed502563cc87330129478e0d58990a327012413985f503f1462e8c59192a373176c313503b80961804139903b2241461e2f28436a2f3031489cc0950e621cea88ccb7921f943e684091caa1df0fd486dc5852065413630190b283870204012809503861d6439a47f1818a1fc40fc503b8f4a1db40fc4741844e087478040038e82000a409c6072149201e3099138826317d40984801809245e2109c18d0425132e30584ca8fff) (q (ReplayFast.packedGroup 6 0x10746908029076a061c1d5844f0b9a4ea43cd87a3085610a421f84410ab6117c25085770e421eb424880b504e60a1c42d53a980a218040c8818d0ed6464c8c8c1f9232231229d3c18f0322072c3078021274b16f433753a384aa08cc45853a1883e34d420e8d21089e232a460c18f0322230445f8020a73f095c60647d18ad20f4c3e8537d83764df29cec5e50bc6133a9cdc559207a1bca9ccc6e90c7615429cbc1cd03960a1a9cac1b912154e4e0a5815100410a3e17a828ea723092414646a78d421a9c2e2538f8ae64c8486f858ea71b0fd42c3815303454e2e2da85a90d654e261fa813f033d4e1e2c3814103414e162c3814103454e0e1fa814f033d1d2e3a58592a703151c2a08508a6ff1cac0cd537d836228229b7c63708b54d1e25084b6a63f0fac9a3428f8bd607ba145c28f07520a2a324c55725a6192258cc57b263d25de58c897726dd4dee3339012a6f307fc1a05377a1f612b29bac3f326e707fc8f0d1e105114bc638392a106c24bc29b8c6bd208d4dbe51c82af14f94db635e84a108a6156c3c08706a6af15949ab536b87de0a229b4c5590ced4d9e2558100a6c70fbc839535d806601e29a6c3cf0e1a49729a5c3cf21312d063108b40a5b70f3c386840ca58f16041f586c326952c669638a0b12ee2c6451c4be180ba083258cd35d17c24a2c58c4be78c423ffa58cd29d25aa4a7433a862f1ffe188414c8b1897c34d749a68be10e1a20544028be70c8a0f241558a23070a101c1d392da97cf2f9c14c8ba497cf486c5f39125068e0e149728b4097c34d8c1bd8581206a4a4c5f05365889a428419e5363a6ba449496a9036a6bf1ee4404535d873e0e741de83cf07964d741c28a950c8a297c34b83eb0b021bbc40190230e0e4a4c35c86bd14de2a440a3833ea06f0fac81b534da69a28e49af83cf26c31c3c03f534da69a28e23b9c7730dc54d369a6935f870a4d761558a22a69b44949a6503987ce40e216ec3c503a60d9416e535b8bce07aa9acc3ef20e14d5e3869098a6ab157c37953538d7e0af43c28706a6a303e49a1c68b09590b5e12882d6a58f282c4bb934314724b1c54a83cf0e1a4a749a6c29914994b1e9a192c7079219149a68815100a1bcc2af92dea69f408c9a6d03515194d2e09793498e164d1e813819ca16b02d485a53458bce07a29a1c98d035a2a4a963d2c713194a262b09288a68307fc144533f8c1619c299ecf0d267707a42f585e70e014ce62af8648a66f0e6412882d88ffb0e5416d446788a6119a3b9c7730ff91ee63dc84b6a66b081c8ac53338cc23fd2998c3df25f715e497d532f8d7a4cb61ef870692ef25dc505521b87da486a995d28109c54ca61bc8406a64f1f2c3fd532583b60b0c17b5323a0464c862b99292a20f1afc36f497792ee441c53e47b589421af425b87b50e0d4c7e1f592faa62f028c98b531da04640d62bf83eb20694c6e3048626a63319a43845317813a008298ac2a31499441e4bb9107035e24ac989c07325f94c462f28438840b081419d530f9006408c986c58125254a162ae86df250a1bc2985c7e90d054c260f88314a60f17a421b53058d7e1c1c95086dca607129c0805301840e033414352ff81de09aa97ec2b514454bee35e8706a5e7200c33b52ed8afe03040ce52e184ca41be2f381ec92ef25dc97692e123ca41bc52692f300e624aa97cc1db25ee1bd413352f783b60be2979c29f14454b86837837b14de41bc1c2834712ee4bcc97052f5879a4a72979c58107d6288c31086bf0e0e205c39286dd0d26415c24b52ef8946141a970c97720de4b841bd838114de4bbc54a52e1a5c22a52978c6990dbd4b8697083cd080e0fb453792ef8b024a4c40a88051526156433b8a5ea5c30f3420383ed14de2a541e68407074e16041f592930d7e205440b88050ef21c9497792e115261564547811505f60bdc34981db0de2288c1c9835903e60c52977c3cd080e0ea434a855d0dda190413381db0dbe0d6451152ed83622a4a975c2bd0d7e07cc18a8779102e4a4a5f1c6bd0d7e2f8a4bbc3cd20de25dc03f8385253a288c14f8a4ca5d3160c973c5150b4525de2c083eb20de25dc1bd92e70e121c1c33386bf17c14b9e386906f12ee0dec1c08385068e205c3928a9514de297c51186bf0d2e4b5a972c621102e1c94971c6bf0dc125de8f2858107d625dc96a870892ef25dc970d1e5149925de386897715294b76229849092ef205440283cd12ee101c1d392dd25bf125454552db8de61bbc2ae86930d2e4b6a96ec55f0c8619dc37686930d2a4b6e5478a5f25b3045417d52d78c421b7296ac6690cce2e72935c5ad24d541be837898ca5a720343e5858ca58b1afc9519292a0df058c0d692c5258e41bc88352d186b61afc949869525454a0e11a9282a59f029c135506fa0de125454952cd952a4b2e2ae8676a0df2a2c54992c90b020fac3848815102e206c4028779204a4b2c03f84070e1a0fb454a8a6f0abe190c093835b0d7e41bc37952cb87d60d1c965870d152a157c32186770de6297c1c9901b14de049c35f8316a59716041f5840d253a0fb45268a6f024e06740608a8ca593199c54652c7835224aa962c3cd220d4b0e2c28e0ca53f1b0c15e929ea5830f3c94e528f87ee4a3a95fc3eb0e0e4af6813819aa5771d4424552b98afa4ade22992aca56b19b438447b18afe) (ReplayFast.packedGroup 6 0x13dc0378498961725dc4d5cd191a8e113c69645a5831e06442d288e38b5e16c401045a5820a076427b83b5031e0e8c0c885a5004216f4471823927a1238e0c8818f0b4a00842de810511c61972473d3af10b5238e0c8818f0b4a008420f8187020a076427b83b507460eac132822b11ce238c68a8cdb13560a2469193ab04ea2c2c61c48e7876a0eac473841f1a62339c1da83ab0512356c9d58275188a2c2e24488e491c7107c1da83ab16160a249d593af11c6113c33f8d389617061c4d5c3b50756239e21f828722c1169608283b507460eac0e481cb04ca467c14493ab275e21620ecc5e5006e076227bc62f09ee07240e5919110a113de2d2854f076a0e8c2a2853d0a960634473803504ca330c5858a1927ae26ac60680e713fe247c076806d186225dc0ca844f18e6479c27b8cc69357239c1d183b5006a09946618a19006626ac12a8c0693572c2c66183a3076a239c01a82650b4a06346af8c15135601f44bb844f182e306c8ea90b702f230148818c08935716941da83ab031a03b40368c0512ee113c60b8c1b23aa13dc612828d181209dc0b289aa9617330c1d183b511ce00d413285a50c5e33ec6058c9b04aa2c2c61491d50cfe32ba67dc0351925330e47380350b4a18bc11293bd232242c466148e78b4a06440c7802110a616bc20f862f043e08941138187031a01ec9f08977198607b49ef844f19b6239c67d53df99be239c67f4cc3844a4f7c2278cc2a7c3061c6498c95193207b4473c377234122c66148c9a8b4b22c49ec85a4916318bc60f83b50746072400581cb04ca332c8c88255116116963178c1f020a0ed40c783a30322239c21f8c4527c2329c9f182651996169412a8c6510ae00cc01053e3876a063c1d581910bce00d40f6818700420a7c15a885b10d60a1c80d91a08b4b038c8c88ccb0c1e088c2d28d052012321a9f0c62f183e0ed40c783a30322214c010803504ca332c6afc2551431239e317810511ce10fc3178d5b076a0eac1468c4504ee18bc6ad8c1f076a0e8c9d58dc3041e31146988187091200d41328ccb04aa2d52473cd5b1a3a0ed40c783ab0a7a152c0c88ce7051209d450d9191043a179c01a81ed1a0a008420782eb1abe135c63284b511cd42468488428a7bf34741128cbea20300d488053d7a7ae30529edcc9304463262460d3db11814f762a785450a7a152c60b825523cd4f6e4a8806f16094f660c78191083a00dc01053d784aa32fa9eac21f10a54f4e0e48035004122c60c78191115e22c401053d184ca19729e7c25512a14f368d88508a7970e8c1d58406a79308dc31753c7a78e0a8c14c8952a78f4f1c4a8531da02a4c743e953c7855e2562959c5db256619729e2c7630f914f0e3b181f8851f00fc14753c1842a18a285bc3b5075606440c680dd0f8f42dc180445f8942117c3e353bf898610ca9dec18d12ee324a8d9c08101c612248d953bb8c1e19ba9dcc3ff14414ede30590b29fa708947e953b58c1a42ca891d12303f14ece31a9116a7630ca436551a98b6619728abc19512fd13de0c7818d09ee0562634c1e304c9224e0c781910b82455a20ac5e503b311d421b41c585aa21720c3c18f032246a2082c18707460ed41358893184600dc6908035273e4ecc9d88d35006a333c2ec81c5006631a420a80230102038c0258921012601b4397873713061c6c3b0810503b14ece8ea88931ad2431433f8d56a76310fc62453a781ce16960b285a498b725dc6554b5d8102038c04b48d18b421032449c3a3076a09ac0c3889316ba096c01b803311a24e9c62d8c9b01ce2484037806d1432260c10b8223044a059466d8cfb1a3a437463d48d18a7a153c01b848111a130a664f844f194d2d7601b803500664e7c3408c1f2762301c6068c15074614f41d8854b18520bfc26b8b5c82bf180c0af53b18bba43f25aec4b505aa2d729d3c037006a32fa9d1c32722ed4e862ba937e9127061c1d183b504d64e8433e939f006e30942a7853d0902224c69153a1806a061a468c25b1127118451d418787460ed4135818f0322061c44981c92202008446893a104b619f461253a1876a0eac6b4822b051233ac13a885a9127061c1d183b504d6063c1d58191274e224c14481cb00424e7c42b4893a73e063c0c888c12762224c6b48ccf04ea33ac0e580210b6e4e841078d57042a4e8a449c8c10322063406e818f03224ebc0e58021083a224a9d8c8c103220634612827701ba30129cfd3b1273e308a9d3c18707460ed4135854f031e0eac29e81910902107401081cb05124eac9d788c127624e9c61153b184aa096c66753afa75e09dc1398ceca75f153c2a2853d0a9630cc9d6c27518954eae0c8818d01b94e9e6078c05181a09cc12b88c0a203063c0c893aa830f061c9d3818f0322234412b825b181a0724010843f0b7a16dc1da83ab22014eae0f581c90b5e0082468c3a3076a09ac9d548cd87ba1002449c18d11a2233444980c11872118460253ab831e06449d4c85510ae00828c8d191044a087c65d51919996085c673443f81da41b20c3c18f0322308c0c380210392333c12a83a3076a09ac42a418787460ed413593a719d6308c3318191031a107420f8d211a6a00a43008051030e333c12a85d9042e442421f875a830f16bc0f581870472355a21fc72923fa46420c3c21519d6107c69a80510c02)))) (q (q (ReplayFast.packedGroup 6 0x31060328c4100ca176c0c386268ebf037c3af4c49836625fa620c005087e176c23d91b90b6619740518c3d88f6126261bc5d924a130ce4928107121530962e68428980b428c37949a588ea432203ac07500c9238e01d8c408c9f01043274737835a2a922e5c62512ed153e0a3818480eb309403a83b5075606344718c3d00a6015c143854f00ce172c63c8c3719b203940ca82731275172e61e854f00ce01d41d883ab11c6015c19d8053000a30941d184070e6e30cc0c681950b961d7e60784f68b9725041a8893e8a9f30f402c805700a630941d580750746101c6248c05134a1d7c2a785cb091233b41108d5a8a9f153c68249a5987a01642a2805318920eac1da8057050e01d41d888e3067608542a5818d240e181428789a518f230dc66c8cff020a34324d2c54511c630f402c854b042a481c302850f184a06344bb83ab00ea0e8c2038053180a015c4d28c33843a30ca624c3ab187a014c1da80572259269661e805900ae238c612818d0b961cdc21e819502d22692620c5e704c607aa61ec43f042a30a261cc43d10f12c2e43581b31111238e6128215031e064402a843f006230e4471919103964f64010841f089606340bc8b0a91c7015421f803111c6061c9e04c25984a325402b8075042a10fc61c93da984b01d410e8c988e6f087463a45cb843a337a2a7c227043e336203ac2150a8a152c0c68075030605dc2a78737039646749ec85090b9642844d589771945303e23d91308b97176c2e5473780ea05dc0c182150a8a152c39b8c0f0bb64f344094c0f8a9e1cdc20f8c0f2321232e074843e8e6f153c03a82150e6e232c0368187240d232e61280788e6f01d439b8183031a25dc0ec89aa8a9f01d40bb8183042a0634029805700b2019c2a78737119625da2a7c5450a96141c1da83ab076206342ed920923620a441a28c830a9e32546798c3319be33b4576c48915f9153e69685450a9e14f42a5818d187a35d46578c4b062613740ca8aec987b0634620810584f612248f88ade80eb0854082807500ae015463a821f0c5e321a03ac215087e00c407780749873098c8804105820a30c60028c25806210fa611d1351215238e0c7819111c5041610a810501de10fc02b8c250bce07b41758c22984b0854317919098470414077843f00b2015c07681d90a7a152c2f3840f09ae308c6128c57043e4f246324c25824a08542a2854b031a147428791b10a421cdc2d0816522ae3142611c3ab076a0a1c6718c611882328c13981651309041610a807c80cb0194082805318910416032810500aa322a082c1051a42308c0c68c39184a01a40324c25816a309467581051a42019400283b507460eac0c68c31187a03bc143826b195609cc9148195273e2b1a61ec18d187348cc6554c31820a3484611c0df1862308c0708caa984b015c0324105831a316c0328005076a0e8c029805700b201546248ceb1a6a322c300844f1aae352c0828239247609ac11c8cab031a03bc8b78d09043a440a082cc8b19d60ed41d18191020a308c0778267015504166678cab032a02040708217100101960328104982b17a49df406581de00c46128d57187234d48ea8d690be2107c6188d210b9a063c0c88187015601940108301049e33ac0e48c49199e012413d802f0436305261ccc251aae063462d844f1a4230c60188477226130966128105185303bc0188078984b0ed41d18191047210fc13380ef006202aa032c18f0322072c0328020982b4f0c8844c0f831e06449e94c0d85d6134a605c187217530160c68a8123c6283a482c5810335239e06f80da91a340b420048cb83b2016403e8183135523060ec80591872113c61e489390ce20e40dc88848fe301946e1475f988a087c6194737994e087c64a464f831e46322d2c581261a409c87a4109867608741848b148007000c08444f789ee10fc07380e500a6301227bc43f1816038c0298c2e887f04140ec84f7076a0e8c1d585a5087e09940ef81dd0c9e072411581871126171439b810503b213dc1d183b5087e09940ee818703be072444985a50c9e171420f823504720eac20388c10572241221fc10503b213dc0c783ab032210fc0e485e7006a08ac11c81ef0042107c3af901d0fe2230660380e711611fc648282ad11951d7e0c383b507561cde41180ed050e4584473443f8b4a04140ec84f707460eac0c68c0d0ebe25dc073843f0e6e09543f888c100e2247448581ad035624d449488d1198d23060c6897704aa04140c390bb27ba113c8dc8cca8fe3095410a80ed00de30c40c390bb01024f74227804b199608cc8268cbb19a618043f84737831e0644490806f275110fe073845d020a076427b8cbf27ae10fc0138215076a0eac61c8b5d0e6e1d847e98d1d04660a1c66d827311811d7e08281d9193604140ec84f7042a1694606845d0052324c12a925b0ebe1ccc5ae8c0e982700bc2ec909124b5303e21f8c2e981b302c0c68977181e4eac6028c1301ca3032609c18d12ee303c9d58c05020a076427b83a3075601bc0c39161217630946038c1704ee08ec2448c13080e0ffc5ca4c0f820a076427b83b5075630541468289216e303a60ac10503b213dc1da83ab087e47541438c0f8466301a606c3a307564eac602892304ee09cc6128c0f12ca302620393c6980f305460f844f182d169608285a503b2) (ReplayFast.packedGroup 6 0x16d4314518da31a2a1aa1ec3cb224950ee34a9278a873149427154378bc2177417e543599960bf2a19c2890516092481754318cc602d4145542f8c261b3aa16c1cd03960a2295ed03707d6160495e542b85ee503c0f5542980a644baa13c65b09015096361870aa3331ba48cc54238b66196aa10d0232842198c81b542187c606248159023120a0c4405a877f047e0a326ddd4010515053e0a7814900413696a0f8061050d0c461f2858119320c440cc4da39b46369436c8dba9b471b543698da2a1431b9c850541f851a0a1ca0ec60f234143362b390cca837001406c54198d0a4214356541789460ba426b5415a502137aa09c4ab0aa105be3a6874902dd504635c86daa46716041f5902b204648caa07c2f70bd60bea102c3f5040934b61608d2ca2070be42f39102a81b08f402b90aca81700cc08d47759036409463c440b88160be213cc3e120461dd413c877ea813161c0d354078b0e054c0d354058c221b2aa01c6c1094204bc27154018c261b2a9ffc3f120e14f5e9eb833ea7fb4fa490b833ea7f714d426853f98a9214ec26853f78e2e1f4263fc57b18fd4fd638b9098a7e715f4956533580a6015c143414382864cd2172c3af05ca099a9f3c6e507a2352c133853d05da1c024b9c3e112e50b7e1e882df27cd4e962db93a4a7e30f440f193c088170e9c205523f8d72049491f53c98c0a4f2436553ef8d7e3e829f6c6bd19f548ee1f58581247640da9f5c6bd17d94ea61f593a8a7d30b0419d53e784be0eea9f2c1a300b640ca9f1c70f08194f8635682f8a7bf01540ab53dd875e09929edc03100ed4f5e309805d041d4f4e30286caa7a3409440d8c98a79b15ec1f58c8b025e48ea9e4c5ad0c510b8e17183baa1230f9c84853c380aa05729e0c03104c94ea6121828716b602d433193a912094efe14682870c1e4ef602b91a0a75f08f402b9146a75700cc17e50918cd242449d4d027206d08160a78204a73f15e4682503f87ee40fa9cdc127062d4e562c090f4a6af0f641a98400a6ab04ac3618318a66f05440d0531b87861bc298cd14b19714c1635c8c98a5f319a433a8ef284f309e438252f78282061295fc1db04d14ad61bb854ea52f0f4c97c5285a092048a932c57d2569013602693c2a4c705ec0d14d359a6a2072928d1830a15493684b850aa47f326491dd027033148ce64c9265033148a629b85470901488e0e79100a3fb0f7c8fe50b5a06e42d44825213874e0bda904c6e9048e0eea848c581212147f6401880f061b0c3469a426f827a09ba8f8c05300f1123621e848ca3c7076c11e51b1830a015403c4279873209e418a519d831e0b0c81f512d81a644b28c9c6952509464634986f0a31b0db41aa89e0a2cb4e4c0d1515788ae35d28aac3af07420ed485b5131875e0e8417c512d81a20082891c10b0041412e0d1904b02b9440e17c82fb007e07aa880c2c3004143ae47182fea1630a24858828ca16f418c90983baa16301748d050a1858a0eea848c0b9033541162d685a90d9d3fce1dd9063048e17126a5c3d11a95370e46890f49aeb068c819805b01b135a600b815c9abf015c1064d5b84860f44032904504c9355e65b87829a97099c69cc2df0775129625284ce9a6b1e442004d318af6066a696c3f50775348e097857b0331348632193549a3b092462d4d198486099a3d8c3e30f6134561f29304838703840e14d0d87864e6a684c3c5266d04c602681309a0b0fa498c4c078352301a67fc1bb272933ee2c092be99e70f4497b431f81f60c7a676c04923f932662c08c9899170f946454ceb80b230a2673c0512445175601685d499c701548aa4cdf843e464a66dc3f121b533667f986d30dae3e323c9c18d0f2511f62f3847c99a7010c9144ccf879e4d5a665c2392499331e0219164997f0fac8159023197d330e1f89384997f160464c81990d7204942844cbb8aae1642657c5850a2e168a655d0c905d2099264cc3eb0e0d32561e981150d520bea649c1ff22b1322e2bc9296861b1604815902303320c343834c878c2213ec8524c838ae6163a60dcc1d1836154263fd0eb033131ee1d4839d04cd000e0408025000531e62bd8129033131d60dc859298e715d42c890e10fa6198c8159143016a066a632c58f21be1c1a62dc3f324c5315e09f83f506753116819897698830f0c95444118cae104223ec03b04c607ba238c47108fa154218dc5e327650c6618d8395063130c62f3826103d530be01b807a983f00bc2ec842a982f015407a817302b914362f1850c981f1bd4605c5a10e1d301e0d68934918312d416a8b228ebf065455b406580ca01646188c0a89ef029c32c407580ee01e40c1823c80cb30c460f84f700ea01941da83ab03b2303c3af843f00ae014c14388c100aa015c6038cdf182e327c63f85f518812306029818d118225dc6174c0780aa015c60388b1192a48fc139806912b5301e2f9818d12ee113c6038cdb188231ea60fc4f700ea01946988c31181e1d7c653843f183e015c029805519ce31146438601188302040ca88008fff01443ff4c098c020144394912289ef01942ed931b00ca176c87e8075076a0eac1448c4100a64ebc62d8c0918ae13dc1da83a312a2252c630c23904c9302627b83a30756093c31780690476302262dc065188200146074c5780d218ba607c0ef181d312e01785d92211)) (q (ReplayFast.packedGroup 6 0xb143484d2d831a34b2ab0c6cb0a09557e21185c10b6e1b2c287555d839a099aaadc5570aaa2e9aaacc64100c949062559240aaaf555c51b82a11461555e1569555852e292a0d8c1b1123d554e0a393e8aaa3177c21c554f86fe1c4aaa6ce6b1f1e0c4c7a0554b8d8239faaa4c5570aaa2a62603d0e7180e162c873891c980f301c48555478d7e29da172c3d105c906c60d889feaa8b0b0c0b0554387a61a9c3804c658ae63192aa0d28109c154fe95086e2aa7b029401051ff858647faa8ac5e7246949061619240a533432494c46a385d65452348c6a30d214a6626882f5099d130626092989fe70f447f9553b944206cc4ff55398366212aa9bc5590aaa2ab2a9aca7f03662832624cc492a6a2824624c1b9189154d60d6898a8bcb179421951238066448c03d551d80660bfaa8bd51706d60d5455c5513aa2654725bac46116e954ce21f8550aa630f041e18a44aa5f05f40bb9210aa5b016401a8078aa5715d439581989a7300d48f842e785ce34e2a94c9af06aa26c267fc58b19fe1bfc4945527875e0e8417f55258b6a12b2a91c2c30216040202ec05b00ba4fa2a84d37d125206cc48e5507aa12541aa8ad0c905da1352880d06322020eea8f1c38323c53aae13b82731d55541ea9195072a2a2c22a91cb4f162e0aa44ac550f84ee09cc7ad5509aa1e5422a90c5b50b521ab29f0c1c9039e4f82a8fd5212a3e0a841598ab6aa4324ec4a0829b1271547e56d829d15754f862e185b127c1547655d8adb05262b2a81ecc41078640f2a8dc21f19cd54661f393a0aa2f2aec1ac8ae8aa2b0a4c14b894eaa27544c55b82951569544e14d82a7158d54462ba83dd26fd5426a848951054e252aa87c2ad05420acc582550d86aa2452a85c35b12cd35a60078d68aa130a5414d8948aa0f0a741498952a16b408c815824307e642d2a82c57b025e0672a1cd4390ced4bae14f82ab16b10d2e1a592eaaa074e6c15e94dd0eed540668290791a4144f618b913d12e553fe83c86f2a9fb0af4a6e4c0387760c741434bd38bd61aba5e7cbcf18062f4a5e7c697179d53ee1bc837f059553ce02d8158a8af515c5988b2506922cea4f7c32b07110cc619894f293af27bc4eb8bc2a9f300c4899541b800e506aa7bc007000a035aa7ac62704793c3631083651e1953ce07d868d059553c62be80bd29ad4bce0c48a1484f309e4979521da43a1d6aa3ec13928f953be54381af14294ade2be8667256d53b69cf86bd29d71884a74d2a10dc1539e34b8d14a8f30904a3c54e586f601faa71c12f28ed529e1a583e925d545962c39164a84b0f94a1254698c063a4a9a2d4a7132d1d3e3a792dca4f7161c8bf516987e651a2663d27b268a45a4663926728812f3e34a8bcea9c3059c74554d98c8a53624ebc3fb13ad169e0e385a703ed14be1e186f284f30f1c81182790a5e4a4a057c0af27b5537e255810107661542886c6112219455e2a09156a68f041c9a35395a72a1d34a6dc77929b5537612083c50735536e35f939aa9b31a5c377539b857a0d349cd54d78cda4b723bac3eb0eea4bea30bc6750c2d53564028d20a0d302d4834523f87e607fc1f58581192648fc19e54d396f2410a208c3d50821275e4f7836d13ad02a60ee80a8a9a3198ca5e54cf87aa0eeaa66c2650c6a532e2f38658a993005c00880d8a98f148c95754c5869a0c5a601c699180502a60548264a9871a3c25582caa9830f5432b945520ad52fe0ff83f3275152f60ff83f316b5417e1ef905ea9770f94a1286c3025644faa5cc0df093952de9c286cca96b0fdc2dc85bf0cde50b2a59c5b90b7e19baa58d02b204642d2a57c6630e0552b638792f4a9570efca49532987da4ca2a12c57928494ab62938523255909e615e8278a953144c26954a7820e2aaaa52c3c71a41528e0e481cb0479528633a8f9aa93f07740548268a93b19a43338baea0e70fc4839549b825651daa4cc2c7067d525e1f89495879a103213cc6bf04f1524e1ef947ea9231e24a47d02325f533ee35f8cfa8e47105c39149ef86c20d9c4f75069824a1ae4331906899f70f941a782bd0312160464c8cfb26a6205c05a823f0ef24c24143440987da0de4204548d8c0e171216cc69305b112463358490a9170e7c19f5489a0463412a03c3f5280d521e342938b0d9552160ff90688e4701443918ce6a3c30fcc0ff8379290a409440d8c99206e1ae433191e0a90b0de41f58581120a066405a81252903520462d548385120df4a40c3af192551fe1b08400a8fb0b1c649547b86f201faa3cc3e10cd215e494f547787ca1b0c89f8c8aa7af4e2409f93d718ad51d6132946b8bce51aaa39c207050d51c61968286a8df0b1c1dd546d8bc207b2a35c03503d951a6815902324660ebc85a42d983a20b62a33d07925f551962ee86290b6a1abaa31c5e104d151861ec8400a16b0fac85a545f80660462691c3e31a4551762d486aea8b703ec165522f808648baa2cc5dd0d5d515ea2b8bbf06ba2f7aa2bc34b06a22f0aa2ac26b04ce514e01d924aa8a300ec01c82f6a89f0fdc20353eb8d7e4faaa26c3df20fd512e002811aa2070f4c8818700a8930bec01f82f8a88f0a34144805d225d02be0078005015d51162c083eb0331510e1e986a90ad21c02482c3eb120951062b384810a8e135aa15d42b006a0bdaa1dc62128764aa2a1fc5dd0d5a) (q (ReplayFast.packedGroup 6 0x1db40fe53bb876e15341d9854901da03bc0468021224604048bd8d48981707242f08c0aa67f0654654531fa3060d128a5c3a5075a1684203914aa37f1ba49dd518d8dce46fa678c6d319e1462e37394049e67113c2ea441580860edc1d2841497a71b9c37282ed17a51056799841504d5349e37386c90d96136c1818d26a2e3160498f4d3d8d7a349e8c5911c9a4b13e43644c0b8dd21b9c20f948c8fff1b9460587fe8987130c3564c8d8dd2447a635c6bd1719317e18984dd231931761d283ad0dca101c3884c1d8dce4f4a2ffc215045608d42ff933f183a349c93f8c5d07660eb419d85430a92141c3664c5d806a0e941d984f518ba17b4278917d098a0bec0f784f518ba13148be95d907660eb419d83b7074a1b3426d8c5f2b9e1904ae84c5f8db233c4635917119193176aec83b3075a0cec62f844f18fa337467e86e70dca1b6436586cd1a4a16a426d86ad22e2131c62e4c5fabb20ecc1d6833b0dce1b946808ce119021b3426d917118be1b643658d3d0b52575626386ac8fdf1fbc3b4518d84ea2e32855c51523d5349e11a8d27267d35866248997142a06ac5434d27874a0eb420386e50e22343e68986d71b09307660e8447046a307422695d5267d30761db822b075a00d411a85ff267e30746938d0f0a8615246b085050c160a2436385ed086e107402a854d074a07240ec87e7080e09ac0f78ca5215601dc92081410042036c04650ab8dca01ccaf084950e2231248c68d129ac300d460e8d2709e2171c26295de9a4f01541d283ad076657740bc85c709f2578419e84072156349c2278d0119c234fc62f8d611941349e1d283ad080e0ecc19e8d2719ba33f462e8c9d1ac30c2c6b04c1d806a0eb41d98c1d067a57540bc85c702b657862a183ad01da40caaefc035076e0e941d985ed086e45f417d81ef014e576e0ec826aabab57546814c1dabb6577460e8d0eabbb34bc2278d1a983b16a43058d2f076e0eb414483a5089e33946818d4f1a3609d40ec87e71a9a101c652826b183a0ffc12d8b4eabb71b9c36481790c16147c2d0951aabaf125421b55d18fce09aaa8dc67f1af54cfe11a8239074a0eb420386e50e22359a6bec61106012e1e33f8cee92d31a4c32086ec8fff1b5c68145ff846a08ac11c8215075a0ecc4b48d0719d22e1c69980510ffe1ae42fe830b0bfe0cf46a48c890ed605e43d1911d09b6305c6338d07074a0eb42038ca91ac30ffc0b589d88fff08e41158215046a25a46748b871a6618040288d631ac207e43b587a3223a136c3ff860b1af91ffe67483b7075a0a246ae87ff188e014c07680d90106308468383a5075a101c65480e707fe25626bec6e70d9135b62d486c89ac308e46b1822b19d21ba41388275267e3572687c6e90dce072420e85ed0b892e1e11c8b871ac613d46a44b87847208ac11a841f1a0e1ba437383ad0766072435c833d170e17142f586d51ac12e1e674830b076e0eb430682891aba09d45c3496992d2342e3748d0b0cfe447c6874d0b883e1ba42a686e70772150c29d81c91a1644342e2860d0cfe1b5c6bb4d6b8cfe35aa685c5e70bd61a0436c8d6c92d31ba4ae8867504e2342c6be89692bad35f636c86811afa34dc69e8d2f181e350a6bed51b0ed61e8c88e84db0db21a0436b90f9012a354c6c28c0f1af9342e37486e50d022de46898d0b0e1e195432c55d98be617d467055d78dae33d2aeac6d71aa5574e33f8d3aaba319fc68786810db235ac6b88d4f181e35eaae7c1d91a1535360ec8d4cab9b180410b8ced0ec6312a9cec3cf2739572e02b822f00f146968d28c4aa213095c88455c99b56113c6d355c7801e116a6cdc2571b35571602b8035045601e2ae1c59d09d557062f49030ab7f190c6025471875e51c2acdc3df0ab2566aadec555190556ee33490e0ab730f243228c04a6ff15d42ac937eab6f068c4bb546186aa5182adac58507e2068aa29c2ed28a5136602a803309b156ce1d883ab067556c606f84988ecf33b45ae87330ecd000e0798002ab5f014c03b511d8c024472ad6c66713f156ae2a38539099d56a62c192eeab4f159c26755a580ae083aa25c0112895568e053826888170f2c205516587e24592ad0c12707c654aa9cec70d0df940c62b085112061468e9ce86590dd2468aacfc2bd293556761c09360ab370f0c6418c650faa1f7c402879126361b5420052d985820ddc96c55998fee4c6aacbc3cd2435565620084690b25564e2c5849c8ff70d9c49247c38f861feaac8c58b0e2d563e2c984692925563686f8592ab1719443528700a8ff0efca3f55898b16561e38b8410ab0b188475b478584821e14682535f8ade163a34dd2cb0d364d7a0cec3eb0339560e35e84e6ab030fa463254038af6500a63cc1ab18f154161f19504a8fb0df4a3e526587d24992657c561195d55fe1da80650c820e8c1354c7387d631ca3dac5790f694a7e1f2929ea6a70f949a94c058ab230129b2c06326c94bc61ef92f0aafb213c0d6883aaaf703f4282557993fe06b44c05577aa1e378413a8df6aaeb0f2437855738b162c2aa9cd53910cd55c63648340a483042c9204b0b9616213aab7c5571449546605c951898f30f7463c556d801e0014055556b87a61c02ab4c5732659559e1d3839d05f1559607c811aaabb0724aae556387be4382603c58b180d47fe25391fe8d23) (ReplayFast.packedGroup 6 0x369c0768deb23663eac04085f3006a037c6f58ec112ee064c4008f4d0c1e015c9de807b027e084a44fc4a327f64bba403c17727851ffe2c285a28f8b1aa496c4799879219142ac86f28e674b0ca5b442d8e661e6421647a589a24c1c269479f9daa089c75a477daa7628b23b6c07f080e1d661e7870e8e7f058c6f980811daa49d473c804701861cfc3ac81be8ed3188430f8b3e8bff00bc21544158aca4e72027c5ff082a013a1dcc6550b450a466878d6684f72cac8e24109830601ea027c04f07721904148827b1a6619f4084427b8bfe17846058ccb1d4e1df413d8d3a852319fc1488109821217fc2a183ad2a5a475c0768c4519610a460278d2f021217fc2a183ad189a56dc650427b806a198c08485ff076e150c1d695c523e201e46708c3f0522015413d8b9d12b6069c05d8adc8773013c1dc8d171a6e17fca8a824f11c6306401491231a6604243b4845d184a1e643998b5d187e03b469c43b98bfe072420f8c0b077235642f3803500b254b49dd81ec87731ba488f841f0dd215341dc85430a7607246b5867f0bce44346858d7717a635c23b4c6e90dca532a3a2c057244e0c9c07685d5a83e357a027c04f0baa227c3a286d91a051d1644f85d5009e1da43a2448389061f123b4c04f22951d1636c8d128bab1da408485ff0a860eb43af8c4d2b6e32e2027c80717a6013c3af8d80809f201c3ff804f0ebe36120fec6e70c264ec2027c8072246042437486e7187625342f9879f0d921b2c26d84f906060ca4027805103fa447433887a504e21db2027ccdd18b231dc2ea804f0e891e7e403875f0c2633e4305880717a60424891875f187625340fe83030d9a136c3cf911c83fb201c5e9875f189e07f23cfcc0d0f3d313e606876483fb014440385f30ebe313c0fe4c0d8f2e3032627c6691af5253668f8c670baa1e54394879d189e17bc309860b19d23574028911d2242136c4a686cc989f1b9c36486cb09b60ca488e8ce8987717fc59582eb0302499c2f3877d00f9201e3ff9123087604242ff86e70a8615246a48d1b1aa617cc5e98d51100e318c59585a90d9244dc365480788761b9c2a48543100e339402885d50f2a1ca43ce9121223a136c87c86cd1a9e2536181866d03f91da66a885eb0ed11ffe44f8c3b0ffe1b4c3af894c8fff1ffc44f4c4d806a45ea61dd1231ace1ae43f28bd31a1d30366c08d2b1e6631ba595c03f1d1125365e98d50913f448c6a4875f1acd1ffe35c87ff1a1d1f966b386d31b011da62ff86e70dca3fe43b4477d876e0e9497f4769a7f21ab23afc5a106e31b9438741e7a1ce301c49a4109abc217fc1db83a5006a227c1b8946d03ce48bc0f685e7021234ccaee875f25fe01f23afc05700aa32046708053187e150c1d683b300ce060c3b48d00821317fc1b8922f006a51b41d6889f00a6150c02a81a700ae577c077807d0212347c3af8c7c82130eb41db8287089e311c6748d4904e6060c0844371875a227c029854300aa069c02b95e10bfe0edc1d2837100fa03bc3be87e5089e25343af95db19a51d7e1d683b7050e337461d8c9d04e6087c3af494d8bfe105463e47e5abc2227c029805700aa17fc00a87e50c5e32223f2c77d075a150c0d386e90dce15240e487e519d230d464b85e10b8a1814301850f19ea2bb467747e58efa0eb41db82870dd21b9c2a183b30a9207243f28c470bc217143028603068a143c6278c5f18991f963be83ad076e0a1c4a6819504e61f924a6c3ad0a86069c37486e7076615240e48ca90bc217143028603068a143c0828cb08fcb0eb41db8287075a150c0d38a028efb0eb41db82870a86069c61f8ce119023284139819514050dc61d6889f00a6150c02a81a700ae0054af086e9076e1b9c1d981c900ce0dc461f8ce119021df469985e10b8a0a1c3028273068a34fc1898b8912ae02ec56c477d913e0154af08c8100ae33840298c3f00ce17fc2a183ad07661da4680818318191da60d3834704420c2419d894d157202ec5954371913e019c0b182cd075a014c02a80570bfe0edc1d98d07089e33f41a3833b280a088464287e506121da44a6877d050e0dc41508b14990b0e941d98c85277231f2a02c3a50766339466e93b982fe4ee267ec3a5076630340c1817f19fa4ee68be82fa981b578429d85492bba340c278840f1819341e44f806700a6015402b85ff1a0e448e2ff862e9a0f0eb41db82870a86069c6238ce9191209cc084838119520654a8f4109991233a41d683b30212341a44fc0352bc217fc1db83a5224610742d785b703d607b4614826b113e57743158d48913f01ec1d680790b6e41c407683a5076645ec0c19405181e435c6b3889f089e340465082272771227e2a183ad2066107461d8c9d19fa31f40ca83ff113d448e2ff803500f20edc2a69123281f30a4ae751238bfe00d403d80792bc21ba41db854d0dce0e942a183ad0a760ecc2a481c9004203c4ae88c2901da577c891810102ee04e4a15940f283e09ac2e28d5f03b257746978d491836346c6218d0319ca180ca87802901020874391c1c70e45578e04081c704e6087439155e18bfe00d402c807b2a5a107c1db854d039233ac076808d0042577c92091eaabbf17fc1db83a503ce07b42f3826aaba345ec8e081009ae31b4c6b84415882a334aae7c0ed0119523633f8d4ea80b47040c182fa8edb))))) (q (q (q (ReplayFast.packedGroup 6 0x437e86f90ec90a7214c957c00d2b2622223c2c3e90f09214e0398852a4cf1564969879890a7214c1558856a473060c0bb850aa46f0fc49d285b7019e0a348fa828b07424024203523190f2499442d5227a916486a006c8a90b420032806c3b720190036454859d001a333c32086e51152165c0329048801b22a42cb811f0b5e17043579227002a0034683807aa44f22a42d785c10a2e1ab42cb811ea39b22a42d785c12ba946ee83c9338a367157425081070d3531f61fa81a2823f047c63e487d911a310443e4211879a08428d4c0cf280d45e61bd91e4a2970e9c838513babaa0bda681c3cb1a05448e89d9494a23f10f47ed5113879a41ca59fc0cf167d44360679032a21353fc81b50e787420c9c143508f819e507a816cef91dce1b4c77b4ca7994e019262ccc59109d329e3408ca6a01b013c13342118ba608448f24c9d883e10746548c9d089e32827a6c04f076e0e941334f3387863482794cc79205a2332419c41d10663b2278bc55510f93c3621e848a9d130d8434b86b92b31376e290800288d311a42004d7f837220ea6b8d2af0fa935ae3e985929ab315c42ba88a49a7f4b4c33b4d3b8aae21ca69bd3270dc534be35f80949a53013c9184d1b883e161c0a0938d2abd108e08a84229a2f074c7864d0fa0f240da685c3f127c5341e1bf807e9a030f7c6804d0386e646ea211c41d08461aa42b484d69a030efca48949299fb1afc1ac81f31e9133d61d3876c8843108420e8657014e423a677c3a7080d332e2b484d099370f0c9ab4c8185820dcc606c3ed067520ce20f8ed3181a113c773418187d2438208fc11f209232dc20e8d29083e35040c685b70b5e25dc22786271ac9047e1d983a5009e22a408f818102fe013c66b841d1a56108c63784d71065060617f818105f1047e08f84af003e003420e8d2b096a046c637411f809e0e941d9801f001a320408f88f502360bfa640c41d009e0e941d9842309ae320417c8c8590de107c6a1841d1a560054006844f246e359a640c01f001a046208fc04f19ae007c00682cd05aa047c6374c7d8842108c6bf8d810aa131de86f858c98b321ac0d5883a81af159437284210846035a61ec66710f1035e0c680d69873114c33383eb01764fca4d5c225042e3d5a483c5830a0d22a6001886e90930fc48064831879a4aaa417c47b0cb91cfe337828a8ba70fbc88945bdab2e42b223cc5d32211000e60680028827095c625421384ae5732001c41d0006104c109844f0d023ea2109c0031fba4e9433e8fde81af16142a8401b87ee4e12001c00301de30f2001c0030e7e16f42db8c0d0cde3f7a001c73f042611742098003042a1074331801b01da035c11c8233051611e46f58d871bb6378492d8051278911e633184892a1e239206bc0df082610746d88fa71be600a40258081091209dc8bc401b8842084c23c84230c82019406b85511092006c24e40d78b7a16bc37283a5076e013c132865a8037006c00a858501ae150c20988311b1e361c072882e9063006c00a858501ae150c20988a901c6122441848a98826373c073882e9093107468d849d18b23ec239fc413089e16f42db841d0cfe19bc7d542138932104c001841d0e7e084c7608e99089e08e476a42138e7e16f42d7865d042626ac7944213800601cc2098215003e003420e82350472076c08c8849089e084a424cf871c6a05ac41d473f8b7a16bc32e865907aa074413282430e7e0ea432080650b7a16bc32c865d01da000c03986e5049e104c210841d084626ac8a08c77092e436c2b285510b0630e44248907035622a263bced51d82373c11995cd1d4926ae32080650b7a16bc32c86e518b2125a41ad57d11111cfe20985bd0b6e1074227867f0ce63eaa049c08104aa024a209c41f0c3e30347df40038b6e16bc316873f009e003400a80790b6e16bc20f841d135648c441a80031f4e3d3410f82128007003400a8079083a20d40768c290e7e013c2d785b7083e26ac918807b03da0b340b18413089e3d5c6d88df3038e0144429821d1f0e05dc20782eb1cf23f8471a84b5000520d6006873f009e00542d785b7083a107c4d592311f7e4f547a9473f8b6e16bc20f873f106a18b47df4835883e1cfc78d841d1f4600bc006801500f2037c61480ed1b5631dc6f7473f8b6e16bc316800d002a01e406f841f083a30a4076873f106a113cae48f171bd6009c63bc08104aa48e47e94835883a3e9c7908db11be600bc04082552472496a39fc00d002a01e420e80ed1852037c03d85b7106a3c846d88ed5042e088c7ab8f872342083c0bb938906f609c4ab9873e98bf09546d94835889e089478b4833896a0b5447a482f98b220bc41a843d106120be9448583106641242138563105d313e375870e967f0fdc8194add90de2b7462f8c4f167e328a62fc41f1942113c6068ca8989f313c62cc4210846166c2cf8550989f2cfc76f4c3f84aa573261dc7630bad30362db85af0c4d302e1bb955297a71fac3414b9d87ee068a56ecadd083a166c2cf8c9d193641225aec3cb081924262b8856f12112cfe2d08cb70b42165c2ce8cb920912b7620e8ec886470c8c8e646398c6a18e4146495b8b5246a20fbc30b04ea07da4a6c1071451238e9a28b248fc7015c3f142138c3e17cc06f80ef01da369c7608deb0102084c1158f4d12ee064c400421381de) (ReplayFast.packedGroup 6 0x9740fe8cf905aa09b46a18d270c16546a12ecd8505aa0a441db83ad03060c4c02a825d045e0c9c03e917b1abe423c8bb425d84da350c67c80550522060c16a804f19ae1ba41db83a5085219fc6bd85fd1a562234616826504ba304c92d845d0eb6256c60445fd8c321f92214c26d1a86186422787e51a550c4e6c2826d1a86013c66b83b7074a150c1d683b30a92324428784dd085233e41a285fd0626113c69581d904ce35bc12b8b66885309b46a18291045e015c59e807b089e00dc69542d5809e089466b426d809e335c2ff826d1ace086c214426d8bfe09b4637821524fe36140278cd7074a0eb429d83b30a92181c86b8d8105fe0b548938d2b09ae12d46aa90c30d7e4c7c5de45ff852217fc44b8d670c0e08ec89347e5a2fa1f9244bcd550bfe49fc6c28c8d1af6225c30c8c150fc9225e23a867b1add17fe2ff8d6723ae546a446c0ef27b517fe3038d2b1aaa0a440278cd7074a14ec1d9854900b208ec8e090d718de0bfc6c084d7118110a68c18cf88523344c0278cd7076e150c1d683b30a92088c148805300ae016402a8c53050e33e46a18c91067609cc184888d1b0a143c26e8b8c8523344c6aa8291112e10a40278cd704460e9429d86e5076615242ff8d8105f2226423f823323822c9c26b911091331b9c1d683b3067a0cec3028d248bff013c37383a50dca0ecc2ff4897809e335c37386e5059a0b44a2c8d8088530a446aa804f074a1b9c37283b3085217fe2ee913b28b110a660e8d851a261b546c042919a263554148804f19ae1b9416682d1059e36049348c6e8523359c6aa829109ea350c0278cd70b9e344c11186e5112e45f4695802f089e075c3b0879b0bfe10a434084af08ba14346b748979ace344c36c8d80911b013c3738b1527a64eba444c03300aa05cc03b426d809e335c13682231a2509b610a804f19ae085c3f18cf884bb34ac6b7804f19ae0edc2a683a50a7630b4136848104ba2dd2441c35f1e5121e62518511099d21ae001826b04ce020c854405d80060fcc12182c10f0646740c8957f28a2008402e947290cb0ebc1d082f6802b0054521485f8006027ca9e485b90b626c41b089ac90b70d9c1b68b208b6f253450e45af8006179c9d94423801245d220fd5351539005650081b3146d003650081ad1305000e42d86b9000600342d785b71112107c42f8f1707be54ac09280150d7e108c4378864884700342db888910be3c5c2118d590b1e1f4c811923090bf217c00a85131151216e2d785b71112108c6ac800d10d5107e35c841f0d7e216c477441f8006003420f887910fa216c479487da4ca409c879487990b6237220fc85f083e00540a3850b0a26000c2d785b7111200349d2885b11ea1554ade95110fa602d485a9485118a0a9c45c485b8b6e22242d7800d10e5000e42f85af07be16dc4448423001a005445080030a26229c2aa95bd18ca1f4c35c885b2046051c4529265112e21bc44c8873877e563a437c3772491217e2d785b71112108c6ac800d10be21aeac6932c90bf1af4441485b88461afc44d483589ba3b2a211c015106a108c44485171151108e41a818d001a16bc00a959b111a1b942b490490b0e220c680842310bd213e1fa813f06ee382241ac5b711123c5c00680151a36320c3e99023121216bc99788828b831af4978400d801a16de45480150a2e16bc9d288790cce513440a880510fa1b942b285a10b2e35e4824400d802a00342db841f0b822c2c68d886f110621e438b86c90d7a447a419c0cf27111ed635e84838af212842aa858d0fa6408c3dd87070e06137c1cb84828b5f003443545898d2a15743da4421819e0fdc853441d877e0d7c200411f87ee4a1a06bcc771a09007e2c38b3e802b21bc00a8889115216dc2d78627083e107400f8c9d116216742cb9048803f0054444800d01ae16bc00a8889084222a42e0801f0a3a1ab42c1811e88430034388411f9152167408f401f802a22240068711003e161462c401f803e15842d785c1023e412435791cd07660e940278c8505ed00562c5886f002a003438b883281af035c62c401f801a063462c8adc802b00346bf886a801b005400688890ae6108200ac01f255e162400693a52286215c06780151069108642d842129121f4a210c00d111210842c6401f88420034444801f1ab216443e990230b12213c6828c7310b510869578589001a22242ac855710e61084446401f801a222495785730b12376c37284211a7616443e990231a0a22d400f885a916b4abc2c4800d111215cc6ed84211a7616443e990231a0a4e942db85af0c5248dc47288b50cce18847714ddb801a16243879496987b0fb497f42318ae6341200fc3ef0b120f3420393a510ae090c00f85c129f608c465383ba8b7b0fa4add40158b120f349d285b7002a0fbc121936322f242c200ac5890b6e00542de485787de2d6a429d00f04ea3dba41dc3cd26c5208e63b93208b1316247a188228b13214c0068889107655f41f88857187a443491b80cf0b0e162261ec29910b520ee006888910a620ec6ed886f10ae15ccadc8593111a1f643eb83cf0fd61c9430f93270c8230f434153278ad2510c380885f0d260d9c37153078cce1f3a6edc00d10a6376c43752ff86e638222c4c00d003e00542c483f123ea1db41bc815c9e870ac442b47418e82088c11282171e85)) (q (ReplayFast.packedGroup 6 0x5ac42182cf05a63cc2180c301042a16e42d881cb039218a4749430186022142168ce271c860b447104301879616c4005801d0b862c842df81cb001607342e181c90032528c6169459060202ac0748eb91d3a3aa477582871ba20b4413988da9643101489486af03922c8260ecc1d184d30b62df83011869309e005801901be02ac6138c2c986b170c0e48d911d723a7458a945911860b447754c2d8392364458a8854983b019483183cb1839309e2df85b10cb53076005801901be02ac60e4c218d2e222a60ec5bf0b62196c2e186af01ce0ac459e8dc09837002c0098019015610fa60cc1cd039e0f34aae95590775304632b83d52ab930360da88668c5716e42d881cb039218ac3a04c098396073c6064bbd8b72004c85d4b879cbe3c6a5bac867035e20825a7c5b90396170cab84b3d91861a5c46c4b2b9a022172590d16b10b92c5612d82551d392c2e1ce833a95bb0af4a624ac78d52490a4d6c607238d0a361468745050d0c6e146942d0f8d0176160805d0dce013c806831b05f1259600780050159255e1f892da91a323440cc495584564ef2460c00f000a23024a6c11520612426160837705f5195632a90bd11eb10f47e348f387ee436a477c577087a124a472c1292a5523761fb80cf033d231665f87889183161413780cb034122e62ee909a8b5f090c2d748b58486429c2d7c28720c216bc13247938b0a1e4a458c5650b4505be0b78198915340ac87948a787be3192452c69706c25662130c25f04c20eea215c0290855228635494172885226e02f90bc912f15542c748838356220a2fbc58323b907de2fb821d03ed000e0019164912b000c7f948918006550a447c00324451fc60019100829f000c0a7426f800609ba3e3c00322591e1e00190b68ebf000c8aa474580064eca18dc00306351a9e00193928227000c089469b80061a9a305c003262d17fe001912a8bf7000c88b45d5800643c2091c0030245171600185c48043000c01045c9a17616cc22d453b965618c2287c0ed23e1130e2ae869a885300dc21a43b3a42e0cfc1064313a4fe141a12ec66122b61342049c25d01263172180c5db0cb509b63048233277907f60b986b08127097414881fd012634cc136830101da014c0278ccd00fa223403b8215045e3084003803719d2095468f860100a24692136c04f199a0edc1d28543075a311c13680ef18420994654903304aa0c4c17485a11a910c4e0278ccd02ee05f464493a718cd09b6136830183063522136c26d188e013c66683b7074a0eb403e822f19d20a1c139830100aa22346108265279d0c066238543075a32240d3933f127509b61368c46812707f41488301188e024c136c0e51951024e0fe82910602311c6468d5d009e33341db83ad23060a2444785ff19d2024c077826d12ae462c35f8d62812717ec67687650e62013c6668c21004e024a180c5430a920c0430891eb076614240c18312876705dc189c429062507f60fe825d191a1d7ca46431380b24012174c00d148509b602c8ceb06fa22320fec25d098617240fe867f1aed07f612e84c30b9207f4366826d09f25232136c5430a9209b20fec25d09860c4c0fe82e90b921d7c1db83ad05120ecc6528ce50a1e353c13a853b1609172637385430a921d7c6a9907d226e472a29dc543075a0cac1bc837d03462d3c4dd81ab158d130e189825d09861d7c287c04f1992095c29d44c384ba07f426182e92bb20ecc02785c919921b4c28745c98ebe0972174c2e90ebe577229dcd4d2bb9143e2a685430a76152465295dd1aa200dc2f484cd0f8e1f9c631845d183600ac3b380e7188603b449044c399c2113c6728cdd098633c2189c1fd009e0edc1d28543075a0c4c2ea850f197a325cadb8c4500aa05dc076888d04ca172460845d5809e0edc1d28543075a331465095b7188a01540bb80ed111a099460c85c984aa039c4aa450f8d7e07f41d98d3c86270ecc027850f0baa0c4c2e785cd0b9233040ec8cd08bab1b9c2a183ad192e56dc195907d170d0c4e027854d0a8614ec2a4831323ce349c33f860b19a90c4e3738543075a0c4c65095b7065641f4ae943138a860eb4693867f0b72182c65895b7188a01540bb80ed062601dc6138007243a494a287c04f0dd20edc2a683a50a860eb429d86e5196a56dc622867f00aa05dc0768d77111a01dc5bc8265006e509c24c43b3809e089410f8cbc83fb0a4412e8543075a08bc3a2889503fa01f40c187872bba56dc65241fd80060ecc11787e30a92225408080570e8a07f40e586e9076e15342a183ad01da503c010806d0baa225c3f889650a1e2244aee88998b42147a448c543075a31144484897851a082433745d580ae0edc1d685d4912b015c11783b7075a0c9c0bb923d2746357c847807c8e8b000c11787e300ae072c1db854d075a0ecc2a4803724421d14a07921089871b9c37285e9098517fe13b85ff18692246658867f1951223e112821719d11f964478895052622423e3c53b0a9247ba3c3c5430a921e1c284918e8bff15342a1853b0a9209cc9d642e9809e0edc1d2826505d240322fec27714a110a61db83ad21ca1f1a189c00300620ecc2a480e9010654bc03b42d58cce19a45d64291847618ba136c75f0a0d097612e8d670c5e09746b3823b052109766aa826d1a8609742278d2b03b21a046b7425d8522) (q (ReplayFast.packedGroup 6 0x234443d87e516e91e2e44583c3068a21841ec8355080a04940a0884b0f7222140ba817b07f61e2c5ba87e510f64c3c62047e58b62002c2b084a32bae13423c5c35511160f641e1946106961e2c818880523211ee61fd95390aea2342202c88b068a1ee44428559101221841c188510fca1a5443d85130b72112420247e587860fec3f2880f05360acc3c888591042518418095388f73222c3dc8583068a16e42d885c3101220a435686cb230120a61c18851039e0724153885502fa46f2404c34510c2222c1e183fb10ba0e1c33b880f0f2251840398b751042212c150938507ee21621a2c34506fa0ad442847b98a2a160c2ae887b177a4bba1a2c34510fe051c3dc885d18420d842d885c30d5e0fec3888f9e8f73072c0e781c906ee4fa41ce82f7022a4f821a2c88b0396073c3dc884b18ae4b0c09f83f506ee22141a2885d0ab23a223dcc88b07860fec1ee87b906ee21746108809110a20a45ba882b28ce1bc2415c88b0abe125443848298f720ddc5954809836615643f2909526bd1ee626d8b4f024a15ec1ee888b07860fec2d881cb0b8607243dc86af10ba0d8461088d11e8e3c445ba821700e621423dcc4db111616c42e181c9105221ec356855d0942310434a82fd1012040c3dc48298b72072c2e181cf0392045417b839d0d920cf2413c86110fe21ec44585b90b62170c35686cf06aa1b04412c6951f39207e58a8d9104b6095c6c647e58ab24c6a32dc6c10dbd18ae4829431206d10162dc85c30d96142a1ebc80526d10d2e43d903d11150c060e581cd07ee0c0217cc2f905720abc41242f9905a0ac4464425184a222fc15788e084a30a6415188c8838b170c0e283ed0b721b2c1a5825107de0fc41eb81cb0026007417c837f0702055c3f28581080a22cc41e86bf024e39941398275269110160e581c90d7e101442081271cc2085c732440583960a4c0f9883f024e399217cc1c50b860fb42dc86cb06960fbc0e582f90c56101467e88ae8c57072c0e488b30d7e0d647a482171e251016149885085f3094459081c5073a073c0e488bd05f10d2e0e283ed10c109460e283ef07da094432d88c71176237a128c1c507da0fbc32d88df118e18ac1a586eb04a216e42d885c30d5e101420186798c4e528a202c3c9039607247b8840504ea343c377465b86961bac12881c507de0fb42df85b90b62170c33886cb0d5e16fc2d886eb0cb619e445f86451a5d19e60e586bf10a518ae0e283f110950d2e0e283f1109607143158679069607141f683d7103e231c14b882a903f207c14b88c3107e06a49ca481f831220a4412881f0d7e540a33cc1c507da21840e28189069619e41eb88271052209415e94dd102a25ca413c34b054a19e60e283ef002600641f880d5117e236c41383ed07de237c2dc85b10396170c0e486cb0d7e19e40e988b3070a53d233ccddd01ca3a821a5c1c5069618ae1f78858869707141f6862b108e0d2c33c887d11f919e600e83ed00260fc40ab85c30b721b2c1eb867910861afc0938e588cf3062415e94dd272a20fa1a5c073108e07141f688d3038a0f5c1a588c3052622da1a5c58103120d2a315c847031207141f783ed07e20f5c31588d7115a170c2dc86cb0b7e16c40098019082a1c3435992890cf2037446788fd11fe19b406086bd1c1d233e0c482bd29ba233c42288d491af16c42e188fb11da105438686b3251223c447b88458cda0304963462b90ba16040c481c507da0f5c422862b25160d2c469c8c711770a4c45d462b838a0fb41eb840300e60d2c31588ba86970af4a6e834b115d22b646c94fd120521160c4884529fa22b2423c581038a0fb41eb8815108e23b435f870b0cda23c2423c1c507da0f5c46988d710c21ddc40a85810d7e1c2c9cd866d108d235e0e283ed0fea094446b88150b0207141eb929091af16c42e18903082a1c34359807f25164a241a388bb11fe1af496b48d3902a16040c488d326422182469c8d7167a2402456c8d7035a20fa422c901035a2112455c27704ea378a128c693038a0fbc1f683d7073a16e42d881cb039222b420a82511186231c45f88d70ae61a641a588d3115e15a437e840329e9094645685c3038a0fb42dc86cb0d260e7412886fd0ad2217434c887a84a30fc41f683ef0d261054455840304a20a6446f42518ae6072435f88e9069e344412848e98532236a128c6bf078a0d3c9a982511e2522ae455890111d2306c47c4b3d848223ae1e29352915b071459e83f107da0fbc456869710b922b647d88ad120623ac60dc3c5031230262c0824126a5071604981c496430dfca5148bd8b722fba0e2c1c5039a073c1e783bb1836004c077843e838b071442a8645111518b60e481cb0e8208542dc85b10c51101612b8f3a8603033c14342d39dfe087c79041c580ca418c1e58c1d06020714202882110ba16c42e186af10aa0b4c61081c91e750b4e61085b10b861abc12a80ef1b910b46796821f1e09071641085bf0b62002c00e85c303920b4416994a300e6196ca2c81191f2a3c3c0e28e2685a70b4c2df85b10396072432d8f0f042e3d12169c5bf0b62170c45b88bd0d5e1a5c32d8f9485a316e40e585c3039e072416894a30e8222dc1b3834f107a22ec60491af06790b462df85b90b62170c32d945905a201cc31642d1801600740e4811905a60b4442e42d38392) (ReplayFast.packedGroup 6 0x494c23c8c4b0bae364c04a824f1dea11ec4ad8bee83ab07e467681fb04e2375472c8053215e171a0e8c0750bbe014410b81d91dda02546c981d50eb61ca43e490fd1de101d677280750cfe085c65981d71fa61d6c3b086810e521e743cd809519be448488e81d90aee3b1c609845f183d01d67728601042e07440f8844f1d8e3b7442881d7006e01d47e980530eb637543948cec83af3b940e881f11b26075c2278ec71dba2144018847712ca01d20ebcd930b9e085c429875b0f2a1a0404a8ef903b23b1c0178c4b183e075c12784af0d32461477a48538e52495c66f8dd490a3180410b80ef01da364c6ea8255004e33b43b395cd0eca1174763875d23f21f6c77247f78ab21a5c3fb867690970d9c34b92790b71210e1bd86cc897310dc21c847388e611ac25c8550868b0024002815c859300d4722427b881e08d413d4207831e182cabf405d87e64e5c1218287040e210c85382c90cc6210462d884b2afe0eec1e6885100ba4a3c5108a2d07be0be4870405d8486316c42989ff10a20fcc9cb8243050e081c1648843109655fc1dd83bd214e017462d8a1d06c20d14466485387e64e5c1218287040e0b24421884b2afe0eec1e68c5b144121461f9939704860a1c10382c91086212cabf83bb079a429c1048c5b10a24a3c423806d10a609a431c866e90a72de469448518486316c1f990a7050e081c3be8b3f271214d42a0908116f230bc1468481092d212e1f990a704864e5c14382070592210c305818f07760f34053805d0cc6210462d8a2f1442289450e8a2707be157c2be92b10e11211e4c089ff03562882421c3f304860a1c8df90a685930fcc1cf82c70592182c45a484187e6090c14382070dca0f54420860b031e51ba420c3d50dca0fcc121957f21aa22d202ec3d100b90c06ab783fb060120fe2bc958284c3013c130483d8a262b1a41cc569114120b61df8882905715cc9974829831a40fa413c3a728e120861a6959e8bef14442fb48098ac221e23e2c3d30f891f8e11787e28fdb15acac5419d8b0206721a5c3a906951d7e1a792a28d9f4f9482546798dca4a12338c3f3180518b61e294788c5315e494f45c3836654422dcc3c529b116c61ad929485bf013c16f448d8aee1232173c04f05cd11a69be94ee876f0f8c9cd434b876e1d7a180d59105f210441804345a2d21e22180ca19055e288217cc559145d073625384d0839711a42c741c991521f4a056c3d50cae4b3a009c855039e004a055c34f0391004e055801310aa072c05681cd068a21620e6c2f910b1072e0e581cd073a0d2c42c42f9a96a0be2055c85501560a8c43341cf87aa1b3c0e742f996ea007444e41cf839a073c00584f681570f3405585b08027215418082f9002616e22dfc8ab1c2209cc7b645b9879a21642d8c0ad054a208227bc6e5299d0d160e594b310ad0c0642a85bf0b72072c17c866f10ad0be64338013003909461a288cc83930af4a3b40ad8b7e16c40e681c904ca13dcaae400b85f22144009839d0156002c0e681c9015a0c0412880dd81de0992056c0ab001601cc2e14013802602ac433800b06020a8c42c40138b7e16e40e5866f00260a2c05a88752052212a00cceab0159004e009801901ba16fc2dc866f0fd9170e433884b035620e217cc1cb0b7208542d886290c5a02ac2df82f9015616e410a85b10c5207241c685c3042e087c0c18f208b8707240e585c303063bfa2e1c1cb030626aa17cc3f30ce2170c17c822510123d822e1c5bf0b7219c40e48217043e3cac15a882885f316fc2dc867103960724781867f1e0102ae2dc85b10396072405585c3042a18a417c84030e81170e05585b90b620be4201867910a10be63728c19038902ae1e7840d25820fb42e185b90d9616fc3388809254e2182005c8210156037c00540ad9b9a09d46e9400b8016006441380ad05f120a633488e0904b145497b40ab81562092413c1cd0392209417c83d504c920960e681c9079e09940e240ab81be002c00c80ab015b304405648098cd221623f6c85910961fb443a47e582ee060c28447b9a6461e223c5c15324f51b3eaac955c880b072c0e68251069752cc144401d87f6073400981cf0392222c1e1801d10720db420283df069621fc97d86bd102e206c40e8725204a1e4436f8c7908021a4c610884b181a2174410928f10b20a5414d885510a20f448278cf305fe0dd407490d123d90d2e1fd840506961c44944434b87be222c00e883906da0f0c43d834b232606ac35f884b271a2182202c88b003a0fec449959b11090d163c4902b204618aa0bac217044a3d8a00ec34510c205d435f801c82eb0d142dc85c30d95007600e8175068a21841aa888b07b20fec0e781c91e26101436785130946045417b83d110aa1e2c8b6953904ae34323c5c5b90026221485d85f68d9f222c2d885c310f61ab4412401d868a21841aa81750b72170c367887f0d823e8441383fb003a1c4a202c5b10b861abc42e8c211f3905d6445834510c20d540ba887f0d82101443d81cf039200744428559114a566442e86930706045442882ff07a20a9c42a44058aba1a54acc401d868a16e42e186cf0a2e101400e884a880b0fec3888cae803b218443f86c1002600740c9812f02c239fa0bac34510c20d5444583d907860fec202812502f605d40a0884b0f7222143c585230aba)))) (q (q (ReplayFast.packedGroup 6 0x1b8a563c3c91191240635f8c6a91db0f242b988c8863f2ac44ca8901063e23b449949038afa417a480c31f120224cc0da890293ab408ca268aa293571b9c86a49a582020082481c2b307862a8c515857d06da227482f94d114ed240618f8a55054224ca1cbd2651545011e1cb80468b4f0e5c2d3471b872e1c6a3f0c3970fc11c761cb871c863f265418f8a8491ff47640ac48fd80ca23ee3408d6491f3187c37048f787de0f3412191a723c9175e1588a40863f24cc18f8a13035225d4551431f8bae24cc0c683f119b656d402d82b114820f34478824323ca0c7c04983ba91e324cc1528a5491bf199c2be845325ba22443d6839129a9175e2eb8aae8dff15c455145d7932a2ac446f89330dfe23c42ac8a850542295455185d72ac61f7c15986630f2228ac64d94bd14ed23c654288ed855a290246fc8df155d192632494f091bf26544768ab1126606dc2ac857311be4e3c4408a768fef0d9c3fb48ed956224cc476899491bf156485188de91db29542ac81b710822a8a474c3531b8523861f793e291bf19dc53348db816a04948fa477397c2083403091f485bb188416e83650ee52366811930491af0fdc47981a3026e1daa46ad2a920f24c823a7c57f0cd603043a790f291a7146c76f48c781f6231a467c36d039523269549095112d231e030815c918719f4ab148c18cce558a454c3e701824dfa188c3eb031240ac81183110efd22961608375247d22761e19293202e5182449c70d25e9222e36685ce910f0bb480c488186e650f243bc637213121c6038947d00d60082436c08300a600c401048639ae2163a426d58d20691926393881924c90ede1db8779118510662b88648872f21dc1cb8881114a227439383eb10321064426938d0d7e218a20cc419110e15cc3838c9907ca21349c6886290d3032c0638020891b0fdc3b5819e882f032c9c14397882e0e5c4389093102e12323e0c6bd118d123635e907710ed106e0f98318872f106c1cb88a8883310644458881109a0fac454441990d223044458cdb2b6a02d4092888111261f04393888b110221b420c848d10ed231e1b386de9187205c64c48c1911615e444047218c3e1b6a20dc41b082e10642bc872091571c3420846fb8bca305437d4869915621a245fc5650e1a168a445c8bf111621da45fc84d271a218c43b83e511490ee62b183b8865b160c19641138226008445ec43109a122ee3549056916f024c2a848b5886e2022459cd7d0a0d1d6e181875a915f00dc456c05900ed22ae1ef88a510ed1d6e366875a9153106c20b86bd25f615e4a0a48a5a0fe1d4444e48a187d24fca44ec57d082e1064333848a9127106c20b86bd09d1224633393f29117160420b8419206a199c95d4885835225d2441c3c3119921ae1848f528f7b21ac43847218e421ef2435d093102e2c623dec7bd10d521fe1e5911a85a726ac16941a78ed6069a43dc6930dc521e6a2186a921d500ee01d802090eb0fcc0ff828904a20ebc1a3923e90e31494291886b8d7a137a433c64b0b89218633693f290bf0d541ad834f13a921767588eb7089e3aca42cc5650e01179623a85e490ab1564958932090a70fcc1bc937290a30fb4649937903fe0ebc35c94af051121061f4866d21c120be124808c8fe30e9c83347c9819e0a2a3e3d44d0cce4c2a3dfca5f131a041c54741f581de53e2024c273009207d2164c22b0591002e0058840840f002c10347a3801623023cdc00b10d51e5e005885e8007002c0014795801622420a7c00b029d09be005826e8ed7002c3e34679801619e23b0c00b27b11a9e00586a68227002c089469b80161a6a305c00b0c15175600585d48247002c09145c580161712010c00b004110160d695a0839f09840f541c58542261200ec5590ae234fa009c5812589002e00580130389002e433801d039e002c202475b8d82010a009c24f00251ca61fc87f08baf156480a45cf8d7e010a23fc55925a64b2a23cc6bd008510ae811933086674a9458c432d89461444284426387ee13da0fdc1df1a3107562b5870083a31af4a7492fa825b00d411e405186660cb41dd404781e6011c38d404383f23b940218ec700a2113c0e88ed0821300ec89940e38dea1432028c0e314463b740288ead03f23b943408095045e3af436c8ef5181e3be2071c1f91dca038c1128ea081c70144756805703f23b9401a81091db901d6163936680a307e4772821f00ea3a840218ec703f23b9465981fb012a179c0ea8ed10cfe3bc431a84791baa01446c98263105d01462e68cdf00a217d43b587a308821d943cb903b090a121c13980290102038c2158c250e4620042ad84a1025a1efa23cc0ed093a3be42d08edc83f707e43408ee483f318bc92a81fb1d59010e02181f91dca465476e41fb847207ea22fc04123ed07ee03a8ea083f3010c2668ef50db2010c0fc8ea109e2131476e41f99d7a010c3f180751d59042610a82270211010e0218ee503af076434080948087010c8e18ed08087010c6ea8e1d1dda364c01281d71dda364c2ef860100ea3a844d290c9012a117412d8767042a3a9c33e8ef08213042475e404383f23a8402182390a1d07e603a81d788fe3ab203ac0751da207568e181d483a3475c0e841d5a3ae3b940e8c67f1de101d603a860100a2085c0e88ec7005e176476e885122de3af40ea87650eba) (q (ReplayFast.packedGroup 6 0x279c4ed899f0b02227281dc57307ca1b0c7ce852518c931fe35e958d20ed0f8e1f186c118fd3e76645812b1f392f66124802088371de420d4bd597b210f45ea4ae9825604a4574502782561b0c8235019a04a206ca125017aaae4f1a16cc26705b21c02469c58b11a5403e5338107155108a6114906ea01b092477a5005875e0e8417d4ff39182298a7cec6c326553e5609586c109c53dc663b8c8a9edf0cac23c4745819e0fc41e6824323ca450c2e98da521022de43a282291a313d8e60b81a08fef1af43fb4da5819e369446e4f4998ee3d1e645939f14913d1663b939e9e87109c5414f318d9a11e2796c6bd2b0123961f388e49e53199c91d47b98f7251826e0c1b91b813c5e402879891ab0f2446a4f1388a60f944484b6396c6250c5b6487f90fe09fc6404f119046249a428c37910a13c3e2b983df119d3c162c594ac8cb347941e682431aba33a48468cf907161964114863510ad3c064c182af13153bfe4c491e113013be6811902b288a18ac092924c9deb0fcc88d4ef1819203340104eed855e28d2775c2af14653b961c695171d7d216e1c78ebf10b60d8c8b34edd92862ae26add19d27ce190432980651ab6428430580cd05193b4651a901b14653b1e93c86769d7b32940104eb1835a280a756c0b503393aae2b88d808e0715cc63b87029d133a24401416f824e0d6c0b7435786ae106a750c3e929f92b1e2b88ac69d13408c9328a0e9387190c32389c29ccb190c3238ad69cc3162c24b4e5f8fa6408c72cca03206a2942722c66714a12b7e3338ade9a7b010469e4c19831e537a43cc3e518310bc61e98878839f179c0e742e385e20b8a721c3d12649389e2b895b890ff0fb443f475b89b61d6a639c1b918e538861218c5a9abb479412183ef2afe0f346ae48d187ba23426a5cf4d1a95196e1ad865a91cb06b4472431b87ee0c6a6eec5591bb938762ac83c30395382604680209bbb0f0c4674ddb87a61a6c37e452f8c8614ba6eac557149d374698e8b949b9b155c5064dc98ae22b7a123c245048e116a6e1ca59267228c26e0c36d2b29364e32086829b1b182c8274d858c1609aa6c0c3e90cda31dc3844d7f8cd225726bec6a909ad354e11e803500ed02a60548d529af7248c43e892e9af3181c2824d7799b23f826b8c11d1c3d16f62ab85bc9adf0f349944d2787e2349a64ec5c517c232726a7d0c91956099a190c6c50d8e0c822f8cd4f0a1501367e985f104ea01326b3c57125b935961e6914104c926ae1f689aa9ac70f34891410984860f3408446f98df2193493940bd817a2afa6aec2e704c9338633389ca86430c846704ccb8946332a6acc5db28c535561d781010bfd354e1f88cc3271a0e2c2034d518b5a42126a7c4a90d9535360ed8865209d35262518d331a5e01da6a1c245011934f68c384cd0e0134ee37a803e9a6700dc01984d09a5f015402c92ee9a5709ac67486589a53460c93f834086270c4c6424075829a01d2693c3cd0b0e21249f281a30296506c2ff879a9a4b09742694d1f8a1612a483e4109a11a04241334d1b83ba432a689c5a9241933962a58ce49a1f48a42824d0d9d963b542278ec099fb063c8604cf9a4e209a2679d09f228e142a678c0b9017a2682674c26b0bce0992672c54929860eea670d2090b8933066608ee699bf27a44ba899c8393072480a483d8ad220f265eccdf197a2bca66fc0bb017a2b6a66ec0890aa1335e251850500c645fa1fcc33707f13356303850a99a34e3453947958ad61e52666c36110ef0f7c0e5467990ee19e2664c559151133162aa8a829983113c7694cbd81722e5265ac4f104d122ce0a08587116645b2131c24304c532ce1c4885f1d7d32c601b9186995308e41344ca5831e504a650c03710b9318e63180a1004130ce6198930993b091c1354c9b87ba51fa64bc69712c13236a86891697ff0db4a854bc58712217c75a403f84d609a401f85fe93a7022422d485f93a6217c5e249d390be274a0aac155029a00824e9c36d06c2274a5e2c9d906ce2ee25e0cbff178a1a545e04b2986b62ca2644c66725b90c361ef87d3061a1f7a642c537248d320e2908ede98c7318c0104c7387be107225bc695096d0b8e02782e298df17fc04641a787ee069a633d22f2496133a631c5ff23d131768c190e516b5316600b84ab24e5314e0a3886e98971f7c3c8947e984305146104c47828a01642834c45858e13da621c45b0b7616cc3654c3580ee171c02981a0985f0ea49f285fe985b161c1fb90330346052c3b54c2790aa249a612c61f12ed308609d8020983f1a6460ed3210d7e1d7a60dd0df24c9142693f850898331afc89f9320982b49fc8bf48f1879e486a2ebc9330bae2d9c18f870d155e23c41218b67063e1c341e78c1526b24d8c60c4c15982a2d9c18f870d11e2406c12191e506f23066a60849a982b24cc36689952a8e06dc0214c1383b6413c13486f52261304691987d2981f199c4fb4c0d871e48ca601c6990dc5231e463828683f33bec0fc468b8d1603f42564be18ca619342e2431f92660c7c2eb4bbd8d7e2f7218fc31f12662d9c1e688f126c62ef2588c2b705622c425dec2b714552dd6480829d165f1afc59748238ae6208a346c32f0d1a50ba5b3c93305722a125a7c5630b3622da59ec05502c1118e2138462965721545c64b218d7e2d9a58ac62106ca) (ReplayFast.packedGroup 6 0x173c4bf40eba3ca215c8a1831d01d61962231c6410c8641844fc89a913f6023c81a87a908c5173e75b9036896f160c2b289eb082a1c3445f92db101e19d4349928900fe1bec1f6834712ee12dc2138fba896f268c2e789de87b71e9c4e189770fd212dc690880b0fd6264433383da8fd356b44fc89a9206a1f863f483da8f4f27ac667870d101e19d44ad91b912ee187c7ff44b78792260a0e0c0bf132e070425b819319b64a3c4ab80b50f4e263c319c80f0c361e7431947a78af215f44fb479d872226e2319cd212a02200c3d588a0896f18cc3ce91e5068e263c4bf8995133212dc1c9844129c622044c444b78c86157c69091091006199c81184b68f3b263c3aac97f101e0fac4de89848c6727ac38692db0cea0fb4366880f1956404a220c3c7130d070606f80bf07f6265c02e84410326336cada928f12ae070405a865f0eaa1e744c786751386265440785790d7a1f3c04a8819228a113439387eb1eca3f4464483db2241186e40789f90a5e2742220c0bf132e263c30d897f138611044df89fd181e0f242af9108888311044cc461b93d6333c20a870d12b6178c32e85bb0d9219d4407901318c20a6462244b793422c644fb444187d611044c14465894212da0f1c1e3004111068dd92fa8733200c811861a829706249b640bf931e265c02e89bb08ca02fc48b839913d21924333857d138e23cc05a92b925ba0f9439389d910324e343e78b66817f11944cb805d13760e640c980df03821d543ce928f138e19a41f489e908a6499495c857d103202d405f87270fd6122c31984db029611046c9463393da33844f2414ba1b606948f683a902a2052c6c2446580ba265c4dd8399054611941fb898488cb0f7c23285cd8cce2642232c99f21b50e66611898b0732263c1e18d211006408ca26899087330e644c543db8c3e1a0a1ccc999131e0f6c4c2824312fe20dc4c883dd0afe114ca26866727e6205440b8819016a06543d387790e4e002c245898906aa1afc18b83190f9a0e6415f81f10c02261c15a828719da26043b281db209e31ec047864108ca1f1c31985cd0fc10f6e1ed866912fe26f666f89909377265c4de89bb122324444c549bb93764a3c6dd89c69dff1a4c93b49bba51e0abc6dd89ba937b26f44c744638ab6114c23149bd80ba27144de864713d2199c4ce83eb20fe3ade40c87eb184a1a0a6ddc2a3053226f269ac66919bf114c66f430f861e06724b4c1db06fe407463d89692acd33862bb84531e190b5e9a982bd05ad337e06093f299572624361899498c31af44df4c458d7a27325e2c6bd1329278e4c0835d130d26e695c899086a326e41a889e293eb53dcad7489b913611124f9cd352659276e69186692031037646384f680bb265c02e80dd13d61c344ed49eb8e1a4b0206ec0dd1e01244615782b912212716157898291bf337c48b40dd931e017406e88de935f010c82a8eda9227141c28584a920fa36ea3cfc2e528a914ee1ea86530bba1c0206ec0dd138a02442d0859b0aca19d43cf862f0a7618242d983d50dca328c07780ed047608e4034806f0032304c13285ff18b2244a3cfc61f1dc619a433e89c70f8e272a29dc3d50c4e2fbc329885881bb037424c41dd87aa077206ec5a101b9077632981fa81bb03744f5853b01de329c1ea82430dca418413280e313e6413c0ee8bc50016277477840dd8a760f5412186e50f3e1904329864d01c60194313866f13e626bc06e49f38c6226c61c78ef5071926be0ed94bd071218c23cfc53b07aa090c2b286e50e0241841338bef013a329c4f9945528a63bd43cf89b1135e0d5475a49f38bd6076c3598f9708b6166c87d453b87aa090c6a789f30a7627ae31786090c060a2c075824307aa318229dc9f30b52090c1ea856513d61bd426a84cf13ea14ec06e49f5848603bc132904f243d226e44d860c93e70f542b289f30e022fbc2b289f313d715944f549f38dea12945f049eb84860f54a21870120c251540758c5b0712217c75c86811d6d279e15c89b093bb090c1f98c4491bf237c4edc675101e3bca46fc05d0932159412183d52132193432086fd19563b2476f88df0b2e276a46fc98d084e27ac46f89f493b732dc37287d1098232cc22d80c9001527164f282a31391183630691830515244e4e389c51a02273246fc61f0f8d173e2c081c58c3e3452058c9d906b226c2048c091138e0714489409185460a9448b405d932e263c02e89990b9e197c0588643012102c64c183c92672200c81180b1130a186e932899081630fbc947897f28420aac77f40918162364448580911305173e4c7861b0b9e2614152890a901f19a467045cf9332173c4bf8cdb016a237c4c845cf8b9e266230dc98f1332186c407898512fe0fa43348cdb133f264405a92b892e726844fb95b502a625cc4ee48a19336336c4e580b50afa3222407c9990c3626143a789908c374a3c4bf85cf84860fbc3218065079a4ea4a588803294a261c44090a1131250042e7452f88a62282108c2112285110630d861f088110064ba89f880bb14bc4cc899f1316263c1e183df1a420abc401880f05460ad48118791289a10041a3805d12fe3c044c294bf130101764e5928f019e01744e0452f8a5e267e4c582b9121514be297899713164a3c44ec2a3130914be44e897f131226644c5855f078647f4297489d93e6))) (q (ReplayFast.packedGroup 6 0x2d44248b4c93432e3c14f8b308e6f1cdc94094248ba70edc15f83d50dca174c4d08243287a0fbc6ad49a1876e174c4db8d07134126de2e983b7057e1fbc4d0ca2d053e295a3f7c37f11420b0c3f748a186fe4a5c1d4901c8ba7285418785d302c635844f247ef982601a430545d3876e0afc3d4901b0ba51ea6372800b0f060334103433386662e6c14f8b3a8ba70c3c0b18d610fde28521dbc2bf0f520edc121818d023e033c13188dd2102002ca2d43b794d222844d087a9057e0c3c4ef8a79153a0af41f286bf076e2bfc83f92b7102e02d43bc93090ba522863d48a9d057e28541f588a08f5329a43d489a1061e26dc4e78849016a29e454e8a57154a0f8495b49b7861e1ea453c8821155d269e5da8b1f175e1af431089f88f530afc4d087a9271a0f5499483ed080e0d1c52b8a2d29da2aba3d4ca57153a0fa43d48a149347001408c49a191c60c3c0b189d713420e2438b8a791346358465949a3857e090c08f908120fa4fba4d0c2bf061e058c1ea800b019e032406687171ac2081c42d89dd0c16346c01048e391c62a1a31ec5510df218f2475c2470aa1238e1518a568a3314640c2430f861e238c24b42ed85da1db2471c2bf107f195c053826920ae103c916483787d634d2336c07328d50c3e15f9587106d09f61f582410cda03041cd830f04f91fbe52b887d15491cde2bc90268c7701cca1545fb8c7617ea314c3c5048218a2382c60d21751bee06493908d3b0e7c58542c7858e04349814671854e0a5458f461d87de33ea15fca4305560afa16bc69303a90afe4df861d079e44941a382bf24364d8c1f79359164a2cc433883c50d7e0f9437d8815102e1dc43bc8317024a2374561869d03121604a71823f1a120b5c5a68ce50d261a640818b490ad252a237dcc8b19322d346618ac28c3b1874382469d95862c9459881890b0223aa338cb25057a2cc230ec073057f26fc1e786eb0ce20b3437d83f1203a1cdc1389125167e007c46e901b068e15b409282bf0c420aac5b48b7d07ca074215fc9b716622d145a693eb07ca250ca4d8f9d03a2205c15f84a10c3a1de4849872526aa20fc36f8ce70fde1a723bdd07b21ba1f2239bc9bf0ce21bec1f8901d0e0b4bac4d08b128a5f527458f8b430a5e2d1237dc671137e1c1437d873513a20ba237dc70513460ba2338c7050ce21cdc1744671937e269c1e79125068e2cfc00f88dd0ada049433886cd0a3e226c9f586fb07ca1c1c40e877b062e0af45e68bd111ea2f22338c9a7167e14fc46e801f019e06344df83cf224a125c2b586e52652105c3388149064e4cec12480210f922de47538033006e1da428f84d105a6238c71a47378e0a26fc1e78a6913a24ca439b8996934f26fc38289a713822d845ac82e907e252741f489c316d20af41a694bb16fa161c0d181250d7e44f24d3c9bf079e27ec4d383f1080e0d1c14c8baf171e2e8c4a189f78d7e278630f94e893bf0d344ef49a794d24bcc4fd89a7139f52744fb49a7878a269c4e78c0913c127ee4df83cf265227424fcd4e920ed1cde39b89f7942a0fac81b8a7929b6205a39bc6670e6e2bfa4f5c75f0e0d1c163828a4293870f3c9c6932916fa27dc5894705937e1c144e183f1203a27423aacbaf03e62d12382c9c30e0a1d5466183cf243627b23aac9c30e0a1d545e189eb003e2cfc46e8833180215b40928bdf17f21b0c15e83e50cce1c2c039881728ae2dda4fbc36f104f18840e84705938626fc1f883cf031a1c14892801f167e033c46e853513da209c193932923321f24516933b28d219ba382c997138626fc1f889f714f227b4a4e86bf07ca161c38281a3102e04943bc8add14d127de4cb89bf14d219d41b3949d1d760de44e849eb8eaa2e6c38b92f89387290c4f589c30eaa268c9ac807305562cea4f6c6cd27d6010a4f5c9c30eaa27ac57b83cf05322b849b182ab158527ae4e189a3137e0f3c1f79363243629a41e282ab19f62cc24e1ca43142a270c4cb89e58b4a29e24efc367177d270e4df89c323c227461558a2c938726fc1e7932905320aac58f49bf8eaa2a1a396c3930e5923a61ec81ab11d126f61e993f4937712dc17d49b98d72314a4d1c29914ad268614c8b1e8f2b19443ca499f884e3dda4cdd40321d254124c7d4250ea31d44670497391664e1a16cc771073608fc16c48d98d7a4a8c9cf42c5875e0b1414646fb97d62f9447a8bec8c5319b4314446384861bea085c38308c6042c7214837950e20dc46c478189421e04a1248d9856a28b2450c00b016a4adc552483780e600e2405c2bd0692538a3f4c0b5256d1ea669a8aa48f4f236477c479da482118a3aac2af14851bee41983f700e6369230dd47d0c36388232cc3ff1f3118ce03380208c370334064807100410b661ea82d888c7090c23145cf8182535a25bc10b02220082231c06b1b190f6e1be948086670ad41518b1e863b144c8ee40398072126213cc34f04f1070667889cb0176266a075c697078e0cca05fc97f025e262202ec667255900e60e080bf132e00e44c7928f101e336c05a89570326136c30d86330f3a15f469089cb1006408c4b94039931e265c0e080bf00ba12dc1ed83cd0eaa0fbc97a91e50486167c2d080931a9e03ac25184cf09a20bbc67e926d023200e483040eb92ee1d541e6846301261d5412183ef079a01941dd80eb0cc6) (q (ReplayFast.packedGroup 6 0x28bc5138e2714312ed689c80c293e30b3445083cb289d231e1d788c6834f069c16688a107ee564c00f901d20361b343a2804313af2c841558b2e8be317c428341a7ab26069c4f8858b13ad16be06783f7031a090c1e88421014e42842d749f1859a007c45049e984860f4463441a7ab260b34450801f034d276e12491e891a704bcaa548a19142406c46941c1838249624cec5591331234e4ce818116860bb4469897e8e971d2c691499d830222841768775203640ec50348e58b164fda454c5551e5922860c08b4305da228447282a3133a27c445489e892d31884a0848e5854633244728a0891a7276c4c448a18302136c0d3c58b0e2e234a0c0c1a70efa2d0c1768a13030206b45f689950462205440288a1176a2ac44b481c8914341c41d3838100fe22840e4c29f145506065a182ed034e2fe40c08a13176a07220c0ca131cc222ec16a8bc903012fe65a181a717db0a6452048d38fa2234a0d3c1a708ba39825e6d38f146923565008a171422235450341a78efa2d0c5e689fb070215d42c581a72072206c3e59361107a43b454c41a79692564c1c08575107a0a640d38a3f183628f25f5c1f314312f969c78a7093f72f345a189fb035a40e440d86690aea264406087b293f72f345a189fb0ab215d45f549fb93f62f940608aa71cc215d445d8bc917d7163c3e99023207127ee5f280c113f52f962ba83e70336409440d823097a315cc06b463380da18ca5e6cb4305da2f345df8ba2979b0a647308bcd117628025e6c573141e306c50841c983922a8a3b7c823140d09f60c49265102a206440d876f204a09f25e4c55510fa2a825e1c0c114792efe2ac8a16977b15545084bb58ab22ac25d7c06d00412c062ac855516012dde43e8a808efb2d0c17695930efa2dda5d1ceab141d1df62c58c49053e01cc3be4b8f951222a45404b7796ee2df61518b4296ef2d0c5bb8a810e9643ca5bbc2ed16860a8c5044b698ae656fa5a1c9c7148d2cc61868590938f271c5988b430796156490d882314912d262c5959c96870bb45a18b312b36292a598c9c705da2cc452c8a030aea2d2452487c51676294c5b48ad914a92da62ba8147187a1ae486f8c9896930e042c58b49169b33d464a4b499676208a5a2c2c10c752cc61768b311687280c0d98a4a967715545294b3185da2cc45018a59149615d459d8dd50b1e1f4c811882b14a92cee592858b0ea90f8e09783e296630bb45018b3114b118561bb81470d8e0d0430a850a9663271c598883d2ab60bb42ba8e5f0b1d2cc62c589c7107a1d545928cc51ba1271e4e38a4695b331dc58c49c785da271c4c28eb114062b641f682c106e648cc6b54ae39822163a56cc5a51491271e17695930b16271c38c8d611496261456c857507ba377452c4ad995c60db475f8dc91bba0f6415a8ad906ea2ada4e3ce610b16358459888bb014e195c82b92bf0d26271c15a8a1a938f271c5cb8b170ae6225c1b786211a6d2cc65258b25855e28c2585c4dd0085275e38c85d28f77391438142ed93ae1eecac98a471cc2292c1e583f10b164f8c1f8901d0b160bb451882ab14352bfe2da945c93af398457f89d72b262c2c1e683f1080e525c2c5870f2292415c20795a296170a645194aff93ae1eec52e42cb8d1e0b2a570c5a921592b1ea0d95ae9587261c0db892493fb2a245408a37158e2a0a4efc9df148126de4db89f98d7a2ef23d9c7cb0f66407c2c649d78f76564c73089d707e2162c4fc82ed07e2407414c829f143127ee14c8a3c93f30f2c2c58d0a93cb1a5451449df852628aa4ebce610b16275c3aa8299146d275e2b98a890ab2035a4e8c35b220d0bb682b865705da568a2b8c5710b1926961bf8cd28f771eec1518a4693431af44d047bbab260a8c73087bb134a2924528857107f6162c990881b0f96274452c93f721da294a4e8d32110361f2c2b889cf8ab21632480c6cd1202010a3ddc7bb130a06e41fd858b27ee294c2aa8f0f07821d5451847bb930a06e43dd49c3a3fe043c07e91c4937b1b3433a89bd137f19d4366954705aa404a4dec6bd136f19a480949a78aae208a4d2c3f505820ddc03993d6934319a438148cf8aaa233a471c14923fd21267a38396907309148f447ef872e46ec54d47bbab3629623cfc55914d51d562b5865713791b7e018915e8c1f4d7ca4787d28c17137476945d38b16147c76f452f80661ac21dbc6970dbe1fcc3fa87bb100a50e2187c3e725d9044e2b3811285d701b40be89a485b70d9c16d42df82725262161c3f324650afe1cf8100834f02b41d483d5080d018615f8061107e069a100c3d50cae568c82b840f080d069e15f958700c30afc1ea86e5076e174c0c682c30486047c06783f704c642842d78287233a028c305860f040201845f081a70f3e14d4ab542c38ba606341db830f057e0f5447183f1292e101c3f7867520360d1c4d0949d05d61dcc29786a928860b7c17f83af05860994051883910d21b3435f89a71ed609cc707452f8ee6527433a875502c614847ad42eb857e0f5447185d307e2101c1a383b720360c3ca4b87ef031a1b9417082eb048a14bc087811710d2000c60b91f48a5f52744d0867502c6512c10687551e0614bc112862f1ec114bea4e8b490e6e21242974755a93a26843aa83e50afa1c2440b8725136e2c7c31092e2936f07cc139852e9093) (ReplayFast.packedGroup 6 0x4be2239537025e0b3405889c7088e06042b7858f0faa20140d3829513f9069e5228a3f188228da097c2cd004a111ca9b80b1138e0f9c0c0856f09b6162c2c7952b0faa049409787b7034e040c7db8a7b08ca29d2223c2cd016206041768447138e22a45084447859a02c44e38447091a15546628295147d123616680b1088e271c1f393a10182123414a8a80891b0b3405889c707ce2f0c9d04447859a02c44e383e707a606040128381080a0b041f69329088e154c2aa910314521a4c35e92330c421fcc36d4447859a06044e383e7080a0fb41608025070215bc57144058c1e14942aa83e314e90dc61f3952b2a3204bc49342818fa6408c9cf89c6834f0e0428c40b18502069c058837114020f04202959b142d101601287c50f72281a1b8c281004a02c49ac8a08860b56e450b42c394f61d2c558428185020c141b84281858600940d39359080a1f14664828126be2a12140c02505021016161802526b20dce536874b15090b0e18282c306e30abc1a5c2b514310b0e01281a726b220f451b8a890f3220343e5802526b20b0a182c02500e6564a162c383058251f40a180710042032468e42c38aea33242c8428185021f4a0d3c57301620b0c1628ad3177a069c1e986e5004a225c9c787d30fae2b24811872506ee087c4848693060a2b54415935915950c161f9834b18a625a455a42c5858628fc2aa802507d631943078bcd0d72314c52042c381620b0c16282af14110b0e15782c3058a2a0a178d31d15010b0e2aa802526b200941f58c65271e54ac35c8a6d024a21ba140c2c106ee0b0a0d3c1a7004a0a049ac959b146d0a0652281a781620bc4a9b802506e24d641e48575034e232454141a78aea163c3ea880507921bccaba87d3205606241ee85c31c3a16541538253016a04944f2877f034e0c1414043718aea163c3ef87910fa640ac012935915120f042e18595054e02d40928a2f034e518453d4351a63a2a9a1a5c1ff18150bc650b88ed14210b862ac8a44858b4d6401242818d2a29d2112d0970c26468210fc2c1028612dc09ec191201902c601280b1026f237409e81371066033c1fb806d00e60dca058c3f7004a02c4160813f109e0ddc0a1915904124e1470693890a7e034425b8101091a00d48cb82fc816302c41fb8025270a082e7988b6681630fdc8388025804a0b3445095930b1602c43d488810e26220498c8d568163398410f820b0b161c6401282cd1142564c0698243014e413c1c68ebf0162566c1a8421f804a0b344509593048602b4730420b804a564c16688a11e0a50f41f783d104861b946ad40d3ab26034c2c582cd11420094730820b0e1e4bd41e88243014e55fc8278265009e3bd44d88ebf06da33242028a6c81a7162c16688a1004a3984105870f2b260b3445080d3004a4bd41e88243014e55fc8278265009e3bd4772420b84861d5482b8657110e50f2101d0e118ca4e84834952a822f208c4c440259cc2045c2e9858b2b260b344508c83094632e43e885671dbe32dc04f827101da03bc6eb8d950102082c10a806913ae03c48ff810f088e13e42798e1f1da61a4422a846b004a1c8c26b8eaf0d56080c2e2420b8c5e3b9c5e4821f044a3abc1648ea2822f162c3d38795059a2284ac980d30b161f8c08b409f8492032422b809f0119045e0ad91ff06e20a0438786cd07960fbc39a943d28861fb434880430c82192c2e28065058a045c170824900420d2c1058603136a126c59742c58d9a010c354815b23fe0b1428f84d50936363c6698b2104aa3a62162d44305e21e5c06682c48fc70b34450858b0fc61cd438b47e3859a22842c5879501a60a0438783cb287a1fb43178b2d0fc626d42c987d32056408c31589f0965b1aa4a21856708ea42724ebc06f00410d2e066834a8c27184c28547958b161e543d3d01b0e2d1e563ca858b059a228438b86cd0e6a010c24d89d68f2b162c38b870f0f2a0b34450901b0e6a034c2c585210c5e1e9c76a89b5044a0b2474c4ac1a77a0a2a4dad2351d251e9e2b989b5112e1f4c81187a713e11e562d485ab0f2926d659689b50b4a2b025fcd11529e52f6624d831e93e33b7455f49ad87de1db21a5d29b0516082c1a544678c86119a463d0b9238d21fe8018fcf09ba3a1a414c0352a3907860f093aa8e7f162c28d8ff68937136c798437397b2507a140d3f70e25069e1ba948081a7034c0d384db0ba5034e2c5871701a60b3439a88a081a7162c06982cd11420a04067849a8503162c38b83cb0e1e034c1b881a709b60b3445083f7031a21fc1b991f5118e466441482812886256c804873e8503162c1b882cd11420fdc0d384db0e2e21fc1b991f5118e20a40698281093521fe2c589f10e2d034e2c580d30e2d1f263e4867d0cfe3f723e4cfe70d023f7a069c2cd114206342c583710f922fe443f83f701a6159c8ff876b022e10c40d1853f1afa1c3a069c1a709b6162c28d82cd11422fe406987c90d9a394c02184dd1d96480c4d68ed90cfe3b525fcd1f50f930b3445087c9019e564a3e4c3cb034e136c16688a107ee162cac9901d0b5e406c3878345118e0a04354944326b6305c17f4281859a22841fb81a709b6406c4638345203a3694a1e877b0b16146c87b8ed50f920a0433f8ed88f933b541fb901d07961f245bc81eb0d020bfc8c28ed697db3ebc26e8e709793)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cda316c6c30cd235cc7b5862d17d5184e3668717136d183e09781370b160fec38b860f137e126e3728567031a126a307c58b07f61c5c26d89bc8aa704bc09b858b164a154c3078cc3079e2d5c83982ab1639183e3728567031a2e6438b849a8aa704bc0118137164a19d4176858b09b61b342a983cf0fda41cc0f4859594a21af40c086671e6d154e26d86cd0cea1c5c5ca86bd26f5126e2c393850282144c251850722da43341ce86110cf1120e14a8a4488cb128c4b943d7a4ca0c6e1eb881485af199c6bf42bf8a7e0afa156cf31126504be18d82d7147e24c40978cc3055a2a0a097c31b15521194541812f0b262a841f887d32046322c53a813f09361ae483b446586362aa40118a65025e340218dc46506360bb42aa82d7025e15cc241860f1986154c2c787d5100a4b2c47885951489154e097831b0ae615542c787d3204614664248f4714a9120e2aa892f1082248a232c31b07be192a223c37d26f10c6e2aa82d700360c6c2238b668637006c09783f700463cc409f831b08ca154c2aa857307ee163c09f87d70e4a1f4c811885109361ae42418a270d320d9496b449b86f6489a232ca5d14c60dec24d431b85ae04bc0118d0114660ab449242d788ca0c6c0978a3f14a60b5c53a875b1552330c14a8a8285af0c6c2328a53147e0a5454182d711e254da232c31b025e006c4198a750eb62aa218dc465026e155416b831a88cb04dc2aa85730a324e3423286128a3304dc2aa85188c970bb409783bf0ae615541b081ca8c272a1452a82951481183eaaa8a368b2b24dc14b8a588aa71ed454045198ae6208c5398d8114910b16527829514fd04be011812f0aaa28fcac9855514ca155455095370a520b146628cc3026e23c45548b3b0c5229d2162c5550a4e0f7c2a98a75058a2aa49c3801b0a31154e29393891066146605a886116750b1629482bd069218a4a3b8b3b024a23720d3c6670e0504be162812f1262069c6618aa90ae616343e99023260e2a821f3cc27126d04be0978cc3058a0f9c223c5d7063e0f3c92e882314ed0f9e097844707cd126e24186b9244d111e1f8858b088d12362b78f48825f0b142468b67003604ba246c57308cb16343e990230d7a55a42418a80888f0dec3b642c5858a111c16bc13705ae08c440a880508ca28fc3cc8aac88cb08c440a880505da4b2c14c8a4485af330c09b88f105ae31dc4244447826e0c6e6618a550d7a1eea0ddd02303750b5e2b786fe858b04dc09741bba64229220c0ca3103a6286a097c0b1146e0a6452540b185462c92052c231289a2942011c0b1014a3984011858b05d2162c6b082cd13f61cd4080c2ab2af1008eac982cd014a27ec09781010046156429285230b16007c80d8181133a2ac47ce8a7a8303237400f86a90a3e270c9e1412f816202940118559025e26740dc8a88825f2394080c0a50162008c16689fb0aaa149429189930372564c662801f20362aa47ce8a74814b564c166812f05da02c401185550ab202940c0810116920e048a58c948203162c0804181859a271c0118555053228fa052c58b07f606cc052412f8162008c9ac81370aaa15642c580a503663314080d3f71991029650b93f71421008e08b8023020233fc05840239cc20b3408089fb0b1602c408b8d61019e237400f809f08ba037c1388181025e053c01180a50a3e497c38b8dfd1b723f24040804b176904be166810113f602c42c581171ac2007c2b9871703764fdc162812f0b190b160dc89c483771b3439f89f9037232aa097c7d30faa408c402812f16c504060dd8101059a04dc17641bb83020b340dd8ba3138d09fe371864105ad06ee08080b10b16045c00a81bb058a0aaca9d41bb83021dba0d3c1bb1505040605882cd022e542417683f7270a069c70682c12712213c1bb8143027e14fc0688c57096e082413f82850201069e08b80b1059a542417683f7270a2d9c05881170ade3dc453681bb124d04060809197063600d417e4117859a069c4fd811720361cd4223801f11ba1b341e591250b161dec28f848d0d7a1192246c6cd2a8e11967f1867f0e05045e05881a72036045c0db8f10888f0b340d389fb01620f2c892834720361cd40c09579140e4b9499043e78d7a208c2418a728587199c51341a7859a4d640d34281a3764a4a0c0c2810aea0b3416189c71e8a0602161c58b032602c40d98d6105860dce40d87cb0ae22a02161d30d1632326453689b915090a0605881ad0aea0a0480d89892526206c3e5857113210a065a48281016206cc0c995090b163584166877d05860f4c3728377043e2d12161c82314d90a06058828105860b344fd8735035a0dc6155898085870b0c170c57515b10b0e1c082cd287a0602140c0b1035a260c1e982cd070244940d3c9c713420602097c799151102c609782cd01620bb44e38299140104be140812f034e0b3405889c719920a541704281859a02c44e383e72742030409781a7147a0a545c7412f859a00940d380b10302136c09785591f6e0b0a097c02507020f2c0978115050233bc31d4281859a02c40c0856f0b1e1f5440289c707ce4e840609519004a0f2c09781a706e24b6434989212aea25ea0d3c2cd004a04bc0d387c50162271c0c084db06e60a543a58a34834f0094097858b07022d32097c2cd01620bb40c0856f088e04bc58082810b1d) (ReplayFast.packedGroup 6 0x371404d8001013102961828015003a118c1e385590d2e1bc4401902301490c162c58305083e29fc23fc01508c610661518a4e860b00540978a890366285c23182c394b20a8c544412fab12005206bc419003b118c176401581ae005452280231466007451e4015802a035c0978a010b2619e43e9401581ae00541e78a3d01ae00540978a010aea008c51990350cce206c3d98195243606c61eb8a3481af564c03980d70362008c18283c505560be4517864505864422170c0ed277d035e00a81b101ae008c1e78569267618bc17082ab1446289c30f8667206a3c8440c825717a50b8628982ab1446289c51582e1087a1ef2182c2ab143906c60d8812f060a0054097847f03620f3c2c987d3204615cc6829363140506c609780150b1606c41c28299135a280a0d8c12f0c260aac0d8461380e611fe09782ab13fd035e06b8a3f01ae1aac309864b0aea035c23f8a448c27035c3558015079e005406b8699183a28d41bd9329224a28643098a308d57008c5194691a0f208c233cd023206a28f2325c12f01ae2802316c66915bd18a6333892e860b15cc182462383a6188c74d461190064b32307c60f04b6366a307cc5f1e4507a67bb8f8d096a388a06bc0d7002a162c38794e50046035c00a858b0e1e4a2c30786290aea198430881e903a618b2308c6970c2118b69128f3a8c232ab460f8a7a8c1f005406b858b0e1e04bca7288d4858f40ac0ce41e9a4ce28ba06bc015079e035c2ab82ab10460a640c0837b2652449450d4181943e4d8c52440d783d2035c00a83cf0046060454c856b058e29d41bd932914524cec3178d16858f0f142ba8189069e0af499086bf0f0a205c529872526c61b843108a28830300541e780230aaa0b1c1bd9329224a2f443178a4f0302293450d856b0c3e0d9499e42c78d32307400a8611079e4d8c1558a1e81af00540118a65079e155416380d714b50b1e35f82c683d304bc00a83cf03d22ef41bd91251746280a0f4c023025e00545de81e90c5a2bac35f860e8c5b307c50341e9879e035c0f48ae481af15cc1bd912501ae2d0a0f4c6bf03d118a6a9b8a6b14ca0f24954880d0f9615c4531461386ca1884a9f82308c230a64524460f834e2bea163c1a714c507a60d38ae6839715cc43b4015802a04bc0e5950903d1072e00a81cb025e282416380b520522a021aec3eb11210b1e00a8a37025e0aac039953a852b04e41634015839600543078575016a0f740cd902b0f120d7414a8a3110fa28f214ac29529562d0a1aec575016a0f740cd902b0f12008c1ae947f14650d762ba83dd033640ac3c4802328fe15d41ee819b20561e2415383c1204a206c50e835d206e198c43a41e983d228242c8c975150114664ba8a3c891b2ddc525445590fa2a321edd59b153d0f662ba85190b210c6e2ab82f083970f6c0e5812f08e1072e24683db07d615d40e5812f0046162c1b98a810636149c333881912ee4fcc3938195091610f422a85130e2e0f64740814714d912361ed848c8acf064416243db8c1e00541578023146615d451e83bf0cce0ad491d905f024a0d241ed4553a06a2a8a00ac12f0b160abc00a448d825e28220e5c1cb025e12321b9c373063514661ee8c4a86bb518452d41cb86ba159c0e5855286bb159c1ae812f0a31159e09781b314222ef401184190d320d842b341cb839615541578a3e8c1f04bc2cac2af1401159e4bb8a0f0c3e34dc2b8435d825e2ef41df85731999072e1ee8575077e54ac0e5812506920d741ed455380463baa28cc023140911c6238859287b702c428c83db1dd914661578a188937187c505448d8ae633142c684718fa6408c18d44198832297222bc121031e462222aca1303662a1220cc1b314090c6e540903514110b162b3855108ae044a140c5130946161c0a08507230218440c686e5219a11542ea95a7116611c4a04839d03a907a649082af125104be0979592827f129c8e2412f827e0a0416281e9025e119453b8833091904fe162841905da04bc18d813f1e8d10664198281058a07a451a8a73083229c2140c2c505022154176448d94821fbc52a4281891a0b140f4812f08ca008c59f88dd0ada049414083d716bd0a061eb8281179512361628c8b10361f2c2b789ce858b0b140978137027e292414c8a34858b04bc23282c500461234520829914a9123600f88dd14ce120e09283d6858b322c40a8805058a0c0c26d86cd0ade07a409b82ed0906123428c849b1b85146609781e9058a120c176830309b61b340118569079e41cc33a8773267618b42ca448d953e293c1e794a720e62892241c303090629fa1ecca5d07af0d3c15e8878858b07a401183d90d86322c40b88190ef21c9c1eb82ed057a0d2418a82c5146209d41398a3d1ace28ea162c3fb06060b14241c55709190f5e36188dd024a1f344d38a6083d304bc09b82ed027e07a42328483165621541eb8be8890704bc09f81e9026e15bc26d855918ee146209fd389082e04fc06382c7175d07a609781e909062ac4232c51308c9120e09b81e914b20bb426d856f0d9a120c24dca89154e291453d86bd069e529c3148a2f070a34420f4c553025e04dc2c586750c1e07a424d8cc3079e41cc4ef449b8e2e126c30941e98c1e008c09781370cea0bb42c584db0d9a184c1e787ed20e61dcc0f4862d0d7a28d450f866903a6)) (q (ReplayFast.packedGroup 6 0x564c000858b06e206ec73083730e2e216c0ff8471077e0d7c128859482db340463f8a8081a70dc40dd95931cc20dcc000858b023a0c6c069820302da007c807851b1c3105b62b981bb177a2844500858f020e1a6416e816d13fd080e06981bb2b26398418d837323c20c8c1018555147e0aac514420387d600040dd858b18ca54ac10186b9024a148492843239482072e1558a2a81a70c6c1b885732b2606ec06991a9150a0f7c2de40d3ab26000408e83710dca034cac98001177a072c50440d387d60d9c3a583eb03762a0c662847f01a6080c62a8e17073e0ebc19145bd95521a44542431bab26000408e83711cc215ac0dd83730b16136c18d83cf0a361dd42de80cf23ea4ca470c91250c5e0c9c2db933b05a50c6e1b885930fbe1e44639831a86e306ecac98e6106e600044c18757132a46a44bf887306e11d5e00081bb1cc20dcc4c183d912fe1d5c1b8c98b23c20dc23abc001037639841b989c48dff562473041cb87be0efc0dd88a70396438435c834706be278c331937486370c6c541416d8fae1d243e9902310a204940b640d387d606ec1f9857301a6058c2aa889704061f4c0ff8c0c8df30efc3dc4401880226a20ddc1bb0df21bfc17686e314b106ee39186f912461bfc37c86eb0eaa1be437f859314aa1f4c9c681ba8eab1014528474b877e370239fc66717291cae3718aa68de31f4c3ef90230f2249946398a80873315641e3869707321bc2391c0df2b251c0e00095928dff1be4ac68e588df3563411846f380022642371c5590ae6218a348c3bf119d0b6e34c82da83c70f441bb813d043e0b0490c814303c5170e5198e2714c5037606e8a408b7b0c6c50845af8faa3c5c519456f930e06b45024567871601fa2abc92f0182248a04dc09b0fe114c630483408a4b1af4aa344e3854a0ac415b8b04899f01540ac448d87e247221a4c34913310e6e120839a833f42f492f805f033d09be13781a088ff041c541401d8182007220fc5310915101633a840507b20bb426d80010b16123420f8a590e1e19ac23f448d89b61b34246866b0d7a147c7f7448d9042292220fc67507b20bb4000858b082e107c335848d079e4ca426d851f217a18bc7e18fdf087a420a246c4db0002162c38b847f8a3e3fc220fca4b079e199c1b386bd26521f3ca758a1a880b0f640dc82ed07b70f7c20e878f0f9631d21ecc00103360bb44c383519cc216bc011419b80020d44375855903350dce053865707aa41821a8c3510ade136c000898b178a26440d3866720ee149440b881b21261ecc46d84e286a33984000899907f6162c38b84111389045e73080010b16358450281170c950d260d68a16863715bc44b85550d32466c9a34117822e0c160538d5c8603192c4c340dd8486002c06e42f99a7e26620cdc19b13310b0e3f49386833715bc69f41818d7a2cba097c56909a634f4267401d97ee2fcc5ed8bfb08a61ec200ac3cd03010006097801d002a0004acb819b0586292453d82f18d224da2161c19b10aa0bc40cd801d000200542c5870f292e4a2c16142f1833604bc00e885514b10b0e50b8a2f0aea529a0cdc12f16860074000858b0e1e4a2c03f8381053e2872097c58b002a00041e688e1003b0054000883f1cc1000600e812f141200040cd848d002a090c056831b14fd066e66482f0825f007400a8463149600042de823114fe206c09787cb1502332480a401d803a00040cd83d90ab20be416182a314b10b0e00a8001003a066c1ec82f9058615642ba83bf0cce0ad482f8301069252fc53d42f9800200740cd83d9002a0be42ab858b2b0e106217cc015048602b42ab8575152e090c05683bf2052199c05a905f00160d2453842c387b62a9a0cdc00103360be42ac82c305f2155c097847f14190be6000819b11820a8c528419b802a090c231819b1b9a02b45df419b802a118c182401d800200741b9819b0aea32ec3ea88051e66155c1a8419b86e6000400e801505f229ac5be857507ba1564395819b016a090c53190150fbe0ad43c88a1d1106316c1aa8a5a87b70f0c2ac85751186301217cc373000200745be8001002a090c1e883db014e413cabf8265009e3bd420282b505f110162ba88c1154e29cc1e18b3086e7000400e841f06e616f45a14373800200742ba841f19761f4c81185570b8602d400a800b06e64c8452d4373802a155c2e180b5001600041ee858b0e2e1f44202857519761f4c8118557002a154c3ce931d06e5107e00a841f14c22df400a87a914e24f3454d883d2a922f9220fc3d5014e195c8308b7c86e70ad4513401d802a007450283730546107a1b9c01506e6285c1e1856716d228322b3c243014e413c15a89fe86e7005412180ad1b9a0c164608a0e800300047304113a56e294206bc5670225000622e8305000215641b9845d060a00040d98a0f07be41fc40a880501ae0a8c50140d7878615643798641002a029c922867701ad000622e8000843f0ddc10f46ab86ce300a346d5791459026e8c6809a861b06cc18646798af24dc2051c0a313d119560c789dc84c7063413140d382c6034a325c2cd13f50b2e07f82ca8c27028441c441f859a271a190c4db0ca906f637286f8814b0c94190409b875e1a3204cc18f18b1000600a84630326029c18286eb01be093c0b1858b0e2a19d405281bd1502292c3ab866b0e62) (q (ReplayFast.packedGroup 6 0x7241b98a6314ca28140a58a60839300041ef92fb10321c9c2bc8061148e298c50285cf0377125453041b38f464b0c23190bd0d9a06cc0dcc2a3170506ce33a83df0d7a4bec40b87250362199c7eb843d05462dfa0d8cbc717760d5447c41ad852a06ca0b6c1ad0002018424a83df077e0d840b68a130b0206c42a98aa31536205c33382b5256e1de482f8a2b032a186c53b95470f9906de85a87888227044c52741b3801601b477841b185aa40dc40c8727154629542e78a9a82db0d841ef86bd1a0205b497d41ad8002118c03085650cea4b0c36681ad05aa06c40db81b32a8e35ca0dbc2a3175906ce30f836107be0efc83f881510321fac1518683171a190415e82d883630a8c5d041ad86c20f7c35e92fb102e1c9415181a791f229320cdca33000201840cd928f07be0d840d386bd25f6205c39282a311f22d420d3c2a316ad066e1ef819b15aa1af497d8361102e1c9447c8acc833729041b086bd1a022c640b6c9e112ed053e2e08a40822f35dc34987dd19b23f8a080c4771fd5037606e8b4b0d2e2c8a06ec6950d322c9a069ce831c02065477140ad8b0a235a031d1f11bb1017e0ff9482804b00049f540238942130a000c025000206e438181b312fe564c0118995003e2272011d5930e06009400081b907f6162c1ec8d608003009400085590e0602b4031805f01a6008c2b78a6302da16bc2b840239cc20c1401140d38ae6156469f405f80c60fbc012858b180e063402f8ac30046090c8f292f51a964524730405f804a301c166805f0ae6156437582f880c7156401280d3035a018c06e82ed022d037606e80d30fee040452a938d10aa2922080c85526d2200c811839724ca334206ec02501a63ac401281ad1d124da2031c02501a6192c5618c0700bf00940db86eb00be4e3403140d3930a0e6418040ad8e060004012858b19fe35844c580d314ba02b4525801f0fee2a12056c0010e0600942c58d6119fe034c1788a5c80c71fdc18f405f87ce249202ec05f00c647d2000c72300010036334873e80071f043f987f520461dc43fe87068003009400189371512000473089990692034c535800d013e05b446e801f148a2ac44108a7b029e01bc1558a2e801b00940008349154e034c535800d15624e34246848314f500360128001080a0d22001c19b079e564c0008e6100060fbc1b98023001a063446e80cf003e049402e8a6701ba0f5c53b932903950176ac98001001a033c73083730046007c0c983cf224a162c02e838b0d9a1af410a851f1bf608ec1178fe31ebe17d440080810d0236dc23d809480bb003459f853f003e2374730837300460f3c892809f0ad600042c59329029e0c9c99d877b0a3e0b4c6998a290f6a289a006ce6106e6008c01283cf000215bc006932900ba06b450393212542080a02ec025131225fc4c883e50d7e0f5c0d3819500b9003601280011cc20dcc080800c800706ec0e482010cea0bb4000864b0006292452a84830919000e11888150cd2000c0568a770d9a551c5208d731d4102b62468125053206c2001c3f11cc200041e7858b0cae02b420395a3048a0e2c11b949f0006147c3e4420185da0f64410840514e507260dd80010c9600942b781c90462205c3928201035a281c101c34d004a1afc61286e0840300040e4823110361f2c4bf86f301820d7429385708393442c01241bb879e4ca40dd938d0402072452a42018eaa0fa41ec82ed04020d8c4134201880a289a0ddc025079e4ca40008e610b161a340dd82ab001906ee1f68200833715cc012858b125200044c58d6101a629740cd8a6d10422a1400f8a4b0de208c440a86ff146e3a84294858c833700942c580011ac24e3420b8a85150229f485e843d0b161c5c28f8fc881a700041a8864a804b034c381802482db237459f8543031a0822069c0d302da29acac981bb040629740cd8a05031a2cfc2e1854311ba082647b87448407034c0b6879f1fe505b606995930002261c0dd816d14ba0fbc1e78203003e299c46e840720763dbc52d420381a628140cdc0d3109a298a0b6c0d30376564c73083731dd5034e0b680d32b2606ec104819b047e40ec125801f0405092e3718ab0841306ec0cd8209079e094400f824a84a3222c503801f1e6229da104c19b0376082415e903b069a094413f83f7019e5024092887884ff06ec7308373140228241e287b884a31be4542420983360f6c536416d81a6564c0b682090b4a08fe3718a7a84130fac2ba8001037626244ce89990b1e43849d083c70fa60c3433180b50622262c11f929a82db564c069816d0b4a2134539416d9cc206ec1b980011312260c1e288730c3a262a069d59301a605b4104419b800206ec4bf819b003e2652104c0010376162c101801f0e1e174a101c6e3142d05b6069884d0e55034eac98e6103760dcc1b880d302da0f3c10182090496007c52088dd26524494548877b198e188c515424b9cc20d9c50786670b261f643eb87eb0e4a282c30f827f0d0508260698e6102da0f3c3f681bb0ae635ac1f586e507e640ac81194b10e0e18ac1d783b504961ae410487870baa4852101c1bb2b26034c730856b013e00042c584db04062cfc46e853f0a3e14bc45e814e84070dc43ba83670d7a164c3eb872511f2282a0b6c16d06e2564c73081bb06e6080c8d48a41150a0f141ef8dc08407) (ReplayFast.packedGroup 6 0x52c500938d146a330c4c183f1058a2d721a5c6bf05f30f9434a89d123261cb43f942c586e21c3452292d10afa28f20d9c14b14020dc41b3834f13064b0c51a414b82960d2c4c18371058a28fc0d98a370e1a291434a855d05f228d498686bf102a205c40290930e4a1bb4a01858d1482160c28a872107710be61628a3f02960dc40d98a370e1a29142ae834b13060fb41bd82f914664b2c07588031482408c2c18515028e32642a786b900660b7c86c42f98366406c51b41b383661462162c1b312420be416282a514610be60d98921056e2862162c2f9146e0f7452084a306e20d2c4c185830a2e06cc490806b26c60e7c1d183a507fa0b1451d8c3914790ff609d810d26cd0be61ee8a4105f2052c1fd871085f3128c1b885830696260c28b81b31242052c386883d146e28cc0d782f887bb0fac51e82f1147106ce0a5837107fa28dc3868a4507ba0d2c4c183c714664d645188495036628ea1fec3dd07220efc519857b102e1c941fe457b8b020d2c4c18d0519324bec51886b90d7e29046298a3487fb0f7451c861f06e254c42b283bd147a1f1c32083fd10f61c021eec34b13060dc40a583dd147628f481a8815100a3484522870d146e0ad40398a1887bb12541b8414b8696260c1b8814b0b061454458834b13060dc40a585150b2a28dc1ee8519924206bc28c43dd948a0dc424a8a3b0cbe190c7f6414b8696260c52085bd1242165451b814b0af60f740c492fb0b26205451d88051e6629143e88a3f26da28f22dec5950b5f0ae451b45958696260c2ca85af0cbe28ec52286430abe16f41c08d031f3228d41ac928b143116f6522837114661a5c075900b14824a2433045af86e21054667934d0bc619744ad8a350b7618d436586bf2026199c51e45958696260c1f5859386e228f451c856305e216549738a408b1f4a0433c434b947a163c1a58a371472187c2c083eb06e2199c81a82f1102e206452087250fd61a0c3208ccf148a144451f86ab25a23b422c7c34b146e0fac51c85950b1e06a42c989208b2b0dc42c18a3d14820bc635e82f08b2728e430f8371117e1254522865f1476190c7ee8a3d0cce44647f3458f869628dc1b887751482160c2c78495117e28ec522865f0c863b5a2c7c34b146e169451a81631242424451891e100f90d2e0d5858f1466169451a82a3146222941a5458f8b020d7c1df81ab07ba0dc4416841d11d2234482f8a410f121e3451a81250cc640ac8118725120a326405a86b9065a28fc151869914622c54a428a188b1b29143218a3a8b1716a4a1145758c8a190c5a945739c823a1c0b38f908ae3391ca708f988adf3d5473384dd1ee515ae51d8645153d15667328acf0c8a2be2066c0cd0322063481740cd819a232a2aad2790dd9154e1cc836d037514be0308718843b3de410e8f4e8a430e7c9ee42eb82ee0baa28dc06700e6083a000c00129390cce000833289bf000433840618002018201cc0010071130e00089ec890700043b4447180022f3a0e1c0010385118e00089c0882f00045ac4405800225ba1f4c00117bd0f9e0008bfc87b7000455743d9800230020dfc001037d0f5e0008a14878b000457b43af80022d821ccc001132d0e5e0008b728717000458f437380022c4a1b8c00114850d460008a92869b000454e434980022aaa193c00112690c8e0008a2c86370004552431180022e6a186c00116050c167ef92750c590c066a88970821354845f74015800229e42c18511060229b400a88bf14f500565398001060229b453c8015140e4a2466d80b507e206342518305124e0ac451a8109169e11b4237908d22ad0426000830114da29e400a8a0719b602d42888305124e0ac451a818d0dd6128c2c1856123460a940848a48860b000453c928f092a292453883e9256d00560008a79002a12545398a710c8629bc81a86670fc100565398927060229b41828989054a0ac415b801514690c164428926860300041868a7b060226242518a790a220c441828a06862300041ef8a790b0606ac65f82a30f12200c52482b5055e10747998a1f057228d452d8a7103b6249c1e880a721950c3600083011312128c53c85110b060f7c1b68305140e06ac65f8789119a0abc20e83bd146a296c35488bb025d0c160008a790572249c94782a314910c0615c8927056a01cc50f42f9918a326a178c667087a09e2176cf8704363d020aac0c902aa43e216ecfe51f62113c7e442d9951206ac50b429584865334830427f87d6199c35e82798aee1c2c40b881921261c9c20f84de84a33fc487c8ff6849717fc827423f8dce1ba42e24231873a48aa104c00114f1080e0008ab28403000452b41cb8002295c53c8ab304f229a20e4c1b10377000454341b980e603bca3a41b3906e28f20d8c2af029506b641a804283372a3c4bb903c8297052c0cd81ad156206b40d889d5100506c60008aaf294a125454d41ad86c20efc1ef86bd25f6205440b88050e4a23e454a86970dde1a0436e419b800229a40a58a6707be4bec40a880514d60f0c69081ba82db0004534414b833600040b680610296145c0d88a67000201840a58495036606b45318a6114b6199c4c78a5e83670f7c97d88190e4e15e45238a63140a173c53041b18f464b0c23190bd0d9a06e41ef86bd25f6205c39281b111ea297a0a5ca67000201840d9857907be)))) (q (q (ReplayFast.packedGroup 6 0xcf40ff89ff206e20544028a2f1a422892348c3f326010c36000830c8cb7196c45a468d82ca38aa33cc6bf14d911fe23f8a5c8ce340f449b465b9012010481846519b563f042308fa28c9718d40b58f771f0e113c7bf46359c6238d42278e2c8c5747442d146238cc2047461988111c5118763898471266517e63288866880b0004a5c84048beb018410145f38cea00345f345d58bf217cc7ff45758aea28322e9ca0f03562a022e7c1bf12ed172e2e085c38c5a06ac00645c19f1605a473e45bd908e0db455d8b1710fa2cd22d8ce6d02ca38922d7c36d1651165600b845a8b273d4c7af84dd1cc5163e82b87108a77159429d458d8b96211a2bdc1ab03a2284a0c0c6cd0302010a2bac1ab14fd159e31784831dcd156e2f488588a3321a48f644d78362288222cc45916650ed61da88ea88b32cd455d8837162d0756988843515de0752229caf117262fd45f8884517ad0ede09c8728813b091404e808d08b234aa14ac24301de03b48308265052a0eda210c06700da03bc0768c6f0c650ede1458d1312a90d4e2c792fa851b0f7c4f9413786ce0aea067c5830a2a22fa00fc7890946144465f4001851a0fc403081370002033c00f88dd046e0d1402a807b0e1e1db4206822f235908de46e80cf07e20184387876d21ce103202ec0610e1d0006030870f0cea00041468061037e525c03f805d1fb20edc7ff8421200e0d4c11b8f390717095c011435386a60e2a210c58b23710ede22786811f760764803405d80ba42ec862858b1ffe1a04803428d876e0fdc067842116f242042298243050e0a3424b81370592568a210c42108a706ec20cc2af00450f763878b5c876f06ec15fc2a30401062e333831a826f07140c5813700e601b40bc817f03060ccc1f891f5080e068c15f886885e33f443408fcc838b031c0c582f100c21c3c0e2438b882e0aac1c54353853e0a641b941c5a516539403f884309060712178c18b026e01cc19941c5804a18bc801418b85e20d4c961814f02264a3c334867503161b344fc81c486a7145406341bf837e0d44178c2a3022506fe1a8814f14f9031e9c38973018e12ac31941a78602142a0d2c62f1f0d062e0a7861f02260a8c53e415d96ba159a0a7c0ed19b5052e27f8c430aa1044e089814b0126053c2b08cdb018e032c2c2818d271a128c24a855108b617242dd85b30d9617da0a7c11307e2067c0a7928f14a2295433a8a4d087a199c2d08fc2829f052c089895707e2057494784952512525c01c819f0cbe2d740c58bb1174a2edc35e814f1751062e33a8575200e3f5416a92d50cfe10f45aa884b1701052e947811319b602d40d2849502ba00e40a5818b034e3c4c5d341a78afa4b420c5ca4903164e3452a41a58226255c9478a5883170edc9478a52822705740c58113251e0f7c0d289cd13960bc44e441a594aa0f7c1b683dd03a1053e333875120ed044e0d3938d251e044c5cb8511037d044e0ae81a7069e4e3494781130a222e2c5d58b9f06a627dca264113a51e4e3408980151715044e9478a53092a4a3c1ef84a314a22934089857d289a02d40a78817034a2964392812f0d261afc39041a782ba069c1a7c4950071069e0c5928f076e0d3c9c68a4906a62944a2686bf102e1c940d343dd8c3e29321dbc14b0b0a0f741db81a287bb4a3c1fa83dd0cce1cdc52443dda51e05744c243b7824a0d2e35e8679250241da161c35b069506fe9478b850d7e19d40068fef17220c0430f8fde83174a3c525415d892a05749478a4e82bb4b0c9478a49251e19d452883e502ba0b0c3f48cda82bb114c2be866707ca05742ad81630326037ca2692b7103202d439393870916012c1a78781031632b40df920f01850d3e9478a548587199c1f2928f069e0b0c5cc434f931e2e420aed28f02ba0d3c5d5928f02ba0d3c9618b8b07ca0bc45d99387092a02d495b8ba6869f1e8c961928f0a2e119485e86cd069e2e245c68c6b11e90d3e30f86bf03663f8a0e2cffd036701cc317415da51e29320a7c14f102a20140ae414f87be41fc0a7415d9e664a3c20c414f8786052ca808a9682974a3c528402382ba0dc4011814b140216140e28a37117e2914ada8125029e260c0d98697057629049c68a3507ca1afc56e875f0e0e531c3bb42bb8af21af41db41c5829628041b882bb251e02c20a7c14b1402053c6618a3700360a8c518414f948205740a58a0106e24b0c51a82bd059a16140d99477024a56d40d18a3707ee06c4aab892080470dc42d0815d06e2008c9448a41147206cc30f83dd03a20f7c51b402382ba0b340a58a0106e228fc011938d0a2a28d44c1811d0d7e1a640838e4f290e3932011ca3f02ba29042bc81c51306041c520857902ba052c5008371029e008c51b8957148907160ae814b14020dc49618a3514720d3c34c81c487bb052c50083712b6a04940ae92891482255c0d985790d7a0edc52242bb857224820aec14b14020dc415d8921251e05740588a36858b14443c542bb8b5e0576519815d203628d20aec3710296280451982c514821af42bc8cdb2b6a016c09283f107ca322c40b877921261c948238a3f0ac20574838898282bb0c0c1e581631f2a16c432d815d093e0aec349810f05fe0bec4d284d6858b052c500837119b602d42c2818d271a28d41f282c5147e158425180930aa211444488a3c858b) (ReplayFast.packedGroup 6 0x47401c86b723d6192a081c5410b4502ae32586b6803f0d4400f8a95015625dc50581030e1a29f42c0811f14be0efc1b092c920bd047e08f80ab14160d4400f8a9502060fac2c0870d14fa25dc0b78a6f06aa1afc021932d051a0c0440b839307821de418a8a39056a07c48f18a2282df047c0558a0b06a2007c54a81030e1a29f44bb837702de229498a416f86a2007c54a81030e1a29f40558977144618bc1b59584823f02ac505898d023e4d3c3c4411f8156282c1a8801f152a040c4bb870d14fa0a8c52685a514de0fac20e82b50335040e0558a0b12ee0d4400f8a95020629f40b7934d131a047c3ba8a90823f040c53e8351003e2a540b7934d1a0602ac4bb811e82df02ac505801f152a0d440818a7d07d616042b2934b031225dc3728a6f06e21afc2c180cf2512010c2d1898d0bca2a3c27c84ed21ea049c0b78e5118e215443a984b10966114429941038156282c4bb8351003e2a542b281bf020629bc1b885a525d226320dfc0ab12ee0d4400f8a950aca297c6808a9125d2047e94487bf1ae1040e055897702063afc1ba92fc820702ac505897706aa0dac1b08a6f1446297c452845481570d4400f8a95037e255c835401f803e29f40818a0b07e202ac52f83b91522047c80d901d14de288c1f28826823f0f2c84440ab803e29f41a88103141656d409283b91522047c4c692c3015629ba08fc01f14fa0d440818a0b2b6a04941dc81371521040e1dc8a91032625dc08193cd14dd040e0c9897707722a4400f8a7d0dd60d441f58b190eea1af440a881b20462634402902506f65114021812502062a3c28b8185022a297c08f86971db5040e1dc8a910d7a010c0aa86eb095e162430892a92136040c52f83bd1211115622a8a4c87730ee42e7892b141625dc4ba8a8c8b9f007c53e8351092a2a2c1dc8a0b12ee4d3c401933914720a54526874f15190ee600f8a7d0bea173c1dc45f5803e29f41a8938d14de330c4c695b5024a14441618a8e8b9f053c1a843b986a2160c1dc8498803f41942e7801f15224c4c4c686eb208216de2bc86bd06da0a320cdca5f114a288a00fc5b714de0d449c68a0b12ee160c989898d07be1bac820836d119a007c0cd45b78dd641041a881bf12ee282c8fe8f3325bd161e0d5891c8ad710dcae0843486e31b345f1804280bf0fcc02f41e781be0dc40f3855f88ce0184387855e85d318cc25582e88abf0f3494e8201079a4974104807f0702525c0b6928b07ae1604a538322892f4b841184467a9720c9a231c55f08ce49f479941f3841207cc100429d86460a7410043af8d7e08221b1c29700450cfe119828a865321746508aee8197161c065933685d7112491c424980c24d82103c37900fe1d64994414987ea34b40d18149185d052e0ae85a1052a0fbc96d80a50296081a0c7c249272202341438b79210217ea0a5c15d01264a3c05285830b3e03b40ab891327be015400b818f0295055e30684488297056c0ab814b2af50a561e683ef25b6029424a829485d3019c17542078cbe081a170d1f316f243f4108c1ef0479057603f83ef081a05741d08385014a0b820aec0a507de057420683a100fe08bc0768286840f1b342928023012a074e323856a83a31a5c34c8aac82ab16b46b6411f95fe465a052c3ef03a24b6c0528155023e1ae494783ef080e0e841cf91e5142e008c64c881b204a0aac51782111925055605283ef03a24b6c1bc8a2f014a0d1c1f781d125b64a3c08f86b90c42285ca748c98814b074424a83ef023e02940ff8379265246ac1d08c5b268205545bc90fd0259029608f83ef03a60f3412191e50d220ca4103828905d22de405241d383a61a5c0e8928f023e1ae419f83650dba43fc401902306c50cfe0e8811f0d724a3c0e9833f06c7326483b8362867f1a5c1e38815102e20143928d210b724b5c58642e987de0a244d591ca83a70744947811f0d72406c5028c99103640940e98a1d03fe0de499491ab074208460928ead18b5074e0e991e50dc5074e80d8621023e1ae40e8928f140a326440b8725068e1b820e8c1d1046e17d20e8c1d10dc60c8a0e8c05d28f5047e08f806103a6080a08fc11f06f218bc0e983ef25b64a3c1a3901b05d2024c19f8a17145e0fac0e88ab10a22084219fc3ef25b618bc3308a6b07de4b6c1748aad0d323f842d0900085d3187c5a042bb8aca018211bc6eb2959074e08f8237092a074c93085a106f20d1c80d8093057608463108d47055603b41088022857728745118a250d2e187c321855f0aa9074e11b928f023e0de41bd834720360fcc97a840d00460ef491281d3143a0ba4a1d928914c9074e375869705764a2408e8661092a393479d803903a616da15dc2ab13fe2604515812905750ba650e8a0514ce0fac41342c7884601ea11bc11f189e0de419182ab25ea008a08fd01b07e608dc429912523ca0e7c1d083cf067e047c94d8125016a008c17482c7140a0b7c53142c78b720aac40182c713fd0d8e55f82ab15a10ba617482df158a0aac56b42e996f60aac5a342dfa2e240d211bc3f3203644941cf83cd067a07fc9128497013e125416f832306c608dc174436388c60d8c15583ae86c70d8c74a81d30045118e155846285d30aac17442df85be18ca24bc663224a0e7c1de83cf079a125c35586e38556008a36ec6450c862c32355d28f07e6)) (q (ReplayFast.packedGroup 6 0x125407786b50072047417782f5219619d42e5860d1db103ee055803300c20aec2d180fb0236018415d85a3018e02ac07d86e90dea338c1ea84950ab6007c039817d0c5e063c030862f092a03b435a801f0272002c33a840e82731b3408b40fb81de55fc030849505760f54372801701f218f2065c03301f5031e055803301da03bc030849505761b942c180c70196512c07dc5bd00f5032e019806702e607f428340c780c20aec2c185a307aa12542ad80ef1a5e20243108d3a815701841ea84950ab603b407786b5003e1b8c05580c7007203ec06581bd0cea003476c8fab1e8615d207dc061092a031c01c80ab07aa156c07680ef0196071403082bb0156160c37183d5092a03b407786e5037a03ec09c806f00d208d40fe83b504c906f60638061057602ac2c180ed01de12541ea86e5037907160308495018e00e415d80ab0b060f542ad80ed01de1b9406581c5037b002c830891327be193404c40cb803e032c86d83a904ca4a0c2c481bc838b018433a8495018e00e400f83d50ab61ad407d82911a1a170c2ba84271f5503ee0308495018e00e415d80ab0b06168c077957f01da1ad437282ff00aa03ec0378c1303fa0c14282833107f213da07dc061092a031c01c83d50ab603b435a801f06d218bc325885c818f018415d80ab0b06168c37183d5092a156c07680ef0d6a007c3728073018e01b4033862f03fa0ed4282850704d64edc19c81770dea0a2c07d818f82720ad43188a2507fe267a09cc2b5145103ee22c80ff01f60a7c5cb40ff853e2e4a07dc4270c3e0872055c06107aa1ad415d80ff21321bf42d1853f0a8202ac039842101f605dc09c818f0486097c4328d5f036218bc0e2401d972e2bd400e8bf6838b1d04510418f8156018415d80ff0b46150421083d50dfa14fc07d813901de007c1328589031d03ee033806d030a355430840ab80c20aec07f85a30b0a0f5484c80ed0d6a125401c80fb038a02ac136829105fe413414540ab838a03ec030849500720aec07f85a30a7e0f5437e855b0d6a007c0558611071a01bc0348d54838b03ec030849500720aec07f85a30b0a03b435a801f0016098207dc061092a00e415d80ff0b4616141ea86fd0ab603b400f86e702b60b1c07d81c507520b7411d82331df60cf20e2c2bb07aa1bf403084950ab603bc00f82650c2208e40dec64b1a1903fe030849501de55fc076859b01fe0bec86d823107ea07143738d6901fa06f217dc05500c2166c077957f01da125415d83d50dca0bec3738423002e03f4182862c85f70154030859b01de125415d83d50dca01b4182826b0dea0bea163c055058d0bee02a806d02ee0c140dc89092a8a0bea182c3b501fa17fa07fc06107aa125407680ef0d6a007c8f680ff007201cc317830504d2099437a82432a4e19d40d8840f801a116430f829f01a62b6a182c01f00e618bc0c282bb081e1c043368909031f187c36685251fc5047e7ef8ed51cf23efc6f98aed1fc503fe03080ed23da03bc35a83d501fe21648308269081e0bfa07fc06102c6063c0088017092a1b8c35a80ed23da166c1ea855b01de55fc00f86f5037a03fc08f90cb04c319d417f82910c3e0c1208fc5892506047a0c7c061092a1b8c35a80ed23da058c2cd83d50ab603bcabf801f0dca1ba437a818f074e0ea41328589023e08d44d8861f0cea0c1208fc01f05f6047a0c7c6e300c2166c374816301da47b4077957f0d6a125415d83d50dca09841da81bd04ca003c0c7928305ff19d435b42618dc601842cd86e90dea194c24a86b507aa156c077957f003e12b49a185b50d1e189c130863505fe11fc1ef836d135e187c2bd46e981de55fc030849505760f54372885904d6091c9bb83b48dc701841ea84950ab603b407786b505761b8c26a84d1039a332c2cd86f50a8e1084830823104d200e437386750346103c35bc5cb0d6d156e01b855a8dcf01549e190ef02b11b8e84c85a303b2482a36ecef105151ad603083d5082a17ec96d83a90c2303bc20782648c1b183430846ab8012004403d469f85460032348c61f003d198eabf862f0b1201bc03482650bfe091c04c84c10a3918b60de826a8b7b0474ab283b5209d0da61b58369001616f2310d57f05760f543728017094e18f2308c00d05aa18b463c874d0e920db40b844a58d3e1292306c62d02520b522fdc0610e1a01fa2add1870ab610da2fac06108cd173e15d856508cd07f62a384ab1a86008207ac03500b249fc8f591c30b06168407a83d103b601e403d84952482008421085ff013a151c13587e50dea045a07ac4490b5200d40f682350b6a47ac2c18059238649fcabf85af03fa03d42d485b50d6a045a0fec56109460cb40fe84d08b5f013c86484f108d6433207ac3d5006a07b42d786f50d6609ac1968ccb01ea17fa2d7c235022d162611c862e8a67007c6608ec88a5701bc03480ed01de382221ec43d003d139e35e893289cb008c2728d9904ae36b2272c25504b63c7a22ac34522090dae22a836f06d60d644ec44558b5e54a220ecbff19190f069478000877b0a5c0f343b9884e007a1b8c4e70a5613921aacb8517ba2f540ad889b15d239d21a8c3e513d5000e1b386bd0af2000a18ac6811dcd0a3635e8b66837f3fd47f286d31fed066e2c083eb2056408ca2287071632049435c832d16cd05be276851c823f) (q (ReplayFast.packedGroup 6 0x3cc0e38a0f1f7e02dc21e871d0e8604ca09fcbed1f45027e0bb802500eb01d48f6809f23e10326064894f053e2562064c2b7054a2c5a04fc177004a01d42c281a307ee506c8f6407581da47b2013c3a9073a125a012c02506f60acc191806100da00941bd837702ee060c0be809f00ea1c4c9c682c900c218740648ee71d0e0f5c0ca80271de23812064d4650359027e012837706f60722012c18306460aa41938061004a157c1c09225013e198423882c91fc209b4064409f85520c9c01283810abe0c8c0c1809f027e18bc0ba413f82fa060c26a806700da0834a0e93bd07de16a437d8437027e18ca0bad22505a5027e012838105520c9c0308aff28ca060c04f90c700ce42940bb8483021a0f6a04fc2a9064e00941c0855f244a0184033832302ee060c0be82250c5e05d404f8aff042e42ec44f421795fe456c224850a82eb1984238817505a106b626a84a3238a47e2064cf25042e3d7204fc4a309a614d41894025870e060c154832700c2027c92087130d9a00947fb409f85520c9c036806101920f4431983331de2027c04e40c986460324153802281930e1c1548327035a0f04033806d064605dc1f483c505920bbc05a80c91de2223c17491ff07b2266c1f342ef87820f14030862f0e3238142b381951d0d06b619181ad072e0a4c18842a98552037c159c2b303750aa619182a905bb157c01142b3864e0acc191401f889e007a164c625003d026e1d8809a825f144c097410d821a3efa163c47f13150aee2e79102853706d42c341e783ce11a2135c3df06a509862fa954e849715a425240e981d21b7a123c4ff0d1509162ef910e829f053c00041138226000211fc5cf2ad5087611f8894838b00444d141bd88461ac20dcc4930a5a123a0d6c4df082e0a6c1b9418f856a0abc1518b048273175c5b3934b063d04be2518cd722fe04ec06b4119a0e20f2c08a8381074e18ea086ce7909ba3f8a07bc1ad1ca5032e12183cd07de0eea063c053111902f606380bd156d031e05c80bb163502ae2c1862a80a323bc00f403f88de4332013c201053606ea00ed1350b0e24a2005c3d50dca018415d84950d6a03bc076800b23d601640ab84490b0616cc04c801d0b4603d4134852104ca1bd41d48245076a17fc86d80fb0c6613f40198829071e0bfc01c401d80c2002c22485a90b6a47ac02c80ef2afe125415d83d50dca168427585150a221bf412386b327e2413c03d400b803e187c030801d0b4200fc0c180730c5e3e4400e80610b4200fc039862f02f2145401380ed0d6a3b9c1ff80ab001627e436680511d0902ae030801d0b4200fc039862f0d6a05e477383ff004e03b433a800d0be6034c55d4051aa2e0654702403f87aa0aec030801d0b421bf42cb80ef092a1b9401f84c72896032a01fc6e507aa0aec030849501de00742cb85a10dfa426432686630072156cabf80ed003e00fc25d84c10a220ed422d8611002e1b9c34880f70b62217201fc6e507aa0aec030849501de00742cb85a10dfa42643268663004e1ad400f803f1bb61a8428e80ab00a2187c01c80c701ef03dc70d81671ca90146030849505760f5400e85a1213219342cb86e5013203bc37e8663004e55fc4be93df09f20ed40288616818f026401c80ed018e1844122867501f63b9c2e1884701a60ad450440fb80de01a401040ab80c2125415d83d5003a168484c864d0b2e1b9401f851d013203bc37e86630072009c07686b5003e090c0058611209e4f7c1b583290b1a031a01fc6e507aa0aec030849501de00742cb85a10dfa426432686630ca603b401f824304ca0b24368828a807f00740558061092a00e401382bb07aa168437e86b5007d03de0b581691c29031e00f85b1065102ae1ea82bb00c2168437e85970d6a12543728611071e0914123851d00de01a475e403f807e3e4433a80ab1dc605ac71e40ab8b863b9a01fc675007e19fc779816b1c9500fe00f83290b863e6a013c2bb07aa018400e85a10dfa165c24a855b01de03b435a801f0782436c0d0867507520fd40bc82650c22493c626904f10be3e4433f8f83089e3dea00ec0ed00c202ac063801d0b0a436c1fa8f62803b031c055803300c20f5424a855b01da03bc35a801f19c600740138039007e00440348057023218bca2180f704ca1a8c07d800b06d621742c68f8681f719d42e58d0c81ef007c317824304be19d4686858d108e170c7b082171e5500fe1ea80ab003a009c0638ce3006603bc03d803f23fe092a01fc061092a0f54055801d004e00e415d855b094a031c67180ef2afe03b435a801f0dca517c00b84a7025e1a9464e85b308b615442cd80f7048619d401f82911a1a170c7f8403f8cea00fc6868efb04660d0400c890081ef018400e83d50156009ca2f84a701de55fc37282bb002e12542ad84a5025e1a9464e85b308b615442cd8039018e338c07686b5003e099430882c90b12343401f827100161b3442f80f72a9a0d5207bc6cd03563e8435e8a12807f19d42e54027806603bc0338115021a00fc2ff81b8803b02ac0638ce300c20f5424a855b01da03bc35a801f057603ec2a0859b1a86426437e813900e6019c0be8421096e3fe407880f7037206c41d48243001a0ecc33a833b08a600742138f7b1b5237b47a88fa51e32009caf1413987aa0aec03080fb0b361bf405580c719c6) (ReplayFast.packedGroup 6 0x160c097849885df037c5ec40dd856e037202fc05f05de157c17d432981be175c18f807f10864b6c9a6838500860fbc5ba42ef80be060c17740e98062014c07491f11076453202fc05f02650c4e01880350a41017e02f82b90375017e02f83130b42037c28a8b670a2e060c0bc803d21563b4c6eb82b9087a32f45fb8af3290212841f18bd48627037c28a8b67007a0ca48558312865310f4105425d84ba29fa189c0e50b4237c2105ca0f035e2a0202fc093007a05e40c1806b0a2e145447380df0b3a165c02f80e7217e41b489791150aa212b49a186870b5a16d422386270a4a368c6e3405f8416017c87c8446862313d413c42d385a62fda186d50723e234e49e043059fc6007c7d742e38706004a150c6cd1202010c15089f885bb0b8c09042c9a70a4e1ca0d94c9073a0ea4164886d12c50b269c283ad07524e1c0a085150b0a014c412802105920224827809f08ca115a01ec03d05ba0ae417fc2a514950b7616e82fb8562008a16ec03d22260a9415b8a1a807b00f415882b905ba101201ec2eb00790ba615c8bc0807b00f4099417b806e0aa201ec03d02f6004c8f2403d81be0fdc9c292db063e02b42c2819f0c5e0ba412191e5079a498c1548d4f007a10c423a8cb485d30adc158862f161e1a4421e8ecc8417037c105417b815a05ec038813282f7006c17487930b0a0fdc0d192c301ce0bac0bd86cd185236dc15882b70d862c1a0bdc17b05df168403f42eb80e202b2174c0df16ce175c9458b1082670ae409942d387722fc2168c3830c5d0b26041912f185a0362159c91f06b2249a153c583219909fe01b843704f716a4224405b81b6036402d95b484f3463c1a0405d80ba127212eca0d035e24b2126c43d06e1066e0cd8788844b1af418f41cf9cd63dfc26e8f8e81470b041e8957f0486028c92283f3039e0992107c4232ada23fa0f5c5270a4612420f2c061061906c61e4802282eb002c38840d3887a09fa05bc583016d02f611890a6816f166c12840258cce09e2009c02d070205f401281772b6a0dec0c18347016e033c06980bd14ca28145358a5b0d2a004a05ec025005a18bc05b80bd0592033c1c0817d030605dc06986612b6a0dec1a381750d323f820baca7514222ab42c094e681a7158481884a304ba0cb205ec177004a00b405b80cf070205f4ada837b068e02f434889ff0b02345450f40bd8d2640c406e40b78d2200b40c18025016e210c0bb84950c5e47ac086856302720c7c4998657162102de01688430d22009401684990c5e05dcada837b0306034c29280431d0a03b47018195142501d68f586cd01ed00b6012817700ea18bc05b802d0306126c76a40b78c5e00b411280370306076405b84992b96093423b853f017a09a465a922f03ca09ea05eccd303d502de11280370a1e076405e802d004a060c0be8067016e03bc2148437219209a440f80b10b5217a42a384a70c6605d4046820f2a4e3a4c0d88b08849b08940ec802d006e1264ae58477049a13c4153424d8306009401680bd044a12642b185a302ee47ac5b380f708ee00dcae581d9085e093413d82a784d207aa126c4bd049a0ddc366424da45e163c0f542258c5e02f4016818323d60aa205ec62f004a160c0168177030605f404f92e9017a00dc11281d9016e11dc91095cb1a5e311c21c84f1095216a40f582a70e2107ae40f8e9316120ae44a440bd830605dc012809f0c5e160c016817d05520164675927f23aa460c22493810b52306405e806d016e03b421087050032256c0f5824c82af3a4c58240bd830600b431782a9230601648ea819320a654b46e7815701790aa610b8ed4854f2f8413440bd80323a4c05e894a849b3a4c40f8b04844b00dc2b542179d96007c760420da5d2027e29b8c8524fe241a016c09f005a06b410682b51251083615b81ad835a27fa0e4ca83142206bc49841c789360b240d6c91f035e2882058c5610f4900b60c18177013e00b40d680b10362071c31786910e223f920e3c00b0c5e1a448f581c9021a43e410682ab15762cd459981c707d61fa2106cb6d0cce10f47e641c996720aac5b840d3a3d60432058c0b1004a05f42c1806702ee060c862927f23064e046428c19039102c6012806d0b0606b404f81770306141c28585470956108407780ed0c5e18cc0ba808d070e093436386730d22544c06980b10019071e93a8aba835b0ddc0bb8183035a071c36680ed0522085c15a820c842f1b344fc86911c060654742420d9456234c50f41c7a48218cc0c1806706ee05dc112802d004a01b42c1809f01de03b414881c924fe3544283854703fa05d40e341c9830605dc0778633005a01b404f938105d610840ba85a9038f07ac05882d308b106b6033806d013e00940bb8183035a160c920863301de03b40e493810842071a0e4d27f0a0e151c0fe81c782ea544a0d6d1eb06ee1b3404f817703060a4424d810d1425040e29c810282eb3bc4417402d804a125401640b7892a0092016c18302ee00b404f80b682670adc51040b78522414c022402d813e060c82980b7005a18bc24d8db101c237ca05bc09f123900b604f802d123a00c40bb8183052247c4022c69124e900b601681af144200c40bb8183052247c41649274805b00c40c1809f02ee05f40b1829119d611dc8f880792b96011424d8fa71c6a39e46f98f57005a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c103829c833b06241eb83f1040e0804060820900c2079418d857d075e4a4c40b8779033a157c1cc8267203a0c8c0f9835726aa049424683da833b030410482070402008c0d8824105260c8c80e816d039614a49a94189818208240c482bd02da17d410183930b02064c103820103d64a4c40a880525520d240f38327033a070c1cc855f023106760608209040e08042c092931036409440b8779075e0c64139819c83cf064c14b81e68313064c103820103d606241018061077a0c9a0c4c5810312064c0608209040e08041f083af2526205440b8779062e070c1cc855f004606c41cd42078452081c4019023018208244a1831a845317d41014207840e08dc01142078dd60fbc2dc83dd02d907ae060820929720c9c103820107820f5c0f5816d26b216941cc41eb81820824a5c8327040e08041e083d707de018410181eb036233ea103c2070182083ea5c832700c2099c1014207840e0f5c0f5802329720c9c030820303620304104827d0635081e0f5802307e24074149832283d752e419380610406030410483cd0abe0e641ad81eb07e20f04a4b8407063608041d78267098609844a1848d0646205c092841a83d70304104855f073216941eb40c18bea030410080a508cd030610782290646081c1018697162a1fcc3fa87ab100a0f5c33b831b018207aa114c3ed06f20a641144207840e0c8c1738061014a4e34101901b04020f6c0b683650d2e2362173c327040e0adc1914003826e05940014229a0ea008a107d01b02d9070e104812707ad02fe4c88399017e03ac4ca81bd2b6a0ac4069890c81d70d3c1cc40bf873200e424a802312160e640de95b5007222ac18f897f01760d7416f80bf1332149c15b80eb07da260480e8986837b26540de8990829f056c6b483f1029e16146ba41bd887a497c0de88990cce3f0c87c8bc51f8d06f621e925f1f92049492f843d0452056c92f83fb0072117428f849517f204b46818ed31be2083c0de8daf038638ca114c14f08ce15dc66d80b50cce06e43d7909309c2127c7ec80390ac616144ab818d0cea2de4840939925ea422c2e286031faa1a047e740cd87de090c1e6914310ae511c06694f720c209941738228825b00e420882fb25ea308c2e688df025a100448d412d825a0ae4486412d8786160495e923b20be02d40928347025a0ae4a40841c85f719d406d81c1101e3842177c46b097d04b60968917056a243a170ce210486195c1ea86550f350a3e1ce91ac84cf0ebc18d820902da1a5c2be835084570c6c3248200844b03f49ef41ef87e6090c99a41df9bf6372c26e8dee825b0adc4f340e995060ee453f40859bd637bc00f8df28077017c06f803b01ca039c027808501d204b40a2c013006246c2096c62f0d223622074c03d01be013c8294085810a013c06f935c810b013c01d80e52972017c008800500a60214090838100fe1c3431790cf28324542042c05900be52e402780e90d9a021402a862f02131a4408640e9828a56a2042c0df0bae004c03f404f810a013ca5c838500fe1c3401d80e700be00f406f8239060203a406a908701bb36846da86d51b6d035683883cb074e559c17b8115021102160278233009e52e401d80e500be0e1403f83010e1a379c6f08dfb0daa0c2c2928df9002a0422027c03b01ce039402f803d01be035441d80db1b0e035441d803d0076021406e91e301be036c33a80e508fa013c6ff867d1c01013e06a8085297200f402f803b070a01fc9e5806b1076037c06d95b10ac6077c027859b0fce11bc2a880e51bd6007c6f78c87219d035e6d88da7003e36aa06ac38501ba04b406a83ef0e6a4d8c1d0828905c20a1a06ac38501ba01ac0968085009e52e403f870d279600ec072805f007a037c0f7818501aa036c86786cd09fe50642c1813b01ae02c206ac11722a21b3427f859b0b3e337406a41ef870a021401d80e500be00f406f828f01b64542097cd51022d03761158085810a20ec17d4085a9720e1403f870d275e5034042952115fe41c41e58115242502161c2805f022d00fea908116807752e41aa803b00be02141c2803f06b2010a01fc301070a1b3403591471aa24f2c06f93af025a00fc21c91db055100fe01f894d03dd0216a5c803b070a4f2c03f870d00be021402186cd1aa2506434291b50b0645742b084a32802181408a84d10b5e08f2042d4b900760e1403f870d06aa017c06f86b901ba021409783a507960cc4330412f870a01ac2c1807f0e1a101c1d683312a4250342f586ad095242ec28240dd81be0892042c38500fe1c340358109218a17da01dd4b900be021402180dd019e00ec0098353287e0d6206ed4b9010a11e4194403b86aa138ca5c8561079a021402f80df05de160c19684a30276004c20383a907560eb42a8812f007502161aa94b900be037c27186cd1aa24f240678ca7007e426c04286310702100c06e8ef6810b138c1e68013080d00fe36680cf0b06158494484a3007e15347a68b4f234500fe36684a32512158406785830aa20da41d383a908060ff401d803f08da08c201dc3cd234648b4133808512ca00ea1b4c6cd0946160c2b08551019e3544838915d101211ac32d43558672017c1aa863106b20c040214359a0ba3b6a1aad4b906720fbc96d907100be2bfc8da908706a7010c75a86d71da90ce61c280128663) (ReplayFast.packedGroup 6 0x27c0a186610e1a000428a8583092a050c33085651f2e024c04c807300da00b4090854e8287000428a80930223087c95a409f800214540a3820c811b027c9748147248214542c183771a52141c2a385490a9e0444046850b0d8a18540a180730932078c7db871083c717e411f4143858256946408711047e2f8415d408d86ee0b040a18c9303c60084614850f0119087e0a385150b060ddc69485070a96151c285820d0222185492082f30ff2087c1bb8675046e0cd419780570a3617fc2039016846f4fa464083a90e2218fc34d41d386ce074a115c16b02d238cc4448e768337066ca5542298a22160c0a3821d982a56a2109c02f0c5d083e28a820c83cf01540f3420981da2b02103cf911efa007c7c24203848631741434201887a3f220fdc43d1f7d07c62e08ed883db0f2c1bf901d03b6559c28692aa83d711ac02084bf2aa1079e2b08077068a14446a441df84660a22081c1df0c5d018603081030c06077e0178626820718bc030d1d700b61a4403085a11ff503d6117900881bb11242d491eb01de016401a923503da01ec07a92410a2a040c210406180c21c3c7fd405b9f523f7400f8fc0809f0ffc072894080933c9436a8f26805f17842ef85db0b5201241198449005e016c1938499009e0374a4f8c7b03be165c2e381a322322d6c06d81e18cfa3f647b68f391f76084c70841df809e00bc33e8b791fe10376024805b009e00bc11d85e101b9042e33e8ff081bb446403f867d1de63e6c79c83ff04ae254a027c04900b60c9c24c8233047617842ef85db0bba1684085804f01ba176c2ef85e104760124119805b09320c9c2d0810b03d6013e19381f3009e4464418957712a1042e024805b064e168424c802f046608ec2ef85db0bba1914085841503e6013c88c957712bd042e127823301bb0c9c0fd901680b7016c0778d59005e08ec06e85fb0e1e17ec24a810a81bb016c0778d590bc2176c29785a103bd016e0778d5901da00bc2d48449046617842ef85db042a016c272838b1e0e36746ef860108c2096c014876680b703bc011825704b6365a017c0490476176c2ee805b005e3fa42d0900a805f176c11d8049046616a4224805b005e037403f85a103e6446416b8fe681bb08cc11d85e10bbe176c07680ef01ba01fa017c5dd0bb6178411d80490466016c01792050a7616840fd901701de077e3078022805f176c11d804900b600bc7c485a11f3100be2ed82330e2200bc7b4827104ea454c803402f8bb6177c2f082330b52112410a8f691f723f5479a802f19cd03762d0860f1f523c8c7e08df52b9a3d6202dc32700c201cc12487190aa63e62027c1f300b5012606e804f009208cc6f180e51d5d0376027804901be12742d082331bc20394752404f809e08ec2ef85db0bba01fc06e404f816a08cc027405b8ac6016c044c08901061202017c02f187501260f8823b0bbe176c2ee8049009e446403f80dd1c1619f470840dd81be127490284990ac6014c1008585007a168cad7888d236e0784a20851d05d24e3442f8f9e809f16a411d844901be127424c85630bb616842cd8203009e015406e91ab1aa217c40ef813881bb176c15282b90562292c0f38022809f176c06f849d040608ec2d08dcf22320a2c103804f073e0e7406e803b067a0cec0a3815481bb039c4468db30cfa362a027c5dd0476039c994804f1aa2223406e420783d6555a101c0df093a12642b185df0bb6014c100803d158e037c11d85db093a17740f981fa840344bc85f848083f744643888859073a41620f9c3ef080e446482c41eb8a761c42024c1eb0b5211240248b790bc2177c33e8fd91f76084c79c404983d6039411d85e101be12742ef85dd042a16841ac80431aa2446418180490eca19f43ae8ec508263a7a0f5c0e50b52178422485df0bb60ac47618ecf2b9a3a7202ec5a100b9079e14781fa83cb167c45b41d38d2e3b1a0e5c5a10551070e54281ab142506ee2ba8647004506de1a18278811b0ddc160808d105e0ea41d0942b02e64ff20d8c6bd25f6067695086da820b3da470590071faa0414745418b85ea045a0a6c2c7023a2f04714410b83a6008a060d1351251027e000859d013d029e50881ab1505027e00085610ac610a404f80010ac6042c01c901b0b9e4e3405382d90aea167c7f28fb10c8619fc00f8fed1fe24ed47e440a78182000204fc10b000215842e782c10a7a14d429b809f2386053428280a728160cdc36386c5117250dc10e943483130ffc074416d9c6e05ac7c4410b800214540a3809e8183167c76f40a78a6a14dc89b850481471a44370408f887a1942000c0c108ce0624011800107a2029c0dd808f0146076c86582be8147028c1994001818206ec0b683610182119c03080a703161c5400081bb0312008c15a83230c360df4a504001800205b406081bb073235841af80a700020f5c18d846700c2080c0c48023018206ec43e8883036e0802053c0c103760afc06081bb08ce018410183c304120c6c00083d70afe23a41cc80a70312008c085820e814f0c8c06082b50375023e18d846700c2080c0c48023018206ec04780a708c60d32000c00108cd062606082af03750306060834700ba01fa060c19d064e06241eb83f1040e08040d8901d02da0d8c0608327040e08242af9497073220841ed822b1a4e45241a641b1833a)) (q (ReplayFast.packedGroup 6 0x128c24c820988d60cda0eac2f10cfe19f47e541a7822208a46618141270a25cc106839d09460754388418b8392097434883b91f4d04460d38031022249fc17382290032062c10b820900d64754038821902ae09e40df8449043607243e486911f4e38d425a8fe10dea548210dc353135e0b8c9c5421985ce08a400c8498842f01c4173822900320e140c28c2109fa024c0748498831701c417382170a92151c10485370452115c27d817d2306062c11e421782e60b9c1148508841308a417384a306ae05cc60a41f780460a6449141bf985a0b2480b41118222069e018802f0452189c3038fa3006200bc31386070286180c11480a502e608cc11d8239042a3d4c7bf8f1b1c623f0c7e38c370ec607da0d2c34900c7055c24c40318062018c009822900aa014c02c8057270e02340d281a71f7d069630c8217010a3dfc73a8f53036606541108ab88063004c1738229003206fc01880350066023419882091e1606947bf90970c323ad46d082ed123e03848298de6841308a400981bf0066061404680350412425c28191c304361a448698219143e0c2c7f1421ba1a63c8479382210616287a104c62f022308a408841bf85ce08a400c8078836721ac73a406385ce08a400c80631a5e4882031c4f1048a0b9c1148019036600dc00981bf1e3a3c2474b808d031e47c403c8063184209bc02b8e5d1dfa06541108208837f06fc21282e7045200640d98013043a3acc01b818f23e201e4610826f1bca015c73481951e7e040410d8d9f01c224e2104c309157106fe12282e7045200640d980371f7e2bbc36c8fc4836700dc02c807883233f7c8e18fc2831f001c0078078831338c4716801f1c69046600f8fe481ff155c48e40e982ae064482d40dd85ce040c0a18d788163128c1ab40a58206050c66a407385be24ba036c00b29a61b7201fc0730c5e01cc009801904e201fc077806d0a1e09f403382e7052615142a185410a7e029413090b301620374ad2803f246a51ac618825f0842350c1db9522807f1d0401f800b19f20f4426b40dd84fa098410483f30c72429c32e40b18bc605540df40a5803209c4036827d00ce0b9c85e809f086e2de43e4409f80b61a047f2401980e6004c036806704fa0064013850f01de43148c184490e0a0374130874104d200fe0c78b0905322c5a013c073002618bc19a801904fa01b4033850f01de09fc85e844924fe03742da85a904c209a401f8335064e0464357401984fa01cc03380ef087e009c14b833300320a1c31780a50f92197c8d1854706c9006600c8073002606cc05883ff013d02c60c48f8703b21a047c4409f836601b413e8027016203bc039809f03b24324134860f01d1027e0d9802700da09f4058807301fe03a45108223013d03fe1558a2081d32db45b88b09044e07ea013c073002609f421481890032009c31783ff0bf61a440748fa6804f01cc009827d0852062407f862f014a009c3e441899efe3ddc00f81a481ff09f421481b301fe1a447d340ff803209f40c440e39fbe007c7e140bd84ce0ffc05e83b9166603fc155828b16d608b41344027804e197a052c06d00e6143c00980670cea4494052941d051d02c61af84a302e602c2013c00b01de01b4039850f0026019c03f9075079a038c01383a7013a26ea124c3b91f49088e111924b049256ac1b2c4a70841088e14b8115253207342a38420813f088c1138f208003027c000419b83360002162c2c50001037606e800083cb079400042eb85d600021b1d2050001079e0f380008397072c00040b7816e00021b0d0ab00010836106800086bf56a4000435d920e0002058c0b100010d5e9008000854f0a9c000414f829e0002164c2c900010d56455800086a31b9c00040ab8156000214ac2950001052e0a58000869f255c00040cf819e00021a6c51900010d269748000815b02b4000433b9126000219bcb4f00010cd645f800086674a340004331904a0002197c7ff00010cb62fb800086430c84000432991e60002193c80900010c8e3998000863756d40004319882a000218bd5c300010c4e96d80008607336c0004301995e000217dd0db00010bd6944800085e74b0c00042e9a3da0002173c58300010afe2cc8000857b165c00042bb8a22000214ec51700010a5e2b080008527161400042878e1a000213ec495000109e62d1800084eb167c00042738b3a0002138c59b0001055e2b18000817b2cdc155829f16de02f45cb40198002006424a807302ae07648fc8ed70d023b52133c261240d055e31782a88033470c000849500da01cc03380010a1e03bc8eb918308921c1413080dd0032207c134815684c3256c0058d1284af0f0433a424980021584633424187da408490d41478626032a04dd0f9013504463488fbe813f12ac483408d8002027c0498111028e160c28a859f03c634a42a792ef120e00cc046854708ad08fe317837d005e087a107c20f000108de7d68fc5003e3f82114c5150001087e0a185310c4d08767c082451ee9078e1be8012828718bc0178970822300040a1934d045204420a1c09f02861c42088c0010a2a024c08886608287078c0008515013e051c37a86f7093208740ea8143043e4e2c224890683ab00dc0ea421f8956078c0008515028648a401881210a9e0df40a2421d845200020f1c0010a2a160c0a3821d0002) (q (ReplayFast.packedGroup 6 0x27e33f8b7900ce084c03d85a9200e179422480999f76007c7ec407b8d0219f47ff406796f216a413e805d004e040c3e4400f96f209f4109800f00ba009c3e4400f84f616a42d6827d085202642d485ad0d9216b42d4821300ce027c13c811b01d60e8c1ce8b790b5603bc13e84ed09f2354445b81170346116c007807b28f6029a04fc39d16f209f42e78273013e00fc32f80ed01d60f3481980a680cf084c5bc80ef04fa048c084827b00ce09cc01f809f01d617942f3865f04ca03b41d49033081a029a084c5a90b5a026617386c880cf09f421480ef00ce10fc04c85ab0b5a09f413c840d02120bec0d189d312fa22da084c5ad0b52084c13d82790212046e11486c882132de407580a784fa14cc2ba80a707723eec33f8fb280cf09ec04c821316f216ac13e800f000a116c21a8279081a047c076806700ae0a2c08484ed11fa22da04cc5ab0b5209f41d583ad01320d0c85d95c70a010266091827d01de0ea4674865f075a084c2d5809f02aa3544276822909f20264192811701d6046c2b986810ae1048e2d585a90b9e048a084c1090a65027e214809e82fb09f401b8b79086d05d613090b28277460c101411f800a004402a834c822f0af41398007000a024c22d9532822703b419f41118b7e044a086c27d0aea190c16c410981d609f4053806d0aea170c1244101853a00fa071c3c10d3e044a065c12b024e284a04ec12b0252281a036c1c3087a174a027c1790aa213cc07e835110d2133a013c05d009e009c1438d130891013e01382871a26040c32f83cd24d632c4320806d1ade01943658499052a03b48b0809d01f6045c28580cb05aa013a065c10d027e19fc0714027893219040328cb104c2040401f803904e205d407684490196009c0f2806d216618dc037845b0cba005c2d685e702120d3417d835107ea5582084c1110a0e14148b193de81eb108c88240cb80ba197c4ad824b0dea0c9c364827524de129c26a84490cbe0a1c02e895b256609c4065803f216600e41a881a10221032e02e85d711120422013c02702021262013c54b0a8e01b402e802712b6197c143849901da42cc06582e905f6045c1d4852a819700fc01c82a90aea029c1dc8fa70cfe3eaa013c02704c2126200dc01b1efd009e02e854b00da09c404980f5050e35bc93581ed0d960b2c06591610932009c07780ed00de01a418181fd044a1a4408f40f582ea1262036c62f00ba32c424c8261007e03b422480390d5603d401984d9069a01ec02b945f28161a441af806d050e42cc088406d869a00e4130865f00da4584088901b0d9a047a07ac05d0c5e1264658826108920aa40768085007e00e407782710276112c01a86911c6a3c840b580d71f7e3e9c7c382552b9a03d47ab413b8c5e0aa404281a1027605940a2ce751ce2007c73c413b8c5e38d424d81951c2504be0d78a4a822f09c400b80fd26de0792088c1cb0ba6070c21e8fbf0cfe3f0a080c261020502ce17382971a91007600e8c2281570484024843d1fb1021e20483ed204101263338120803300c421d822902ae00042518d3306be0cb4049811080030b9c1148019011a000419a8cc30092186401d80888093000419c804904520b9c00c8031011a04046618173010e01c4049801b0156126408886d7060902ae0468001007608a400082e7003202346618335011324dc4988927123a1a5435f819d2619021e21d862f20a60514154801b010a1a446d880e105650126000808d05ce08a419a803108760d7400c84990be202cc0528cc3020200ec02491e505ae013e3488fde8093162c011922900b61914a148045128d006e7c3801f1eed004e173822900320692000c101011a00c421d82e704520064000829104da02940a180dd020618bc0b980550276050405585370c0601c424c8c210026010c08b80890e221bd41ac40138206180c05280550392045c31781030c06037429b81430b120a44043808901b6077c38883a7073a1bd417b81e900920ffc52e8699059e38ea000c2e704520064080808d006210ec15480130002006c0e4812103161a446a281571f4e3e1c13c80b302e601540978e35229e12c425983050a0a12a40c7807102fa30840278089050a46142f191e30d65013e21d8613010a4614242848700b60ffc02780e5032e008c4b3825904a60c1c141418f8242507482995171eae021418580bb124d02ce68f835c80370b9c0a080b280030404018843b04520aa417380190002063c0d3801b270e014c06c41a78876048482981c71fbe12240424121841624ba000c0310876040411482a905ce006400082eb0d223f7c0c587c908f636c40738628800301ac0388031087608a41738019011a05f40b9800119e604848f1901682fb01ac0388101002600c421d822905520b9c00c8331030a036c09d818b18c6405a009c031087608a415482e70032023491c82e302fa004ca438071037e04be0e48691046e38d425a8fa6822f318c145901682230b9c61084ff01d10406114803708722bbc122808d006210ec6a89239022d00c61738229003200c4038806b011a04443b08101041a0e14122843915de04ba080c2e7045200640d3803100e201ac0888761041a09142149311087216a422481570202024c2358ca5042e036c2d684f1011a075483e8285247208f210bc02118c6276c80b420d85ea) (ReplayFast.packedGroup 6 0xa3c144807929ee2de40f98210811f00ec19c91e50046000401f8079046607fc36684e70d223f8a03cc2ab123d00ee000803f067247ac04783ef080e0e8499a803d019e00ec06f81ff00f24884829817b01ca021206fc001007e0ce404783ef007a00ec12090f92865033e08191190c124daa047c03f007a19d404780db1bee039476c4001819e0004018843b04520b9c14b801309460c741af81731a490356493891d01fe4b1a047c6670cd22942009c0d50026024c030808f08620a740058115052e0b8c0c280df00aa1d84138846b08ee154426484a7200a00848f487110e6a4ffc06d40d5811e018423a944280270b8c14b829d00160d243e8831f0602004c8f5807f01623b7a009c08f053a002c16880d5002647ac18087d100fe0c7c0af80ab1dbd03560478061022a0a740c280df0472015417e8761097a0822047c115053a0a5c1ab84d50a7e1aa413c82e3011e18bc11c80d50e21023e08a829d052e0d5c29f827909aa1aa404787108163002c34881fb0241023e08a829d05c6061402a808f016247ac1ab853f00160414087901b02c1043e14e83f1064603e2086c71104f1042e50781a9125d000e34b83c70005042654081b5125d04165b38335063d038e0718fc880230a4cad78077034200441a841018a4a016a07ec6bd00b503ee36680f98d7a0192078c00b123903be21480b3857602ca076c85f029903ae21e812081c704647d840df801600dc8d840cb8ce224c202fc05f055902be5b380af0085027604e802880db2e7456382e8800b00440028439086a16b4235806c8083193c02040c584563e12061c23313ea0a2a05ec29318f902be3058e5a814f00dc61a409f8342068c1fb941a813306340058b67003a31c45858c9e812f01f402c8813231e354a047c297021e0732045c1d114ca1a54535406f80de1472040c2c1231e4d949f4407b8352284a037c29d00cf002c03e4041812609cc15e8f670082131423584b9116e16b403380f9045212b2036c4ad116d01a60f5845e80cf0104ab2406180161262023d0bd088a0044a92402b805638dc02e8e4680570a5c0b180610576019c72b81671d72002c148813900fa3b840958215045e08d47548e9d22e600ac3b2875d1fa61f6c0238d9080cf01840b2805d1d15018676b81651cf5016e030806500b601747de801f1fb501961828fc680c3075c02dcfe300ba400a027c46d0b91011e12780ae805326540658a76801f015c8fd400b801e09f400591c3089247ac8eb826105761f22005c27d001647e401b81d9086e00a45bc8046805309f400591f903b201743e4817d001709f4014805d004e00fc075804f00b61f2400581ca809f495488c800f0052018402e827d004e03b4077828b009e1624134860f16aa2d5c0478b5280c30174025404f8052017407695768097128c06e402981da00a40258061008e022c08186090222003c0238291012618bc089806900de040c2d982bd053a019417a80ed052e09f403381590b2a013a033c1030c1216a410f810480c309f413081030052019400782f501da0a5c13e810100c20a4c17d83f5034209e404983451ad24dbc0274061809614cc030800f020203ac17a80ed00da0574033801f0cfe3eea033cfff1c0a12242fe40619f9e19fc7ec404b805209f40ba8060805303b40149119009500a6320800f095e03bc06f809f1b7a38147d9808104b6118401485d1085a025a025c0ed00f6040c2c4860903c1011e071807b00cd003e0239119001e09f41308103008d003e007805d008e00fc07582910132012c76b867d1db102667c5867d1f11012e0b5804b0cfa07c48e78e38809705a40b691cf1cf5003e13e800f0866011c077804b0cfa37147798fbb01da0a4412d846100fe3e6c1ff80bd19522daa025c04b04fa003c219804701323bbc7ea8fb901da0a44705807f0cb212241694099809609f40078433008e03bc7e88fb51b7e3ba407682911c0e01fc7c980bd046608e47b28c3f1e5d022e0858fec8097470c023c099014e011c025805d23ae038a025c047014e475c3e44047814e09f40078433008e016c01f82a901d61f24005c2570096043400581ba809709f40a58674808f029c04c805d01c603b402e82bd04e609f40078433014e026407780df00c2095c18a88fb1b7a3ecc7e78e0504b6118401480810096025c39780c3116e4e648718117002e022c07e8e87032a228c567804704d208c416e8e40818703bc02e8dbd01be03b47028081012e1cbc39c827d0a8e0314743819511462b3c061871b1a860a7c07880fb157903f600b805d04fa05e422593df01d651ec2ba40c582f213bc07e8350814f09f4130844904fa003c219864100ca029c1308027013203bc06f8fff1b7a3ecc7e780ed023217547028273057a020424482770096031439d873d0e621e8422184db021219742dd8637116e25f4364887e821303bc04c827d004e36f40768e050102003c2198fb30052037c8e9409984fa003c219809f004e098405384490cfe0262053c27d2086002c8cf409f813e1a04030409f8d02019c02e87c880cf19fc803400f81de09f45bc80670426003c053809f01c701ec7fd40a78bce178c18c8d650cbd003e5bc8067042601ec00785a904fa027c7ff90031ff6038c2f284491f663f3c77380ed0232029c7028039091208a40bc8afd1d0d)))) (q (q (ReplayFast.packedGroup 6 0x85401791d700b222340198ee71d5e3a8c779804d1b2900ce0b28e410cfe392a017c53302ca026c7194009806622b400480b300c500ae0b1800f00160014003802b006622b410381690a6500ae0178006801f002c003800f0056058c03e823b005f00bc0b381691c3d00be3468ebe8057002c013807d047601fc01582bd00da01f411d807f025a00d2015c03902ae09e4149802a801f014c007800b00fa08ec01995af05d201fc015c12d1221003e005805300fa08ec0178239006622b4ad7800f000a001c174807f005605a47648ed31d5e375c75195cd043e0ac45ff402b80fe3afc7c28f4b1efa3c546f495cd032a03941578940800b002c002401180be08d403e4005800a00dcad788af00220764174849902ae09e417381391dbe007405f8201021500460ec8037000e00b48be82bd115e01041b180a7007603bc01c91f7219210d403a8011005604a46b18558807700dc016807700ae01f410a82bd014e0104ad788af22fa0764049800708ee013c01d8079185631b465b8c5102ca0384485407988d609cc15e802d08e605bc45b403b81260af4016804100f212e42d485ab0cde40b400b803b1ffe1b4c80840799a8231b465b8cf71b0603cc0b28134809f0af40168143048a0a4415d84732796026200fcb67001b000405f4007800e3a1c00691c31ced003621d80071d0e0034000802d028601e2006ce81000e3a1c033823b1cde002c15e91191cb601fc74683ff001a2e74061400780c2002c6478c911d0200b415e8e5b000e39dc00f8e7322fa00dc23a84b908e6029c0338e8f06c600742f6808b06fe102a003ce81005a002c6478c9123ae016445691eb1d1a001c18b804f0cf63a2a03cce7700163a442858b6709ba3a0201dc095200619ec8094035805a01f488c80c3202d00a60fc8ed4802f1734333810a80230044005801d1dbd0046016851d0126002400582bd00ba007465b847309310026004805d0a66002400d800b005a0074014801700120af4016806500160fd40d18011006a01e2014c6cd0201006e004806500ba01fc1bc86cd01fa005e0048273005a14740058b67063e01d409c831309760eac01d4009801600245b3800100ce175c18f83cf081211541a780290289002615480090016005c00d8067017e244401c80911846055c0f7829304f20b84388401b85e6006c07280e7015a021404180d68037017c00d83ff0143002c0008928802f002400580a10002017c013801b07fe02ac59e8017125202b600580e5205e0212055c00b0012028402f801b07fe000401e8928814302fc22a8091007e308a004c0ab0016058c0508067003606240b2814500aa01dc00488070312058c0b281450142006c1ba837913de03e2055c053001646dc02b80ab006622240e280e30396004400e8c8101f502ae2eb831f038a1f44a2540a182d6062204dce2f003e3902047c0c5087a042203cd16301f901d65b38319063d01c6083897e80df48ec4a0406b923225ac093894480d30d048ac869d013500c6005800100610196016806e80c7512c8db405f82ee009a029c173004d00c60e4834b024100b60bc802c804f009c21d803123d5009e0028093005a002c013800104e209d424c801916ce017c05880f70396328c029818503c61b3202fc00b093200640008b67000a09c4049802d004e186414891190c5e040c2c48143030a0854038806b046617bc0c38b8701ee073c0348121027e10f42ec81910366164c7e3866b0cca1aec2d3405388d615441779350805b0174002402780160a4c5ce8001202e009c14982e900a6068c5ce8001000a036405082310cae1c42013c293173a0ba40d18005004e07d40008231202d00160168005007f0a4c5ce40058126002c016820f00c2055c01f805f053a060c15e806500ea443c82280632442015cad9800480eb083c0a191eb0a6501968f5807480c721c4a3e934301d1017e76f820f23d600040058064807f083c8f5800100162d9c02f823f223202ac000803f16cd017e10791eb0002002c0568b66807f017c07b402d801601e401f808f0cea00040168edf000201240318f9a811f01e4000803f041e2d9c14e862f011e13d42658155221e02ac299408f807e18bc000802d041e2d9c04783110159023e01f862f00f20004016820f16ce357c04787412a5a02b6348887e811f06b40c04079800200fc14981a305d20e741d4830c80c70ffc064403f841e47ac031818302fe0a74107803f00d600045b3807903260a4c17981a30d9a1af41d3839d1c9e3e847488fdb01e6023c43f801f02623ef42b78ae1221d023e7d08e4f047208cc17b8f3d1ee60ffc1678309177101e6107803f00eb0004032cb6701d600043488b670d7a3f6c0a18fce80c7083c01f806b00022d9c031832f0cea42f4055403f80ca0df40db8065047e00fc1be8185055213343184065807e000403a8b66807f0d8401f829d00ca0554887853280cb0004057403f800208fc15082ac8077126415e846d116d0006000805d030601fa000c001007e0ce403f85d70076019403c82f324360f3401182991276034c4ae4079800200fc01d833900fe01942eb82d701aa0ce401f803b00ca0fc420383cd03ed019601d8339007e00041f78407074201e41818323015a139c4638037019e019203cc33907de101c1d0803f00764794011943d011e) (q (ReplayFast.packedGroup 6 0xb6004800b126615e4049818d000e055c21e848b08a215440238fc2804b10f4a26866710321c9c0dc40178012002c5ce8125000624cc0058579125e24c421e944d09425502003c003002e00bc012800b07f600b40038b67271a10740228035821200d4493404580160fec20e8919122a00d6036944c800f00d4003800b07f60424333873704d601344934025801600bc00183fb057601144998025021100be003800b000600bc348836d125e0abca268023102e3bfc82b404580160aec499802d0096000a017c00b005a000c01782bb12660114025c919004b10f435e83df004901160058003005e01141e182bb0b6e24ca022c00b126d00be005802d1216000c1b6802e8053002c4974017801600b4485800b01e2000c0d5892f00ba005a003c00b005a242a001c00b000e000c01489330d7a15e44b6866720ee034c40b88191282424c39380bd024a01d2014c007271a002c003800312da02344a0802900ba030400b40298016001c001894112da199c046801d005240a405280b5008900a6005812502a601ba001c00900160fb40258933001a1af402c83350d22406c0148003017a4f940cf812500ca25ec535836700b5019600580090d22055c13c86bd026e258421e832102863efa014c00b0d220fac06981b1192e25ea001c00b12661af44a3893d00061a5c0148eda80b3012c032837900ba01fa025c04b0d22017400582bb0002340c00284f9023a30cc72081030c5e182402c404b8012055c13c800b0002012c485406b8016247c452806880970a1c348901b00d6012c005800106f201f2025c00b00023e1c025862280d7002c3fd405b849a1f0c051405386b60be200bc005024a3ca2003c00b000e005c49440438d22029476a4017802e0004348804900a600ce019804280a7002c0a18e5500d6199c5b28ee280930024005812522ee014c35f804303ce0122029c00b127e3ca44b5404982863544226843900a5005e000818d063601ec34880330086050c123844d1dce08240294007800e012400b40518012063427986ce8093002c493800900160f9418180b507e20d3c18d8001031a055c04980790092053c499805124be1b3427386cf1042016c228862f11221cd44b040498012002c04983e5024a02d4000815700f60124333889108a2154427984ff09fa56bc563888900fa031c01b91e50e6a343c61986611022162c8598e488093002c4bd8049123101ee004800b03cd01e6005892f068e250c036c8170e4a01ea00bc00b000e259c00b896d1286205c40c90930e4e009c00586670afa04940a080791265005e005896712da250c40b87250016020c4b340078016005c003806d12cd020e20e807b8d224b8a036c00b12b2250481c881b204a205c392896d05320c3c4a9812700e6245a003c00b0002001c16b867500da1a447ef80dd044a0292036c0010016017400291770b8d01261618978802f002c00b806d0002259c4a08049206e205c392807280f31b0c03ac43d083e13a2039c00902ae00b413c80010d221c4435f90570d261b6a036c00b003a47941f7800706aa0334840907d02761a441968088802f002c050801d002e0fbc01180f1206e20643f583130d221a0c322893680d3002c6bd891c800f002c273800680bf0e24076405986f2021a029c1cb0a65014600081bc809f0aec1af404d824a02f2017c00b07be032a007c57d0cce30e432492dd1412003c525401395021eb439388051032199c83f80130722348454440138dca002c15880230e4e20643d6877108ba41dc83f90350c921f3c35c867907220e545048a4b16ce0bcc162818d00722a0c3c18a5d058e0b6a004c00b00260a4c00482e7001a042c33382bd04e200bc005801305ce0024006829300f624ca020c525000d00be17386bd04a1004e15e82711dbd002600582930012247415c8a088013002c00486750526036c00982d70aae09c470840138016002433a829301b600bc05c86691ba6002c1738b67005e19a41498013024100be004812f001225d4528400980160b9c5b38009005e24a49e682af0046249ca5f8031856a247a017c2b90b22002600582e716ce0a4c09080490012004e05d83eb20fe206439380508013002c004801300e6049401340138016065405a82e700120a4c4948b670062004c49282b510160abc0d689271c42008a004c00b05ce00243668b670d7a00bc0214009801601341738b67005e1dd4005805f005e013c0208053009a0fac00482930ada326446f881b204a066415a812500b207fc48780bb1365013e005804d05ce2d9c14981c1009e1dd202fc04d00824f44005804d07d60b9c5b38293003a34c202cc2e700d1014e00582e7016a01345b3802f27d9013e00581ab035224a2026c00b009a0b9c5b386bd0526007402190f905722bcc33380b7057e3bca026c00b05262472017c00b05260072004c02f04e20022020c00b05ce0a32017c00b05260b9c0ad832b005e2d9a01dc00b126206d45414035801624c2003c007001a000404e40078002056c3668e7f00ba001a019c00b23bd00be00e847880570b9c068876b0d4e1c7a008c00b02c602ca007c0b50651001601380048013017c002c00b001e001434880071dce002417495af0526027a004c9f51c0a0654072890c800b003c0058005000e058c03e802b002208bc004816300fa) (ReplayFast.packedGroup 5 0x58c00240098052011c00e801307ea0bec1e8818d01261e0c024800880532a0c0018a890d2a15749c6869103a629b452e835b07a2016c2aa81db0c82346400f401d80062a0c5448a6d0d8204ac02940138006009401d8a5d23662a22001c01d002e29fc54080130005007600e80278016008e00b8a08803b007c00e805b0046195c82b826303ba1a2417286b2803310ac3a340058e2201cc002862f2386050c0818019008a05440a98291065a54844468d4d00bd00660818609028618bc002806500d20154148823907ea0cf44468520801700d4017803300520fac333907f00320b7c0698015102a2064092800b00de00744028727004606e421d804f004e000419d91e51302264c4cc837f08824aa2013c027131500a601a8029008500ce0198043006901ce3488ee70d22017476a406f930a00045254035806a01b600e8022806b00d44c8800100d900d60368033006a0fbc01985a5275229cc0ff8019144d016602c800480db005c5404035806a294202cc12502e1007e00b8058801f0a4403f4003801e000a009c0130005002e005801e80d7002c04740638016018a034c00b08a9019600580f480c3002c04b405b8266000a01ec03d0005016617f8002809b002cad7400980120522025c00b158d0126005941a808f002c5b3404580162222021c975000500d68488002806706a40014031801601da017c0bb000500b60738002805306bc0014025836a000a00ec2b10005006615b8002802f0ae40014015854a000e0018060800f002c05940038012001c00183fb02ae0434004800b00521b9400a818d002e000c00c801d016a40cc1fa81e70341007600583df07f600944488b6708a20a9a00cc00b002e000ca2688190e4e205c849857d0cce0bcc1408525126601d40128125016a0ba200ac029002e00b4005891d0016000c00a82af004622ec49240158016000ca2688170e4a0fec00c82af01a6008c5b38073011a005200cc00b07f600740cd4017802e006401780310066002c00183fb008600d4005892f0016000ca26881d0f2252ac49240438016242a018c017003200bc00580430066000c03490510061010e005803300060fec61180358242513440b872500160234039892680671064001402f801600bc00180190066058c00b80070052199c48183bf123a249415a806b0092010a019c00b053500be1b68002805b0024003800307f6055c08640198016005c9c680070032000c1fd8bff0d2200b476a8143006500b600583fb0069006600b8003271a00640224017801624cc014801701a6247200bc00b1266000c00b83df05ae19d42bc870910321c9c01682a312b9))) (q (ReplayFast.packedGroup 3 0xf3c143800b000a000c94e80108013002c002816300ce000c0048a0506fe50f4008c01514050026005816300c6001450882cd06ce01c434c86611c520a443488e3e800b058c0018303009a024c0c6804b028e01b2001c0190026009c00181630022011c004834706ce0d6c52e8a6d0fa20fd4040806b000a01b200cc0130006058c012836d000e011c00c80588027058c001802700260db40038047004a00640b88125007e007a009c7110126009c0018009068e0dbc1b3835b1442297453683d30d520b0447182052892008400a813d149500260018011008e1af405187f3204641dc5404003804e01b400b80090006) (q (ReplayFast.packedGroup 2 0x2c0018001000a000402580030012001c006802b00da000c0008039001a0f346ae824301510026001800b000225fa003c0070002031a003c00b00060004002c30312fd000e0b1800500060024003804102c60014004800700ca019c001837900c246ac0b180670006015c1198031006e006a004c0030012) (ReplayFast.packedGroup 1 0x401e80048003000400180171315001600580230003000c004800100720034002809306360fc49c6815700a21a4402e846f001e01cc0168dbc800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35321 : (runProg 6 (evenMask 217) (s35321,get4 s35321 0) p35321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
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
  intro h14 h24 h44 h56 h60 h63 h64 h68 h78 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35321 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z7841 u64 64),(R u1 Z4 1)⟩,⟨Z968,(R (R Z5058 u14 14) u78 78),Z968,Z968⟩,⟨(R Z1629 u64 64),Z5738,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2591 49),Z7159,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4167 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1187,Z1187⟩,⟨Z1975,Z6260,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7382 u44 44) u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2232,Z6500,Z2232,Z2232⟩,⟨Z3209,Z7495,Z3209,Z3209⟩⟩,⟨⟨Z607,(R (R Z4905 u14 14) u78 78),Z607,Z607⟩,⟨Z1451,(R Z5513 u103 103),Z1451,Z1451⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6708 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R (R Z5077 u14 14) u78 78),Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6080,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7210,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z283,(R Z4216 u100 100),Z283,Z283⟩,⟨(R u24 Z1209 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2084 45),(R Z6316 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z7409 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4753 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨(R (R Z2294 u100 100) u124 124),Z6550,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3323,(R Z7546 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z772 u80 80),(R Z4929 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5545 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2478 104),(R Z6985 u44 44),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3645,(R Z7732 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z6142 u44 44),Z1789,Z1789⟩,⟨Z2734,(R Z7282 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z320,Z4316,Z320,Z320⟩,⟨(R u93 Z1281 93),Z5201,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z6364,Z2174,Z2174⟩,⟨(R u60 Z3009 60),(R (R Z7446 u44 44) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z545,Z4773,Z545,Z545⟩,⟨Z1410,(R Z5380 u100 100),Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R Z6598 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R Z7581 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z802,Z4961,Z802,Z802⟩,⟨(R u29 Z1502 29),Z5601,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),Z7028,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3721,(R Z7777 u44 44),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4142 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5118 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1943,(R Z6206 u44 44),Z1943,Z1943⟩,⟨(R Z2786 u120 120),Z7318,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z355,Z4378,Z355,Z355⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨(R Z2211 u44 44),Z6416,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7474 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z564,(R Z4830 u103 103),Z564,Z564⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨Z923,Z4997,Z923,Z923⟩,⟨(R u29 Z1564 29),(R (R Z5664 u100 100) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z7100 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3767,(R Z7820 u44 44),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7846,(R u65 Z21 65)⟩,⟨Z980,(R (R Z5062 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1654 u88 88),Z6038,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4172 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z5146 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z6272,Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z7390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R Z4628 u103 103),Z483,Z483⟩,⟨Z1368,Z5316,Z1368,Z1368⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4909 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1462 u124 124),(R Z5524 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6895,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3614,(R Z7713 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R (R Z5081 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1735,Z6090,Z1735,Z1735⟩,⟨(R (R Z2676 u120 120) u124 124),Z7245,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨(R u24 Z1213 24),(R (R Z5172 u14 14) u78 78),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2121 109),(R Z6328 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R Z7418 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z519,(R (R Z4757 u14 14) u78 78),Z519,Z519⟩,⟨Z1395,Z5352,Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z6566 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R (R Z7551 u44 44) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z782,Z4935,Z782,Z782⟩,⟨(R u93 Z1490 93),Z5557,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6997,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3677,(R Z7749 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6150,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2754,Z7287,Z2754,Z2754⟩⟩,⟨⟨Z329,Z4326,Z329,Z329⟩,⟨(R u93 Z1293 93),Z5210,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R Z6376 u44 44),Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4784,Z550,Z550⟩,⟨Z1414,Z5398,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R Z6632 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7586,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4969 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5612 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z7035 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3737,(R (R Z7781 u44 44) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4147 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1144 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u40 40),Z6214,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7344,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u68 Z380 68),Z4402,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1345,Z5247,Z1345,Z1345⟩,⟨Z2215,Z6428,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7479 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z571,(R Z4839 u100 100),Z571,Z571⟩,⟨Z1430,Z5449,Z1430,Z1430⟩,⟨(R u109 Z2361 109),Z6674,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3503,(R Z7626 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z931,(R Z5004 u103 103),Z931,Z931⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5681 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2556 113),(R Z7127 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3826,(R Z7824 u44 44),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7850 u64 64),(R u65 Z25 65)⟩,⟨Z986,(R (R Z5066 u14 14) u78 78),Z986,Z986⟩,⟨(R (R Z1658 u80 80) u88 88),Z6052,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z7169 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨Z1200,(R (R (R Z5151 u14 14) u78 78) u100 100),Z1200,Z1200⟩,⟨(R Z2001 u40 40),(R Z6292 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2942,(R Z7397 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z499,Z4736,Z499,Z499⟩,⟨Z1376,Z5321,Z1376,Z1376⟩,⟨Z2269,Z6525,Z2269,Z2269⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7519,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5532 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6941 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3619,(R Z7722 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4020 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1024,(R (R Z5088 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7258 u44 44),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4256,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5181 u14 14) u78 78),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2145,(R Z6336 u80 80),Z2145,Z2145⟩,⟨(R Z2995 u124 124),(R Z7434 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z533,(R (R Z4761 u14 14) u78 78),Z533,Z533⟩,⟨Z1402,Z5358,Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z6578,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,Z7558,Z3373,Z3373⟩⟩,⟨⟨Z786,Z4941,Z786,Z786⟩,⟨(R u93 Z1494 93),(R Z5564 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z7016 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R (R Z7753 u44 44) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4126 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,(R Z6166 u64 64),Z1871,Z1871⟩,⟨Z2777,(R Z7297 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z340,(R Z4340 u103 103),Z340,Z340⟩,⟨Z1322,(R Z5214 u103 103),Z1322,Z1322⟩,⟨Z2184,Z6384,Z2184,Z2184⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7459 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4799,Z556,Z556⟩,⟨Z1418,(R Z5421 u100 100),Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R Z6644 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7593,Z3465,Z3465⟩⟩,⟨⟨Z883,Z4977,Z883,Z883⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z7077 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3756,Z7787,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z4154 u14 14) u78 78),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1148,(R (R Z5129 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1956,(R Z6234 u80 80),Z1956,Z1956⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7355 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z406,(R Z4438 u103 103),Z406,Z406⟩,⟨Z1350,Z5259,Z1350,Z1350⟩,⟨Z2220,Z6440,Z2220,Z2220⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7484 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4860 u100 100) u103 103),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1434,Z5458,Z1434,Z1434⟩,⟨(R u45 Z2384 45),Z6692,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,(R Z7631 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z936,Z5010,Z936,Z936⟩,⟨(R u93 Z1582 93),(R Z5717 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R Z7144 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3854,(R (R Z7829 u44 44) u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R (R Z5073 u14 14) u78 78),Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R Z7195 u44 44) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z271 u14 14),Z4204,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5158 u14 14) u78 78),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z6306 u80 80),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z7404 u44 44) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4743 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1384,(R Z5330 u100 100),Z1384,Z1384⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6542 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7527,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z747,(R (R Z4919 u14 14) u78 78),Z747,Z747⟩,⟨(R u29 Z1477 29),Z5536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,Z6950,Z2467,Z2467⟩,⟨Z3635,(R Z7726 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4050 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u68 Z1031 68),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1762 u100 100),Z6130,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2714 113),(R Z7274 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4264,Z308,Z308⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5196,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2164,(R (R Z6348 u64 64) u80 80),Z2164,Z2164⟩,⟨Z2999,(R Z7439 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z541,Z4768,Z541,Z541⟩,⟨Z1406,Z5367,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R Z7563 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z796,Z4950,Z796,Z796⟩,⟨(R u93 Z1498 93),Z5587,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3710,(R Z7762 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4134 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1110 24),(R (R Z5113 u14 14) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u109 Z1917 109),Z6184,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u120 120),(R Z7305 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4362,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨Z2188,Z6406,Z2188,Z2188⟩,⟨(R u60 Z3067 60),(R (R Z7470 u44 44) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,Z4815,Z560,Z560⟩,⟨(R u60 Z1422 60),Z5426,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3472,(R Z7613 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z908,Z4991,Z908,Z908⟩,⟨(R u29 Z1554 29),(R Z5655 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3761,(R Z7793 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1161,(R (R Z5133 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1964 104),Z6250,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7377 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5283,Z1355,Z1355⟩,⟨Z2225,(R Z6448 u64 64),Z2225,Z2225⟩,⟨Z3198,(R (R Z7488 u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z600 68),(R Z4876 u103 103),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1444,(R Z5471 u100 100),Z1444,Z1444⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6698 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3575,Z7691,Z3575,Z3575⟩⟩,⟨⟨Z959,(R Z5034 u103 103),Z959,Z959⟩,⟨(R Z1604 u127 127),(R Z5727 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2587 49),(R Z7155 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3861,Z7835,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7842 u64 64),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5059 u14 14) u78 78),Z969,Z969⟩,⟨Z1639,Z5845,Z1639,Z1639⟩,⟨(R u113 Z2602 113),Z7161,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4168 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R Z5141 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1989,(R Z6266 u44 44),Z1989,Z1989⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7384,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2235,(R Z6508 u44 44),Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7497,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u68 Z611 68),(R (R Z4906 u14 14) u78 78),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1453,Z5515,Z1453,Z1453⟩,⟨(R u109 Z2409 109),(R Z6710 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3595,Z7701,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3980 u14 14) u78 78),Z35,Z35⟩,⟨(R u24 Z1000 24),(R (R (R Z5078 u14 14) u78 78) u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6082,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2647 56),(R Z7241 u44 44),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z285,Z4217,Z285,Z285⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2110 109),(R (R Z6322 u44 44) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,(R (R Z7410 u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4754 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1391,Z5345,Z1391,Z1391⟩,⟨(R u45 Z2297 45),Z6554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R Z7547 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u80 80),Z4930,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5546 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2484 u80 80),Z6986,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3649,(R Z7734 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,(R Z6144 u44 44),Z1791,Z1791⟩,⟨(R u56 Z2748 56),Z7284,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z321,Z4318,Z321,Z321⟩,⟨(R u93 Z1286 93),Z5203,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6366,Z2176,Z2176⟩,⟨(R u63 Z3018 63),(R Z7448 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z546,(R Z4774 u100 100),Z546,Z546⟩,⟨Z1411,Z5385,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z6600 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,Z7582,Z3424,Z3424⟩⟩,⟨⟨(R Z803 u14 14),Z4964,(R Z803 u14 14),(R Z803 u14 14)⟩,⟨(R u29 Z1504 29),Z5603,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z7029,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3722,(R Z7778 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4143 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1140,Z1140⟩,⟨(R Z1946 u40 40),(R Z6208 u44 44),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,(R Z7325 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),(R Z4384 u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R Z2212 u44 44),(R Z6422 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7475 u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z565,Z4831,Z565,Z565⟩,⟨Z1427,Z5443,Z1427,Z1427⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩,⟨⟨Z926,Z5000,Z926,Z926⟩,⟨(R u29 Z1565 29),(R Z5666 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z7106 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3774,(R Z7821 u44 44),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z7847 u64 64),(R u65 Z22 65)⟩,⟨Z981,(R (R (R Z5063 u14 14) u78 78) u100 100),Z981,Z981⟩,⟨(R Z1655 u80 80),(R Z6042 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),(R Z7166 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4182 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5148 u14 14) u78 78) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),Z6274,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2933 113),(R Z7391 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,(R (R Z4733 u14 14) u78 78),Z488,Z488⟩,⟨Z1369,(R Z5317 u100 100),Z1369,Z1369⟩,⟨Z2239,Z6516,Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7515 u44 44),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4910 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1463 u124 124),Z5525,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2435,Z6897,Z2435,Z2435⟩,⟨Z3615,(R Z7714 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1018 68),(R (R Z5082 u14 14) u78 78),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1736,(R Z6098 u64 64),Z1736,Z1736⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7247 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4234,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5173 u14 14) u78 78),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2122 109),(R Z6330 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R Z7419 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z522,(R (R (R Z4758 u14 14) u78 78) u100 100),Z522,Z522⟩,⟨Z1396,(R Z5355 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z6568 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,Z7553,Z3339,Z3339⟩⟩,⟨⟨Z783,Z4938,Z783,Z783⟩,⟨(R u93 Z1491 93),(R Z5559 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R Z7002 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3680,(R Z7750 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4122 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1815 u100 100),Z6154,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R Z7289 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z331,(R Z4332 u100 100),Z331,Z331⟩,⟨Z1304,Z5211,Z1304,Z1304⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7454 u44 44) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4785,Z551,Z551⟩,⟨Z1415,Z5401,Z1415,Z1415⟩,⟨(R u109 Z2324 109),(R Z6634 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R Z7587 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5619,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z7061 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3738,Z7782,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4148 u14 14) u78 78),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1145 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1951 104),Z6224,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 Z2797 56),(R Z7346 u44 44),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u104 Z383 104),Z4414,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨Z2217,Z6430,Z2217,Z2217⟩,⟨Z3158,(R Z7480 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z577,(R Z4841 u103 103),Z577,Z577⟩,⟨(R u60 Z1431 60),Z5455,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),Z6676,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,Z7628,Z3505,Z3505⟩⟩,⟨⟨Z932,Z5005,Z932,Z932⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5682 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7130 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3829,(R Z7825 u44 44),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7851 u64 64),(R u65 Z26 65)⟩,⟨Z988,(R (R Z5067 u14 14) u78 78),Z988,Z988⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u113 Z2616 113),(R Z7181 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4196,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1202 24),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2002 u40 40),(R Z6294 u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2946,(R Z7398 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z500,Z4737,Z500,Z500⟩,⟨Z1380,Z5322,Z1380,Z1380⟩,⟨Z2272,(R Z6532 u64 64),Z2272,Z2272⟩,⟨(R (R Z3313 u124 124) u127 127),Z7520,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4914 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1469 29),Z5533,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6944 u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4024,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1025 68),(R (R Z5089 u14 14) u78 78),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1759 u100 100),Z6118,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2705 u61 61),(R Z7264 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z299 u78 78),Z4258,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1218 24),(R (R Z5185 u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2154,(R Z6341 u80 80),Z2154,Z2154⟩,⟨(R Z2996 u124 124),(R Z7435 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z534,(R (R Z4762 u14 14) u78 78),Z534,Z534⟩,⟨Z1403,Z5364,Z1403,Z1403⟩,⟨(R (R u45 Z2312 45) u61 61),Z6580,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨Z787,(R Z4944 u103 103),Z787,Z787⟩,⟨(R u93 Z1495 93),Z5566,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z7017 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3686,(R Z7758 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4128 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1099 24),(R (R Z5108 u14 14) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1873 45),(R Z6168 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,(R (R Z7300 u44 44) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z343,Z4342,Z343,Z343⟩,⟨Z1323,Z5215,Z1323,Z1323⟩,⟨Z2185,Z6386,Z2185,Z2185⟩,⟨(R u60 Z3054 60),(R (R Z7460 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z557,Z4802,Z557,Z557⟩,⟨Z1419,Z5422,Z1419,Z1419⟩,⟨Z2329,(R Z6648 u44 44),Z2329,Z2329⟩,⟨Z3467,(R Z7598 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z894,Z4979,Z894,Z894⟩,⟨(R u93 Z1533 93),Z5645,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z7078 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3758,Z7789,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R Z4156 u14 14) u78 78),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u24 Z1154 24),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1961 104),Z6238,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7361 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4440 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R Z5260 u103 103),Z1352,Z1352⟩,⟨Z2222,Z6442,Z2222,Z2222⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7485 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4861 u100 100),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1440,Z5459,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6693,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3570,(R Z7632 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z941,Z5027,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5718,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z7152 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3858,(R Z7830 u44 44),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R (R Z5074 u14 14) u78 78),Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6074 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7196 u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z273 u14 14),Z4208,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u24 Z1206 24),(R (R Z5159 u14 14) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6310 u80 80),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨Z2965,(R Z7405 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),Z4749,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R Z5332 u103 103),Z1385,Z1385⟩,⟨(R Z2291 u124 124),(R Z6544 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3317,(R Z7532 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z748,Z4923,Z748,Z748⟩,⟨(R (R u29 Z1483 29) u61 61),Z5537,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u104 Z2469 104),(R Z6952 u44 44),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3639,(R Z7729 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4052 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u68 Z1035 68),(R (R Z5093 u14 14) u78 78),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1765,Z6132,Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R Z7275 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,Z4266,Z309,Z309⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨Z2165,Z6350,Z2165,Z2165⟩,⟨(R u60 Z3002 60),(R Z7440 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z542,Z4770,Z542,Z542⟩,⟨Z1407,Z5368,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R Z7565 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z797,Z4952,Z797,Z797⟩,⟨(R u93 Z1499 93),(R Z5590 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z7025,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3716,(R Z7765 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4136 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R Z5115 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z6194,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2782 u120 120),(R (R Z7306 u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4370,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7471 u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z561,(R Z4816 u100 100),Z561,Z561⟩,⟨(R u60 Z1423 60),(R Z5433 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R Z7614 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z920,Z4993,Z920,Z920⟩,⟨(R u29 Z1555 29),Z5656,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),(R Z7088 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3762,(R Z7796 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R (R Z4162 u14 14) u78 78),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1167,(R (R Z5136 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u104 Z1966 104),Z6254,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u56 Z2841 56),(R Z7378 u44 44),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5285 u103 103),Z1356,Z1356⟩,⟨Z2229,Z6494,Z2229,Z2229⟩,⟨Z3205,Z7490,Z3205,Z3205⟩⟩,⟨⟨Z601,(R Z4881 u103 103),Z601,Z601⟩,⟨Z1445,(R Z5486 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2395 45),(R Z6700 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3579,Z7693,Z3579,Z3579⟩⟩,⟨⟨Z960,Z5040,Z960,Z960⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z7156 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3863,(R Z7836 u64 64),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,Z7844,(R u65 Z19 65)⟩,⟨Z970,(R (R Z5060 u14 14) u78 78),Z970,Z970⟩,⟨Z1645,Z6030,Z1645,Z1645⟩,⟨(R u113 Z2603 113),(R Z7162 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4170 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z5142 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1990,(R Z6268 u44 44),Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z7386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z462,(R Z4516 u100 100),Z462,Z462⟩,⟨Z1363,Z5313,Z1363,Z1363⟩,⟨Z2236,Z6510,Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7498,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4907 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,Z5521,Z1456,Z1456⟩,⟨(R u109 Z2412 109),(R Z6712 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R Z7704 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),(R (R Z5079 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨(R u60 Z2648 60),Z7242,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z286,(R Z4224 u103 103),Z286,Z286⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2115 109),(R (R Z6324 u44 44) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R (R Z7416 u44 44) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z512,(R (R Z4755 u14 14) u78 78),Z512,Z512⟩,⟨Z1393,Z5347,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z6560,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z7549 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),Z4931,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5549 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z6990,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3651,Z7737,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6146,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u56 Z2749 56),Z7285,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z323,Z4320,Z323,Z323⟩,⟨(R u93 Z1287 93),Z5206,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨Z3041,(R Z7449 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z547,(R Z4776 u103 103),Z547,Z547⟩,⟨Z1412,(R Z5392 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6629 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7583,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z7033 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3733,(R Z7779 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4144 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R (R Z5120 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1947 u40 40),Z6210,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 Z2790 56),Z7330,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u24 Z361 24),(R Z4392 u103 103),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1342,Z5235,Z1342,Z1342⟩,⟨(R Z2213 u44 44),(R Z6424 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7477 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z566,Z4836,Z566,Z566⟩,⟨(R u60 Z1428 60),(R Z5444 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2358 109),(R Z6670 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩,⟨⟨Z927,(R Z5002 u100 100),Z927,Z927⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5667 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2554 113),Z7119,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3803,(R (R Z7822 u44 44) u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7848 u64 64),(R u65 Z23 65)⟩,⟨Z983,(R (R Z5064 u14 14) u78 78),Z983,Z983⟩,⟨(R (R Z1656 u80 80) u88 88),Z6046,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z7167,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R (R Z4184 u14 14) u78 78),Z244,Z244⟩,⟨(R Z1198 u88 88),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),Z6284,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2934 113),(R Z7394 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,Z4734,Z489,Z489⟩,⟨Z1370,Z5318,Z1370,Z1370⟩,⟨Z2240,Z6518,Z2240,Z2240⟩,⟨Z3306,Z7516,Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),Z5526,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6932 u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3616,(R Z7715 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R (R Z5083 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1737,(R Z6100 u64 64),Z1737,Z1737⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7250 u44 44),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4246,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1215 24),(R (R Z5176 u14 14) u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2133,(R Z6333 u80 80),Z2133,Z2133⟩,⟨(R Z2993 u124 124),(R Z7421 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z525,(R (R Z4759 u14 14) u78 78),Z525,Z525⟩,⟨Z1400,Z5356,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R Z6574 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩,⟨⟨Z784,Z4939,Z784,Z784⟩,⟨(R u93 Z1492 93),(R Z5560 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),Z7004,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3682,(R Z7751 u44 44),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4123 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1817 u103 103),Z6156,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,(R Z7291 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z332,Z4336,Z332,Z332⟩,⟨Z1307,(R Z5212 u100 100),Z1307,Z1307⟩,⟨Z2182,Z6380,Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7455 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z554,Z4787,Z554,Z554⟩,⟨Z1416,Z5403,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6636 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R Z7590 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4973,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5627 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R Z7069 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3739,Z7783,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1146,(R (R Z5127 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u104 Z1953 104),(R Z6230 u64 64),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 Z2807 63),Z7347,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z4422,(R u104 (R u68 Z386 68) 104),(R u104 (R u68 Z386 68) 104)⟩,⟨Z1348,Z5252,Z1348,Z1348⟩,⟨Z2218,Z6434,Z2218,Z2218⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7481 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4851 u103 103),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u60 Z1432 60),(R Z5456 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,⟨Z3506,(R Z7629 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z933,Z5006,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5693,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z7133,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,(R (R Z7826 u44 44) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R Z5068 u14 14) u78 78),Z989,Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6062,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),Z7182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4198,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1203 24),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z2071 104),(R Z6298 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z2958 60),(R Z7400 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z501,Z4739,Z501,Z501⟩,⟨Z1382,Z5328,Z1382,Z1382⟩,⟨Z2275,Z6534,Z2275,Z2275⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7521 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z729,(R (R Z4915 u14 14) u78 78),Z729,Z729⟩,⟨(R u29 Z1473 29),(R Z5534 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z6945 u64 64) u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3632,Z7724,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4028,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1029 68),(R (R Z5090 u14 14) u78 78),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1760 u100 100),Z6120,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7272 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4260,Z300,Z300⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5193,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2156,(R Z6344 u80 80),Z2156,Z2156⟩,⟨Z2997,(R (R Z7437 u44 44) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z536,(R (R Z4763 u14 14) u78 78),Z536,Z536⟩,⟨Z1404,(R Z5365 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6582,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3376,(R Z7560 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z794,Z4945,Z794,Z794⟩,⟨(R u93 Z1496 93),Z5572,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R Z7019 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3707,Z7759,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4130 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1107 24),(R (R Z5109 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),(R Z6174 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z7301 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z347,Z4346,Z347,Z347⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2186,Z6388,Z2186,Z2186⟩,⟨(R u60 Z3056 60),(R (R Z7468 u44 44) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z558,(R Z4803 u100 100),Z558,Z558⟩,⟨(R u60 Z1420 60),(R Z5423 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3469,(R Z7604 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z906,Z4980,Z906,Z906⟩,⟨(R u93 Z1535 93),(R Z5653 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z7080 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3759,(R Z7790 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R u24 Z1155 24),(R (R Z5131 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1962 104),Z6242,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7363 u44 44),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4444,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨Z3195,(R Z7486 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z594,(R Z4862 u100 100),Z594,Z594⟩,⟨Z1441,(R Z5464 u100 100),Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z6694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩,⟨⟨Z957,(R Z5029 u103 103),Z957,Z957⟩,⟨(R u93 Z1591 93),Z5719,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z7153 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3859,(R (R Z7831 u44 44) u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),(R (R Z5075 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6076 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7200 u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z276,Z4210,Z276,Z276⟩,⟨(R u24 Z1207 24),(R (R Z5160 u14 14) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6312 u80 80),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨Z2971,(R Z7406 u80 80),Z2971,Z2971⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4751 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1388,Z5334,Z1388,Z1388⟩,⟨(R (R Z2292 u100 100) u124 124),Z6546,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨Z750,Z4926,Z750,Z750⟩,⟨(R u93 Z1484 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2472 104),(R Z6958 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3642,Z7730,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1770,Z6134,Z1770,Z1770⟩,⟨(R u113 Z2726 113),Z7279,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,Z4306,Z310,Z310⟩,⟨(R u29 Z1255 29),Z5199,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6352,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7442 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z543,Z4771,Z543,Z543⟩,⟨Z1408,(R Z5376 u100 100),Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R Z7566 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z798 u14 14),Z4955,(R Z798 u14 14),(R Z798 u14 14)⟩,⟨Z1500,Z5591,Z1500,Z1500⟩,⟨(R u113 Z2516 113),(R Z7026 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3718,(R Z7768 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4138 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z5116 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨(R Z2783 u120 120),Z7311,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4372,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,(R Z5225 u100 100),Z1333,Z1333⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7472 u44 44) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z562,(R Z4818 u103 103),Z562,Z562⟩,⟨Z1424,Z5436,Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,(R Z7615 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z921,(R Z4994 u103 103),Z921,Z921⟩,⟨(R u29 Z1556 29),Z5657,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),Z7093,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3763,(R Z7818 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),(R (R Z4164 u14 14) u78 78),(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨Z1174,(R (R (R Z5138 u14 14) u78 78) u100 100),Z1174,Z1174⟩,⟨Z1967,Z6256,Z1967,Z1967⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7379 u44 44),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4482 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R Z5286 u103 103),Z1357,Z1357⟩,⟨Z2230,Z6496,Z2230,Z2230⟩,⟨Z3207,Z7492,Z3207,Z3207⟩⟩,⟨⟨(R u68 Z605 68),Z4887,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1447,Z5494,Z1447,Z1447⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6704,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3585,(R Z7696 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z962,Z5045,Z962,Z962⟩,⟨(R u24 Z1617 24),Z5733,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2589 49),(R (R Z7157 u44 44) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3864,Z7838,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7845 u64 64),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5061 u14 14) u78 78),Z979,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),Z6034,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z7163,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4171 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z5143 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,Z6270,Z1995,Z1995⟩,⟨(R u113 Z2927 113),(R Z7387 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4532,Z475,Z475⟩,⟨Z1364,Z5315,Z1364,Z1364⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7500 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4908 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1461 u124 124),(R Z5522 u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R Z6894 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,(R Z7712 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1723,Z6088,Z1723,Z1723⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7243,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z289,Z4228,Z289,Z289⟩,⟨(R u24 Z1212 24),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2116 109),(R Z6326 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R Z7417 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z518,(R (R Z4756 u14 14) u78 78),Z518,Z518⟩,⟨Z1394,Z5350,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6564,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R Z7550 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z776,Z4932,Z776,Z776⟩,⟨(R u93 Z1489 93),Z5552,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z6994 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R Z7748 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4090 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6148,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u56 Z2750 56),(R Z7286 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z328,Z4322,Z328,Z328⟩,⟨(R u93 Z1292 93),Z5208,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z6374 u44 44),Z2178,Z2178⟩,⟨Z3045,(R Z7451 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨Z1413,(R Z5395 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z6630 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,Z7585,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4968,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R (R Z5609 u100 100) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,Z7034,Z2522,Z2522⟩,⟨Z3735,(R Z7780 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4146 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1143 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),Z6212,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z7331 u64 64),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u24 Z367 24),Z4396,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1344,(R Z5239 u103 103),Z1344,Z1344⟩,⟨(R Z2214 u44 44),Z6426,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7478 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4838,Z568,Z568⟩,⟨(R u60 Z1429 60),Z5448,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2360 109),(R Z6672 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩,⟨⟨Z930,Z5003,Z930,Z930⟩,⟨(R u29 Z1567 29),(R Z5670 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),(R Z7121 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3823,(R Z7823 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7849,(R u65 Z24 65)⟩,⟨Z985,(R (R (R Z5065 u14 14) u78 78) u103 103),Z985,Z985⟩,⟨(R (R Z1657 u80 80) u88 88),Z6050,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z7168,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4190,Z247,Z247⟩,⟨(R Z1199 u88 88),(R (R (R Z5150 u14 14) u78 78) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2000 u40 40),(R Z6290 u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2939 113),(R Z7396 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,Z4735,Z495,Z495⟩,⟨Z1374,(R Z5319 u103 103),Z1374,Z1374⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7517,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4912 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),Z5527,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6939 u44 44) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3618,(R Z7716 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1023 68),(R (R Z5086 u14 14) u78 78),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1755,(R Z6110 u80 80),Z1755,Z1755⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7256 u64 64),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z296,Z4254,Z296,Z296⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5178 u14 14) u78 78),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2136,(R Z6334 u80 80),Z2136,Z2136⟩,⟨(R Z2994 u124 124),(R (R Z7422 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z531,(R (R (R Z4760 u14 14) u78 78) u103 103),Z531,Z531⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨(R u45 Z2305 45),(R Z6576 u44 44),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3372,Z7557,Z3372,Z3372⟩⟩,⟨⟨Z785,Z4940,Z785,Z785⟩,⟨(R u93 Z1493 93),(R Z5561 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z7008 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3683,(R Z7752 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4124 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5106 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1821,Z6164,Z1821,Z1821⟩,⟨Z2770,(R Z7292 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z334,(R Z4338 u103 103),Z334,Z334⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨Z2183,Z6382,Z2183,Z2183⟩,⟨(R Z3049 u124 124),(R Z7456 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,Z4788,Z555,Z555⟩,⟨(R u60 Z1417 60),Z5420,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R Z6640 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,Z7591,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4974,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5633,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R (R Z7075 u44 44) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3741,(R Z7786 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1147 u88 88),(R (R (R Z5128 u14 14) u78 78) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1954 104),(R Z6232 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7352 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4424,(R u104 (R u68 Z392 68) 104),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1349,(R Z5258 u100 100),Z1349,Z1349⟩,⟨Z2219,Z6436,Z2219,Z2219⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7482 u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),Z4854,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u60 Z1433 60),Z5457,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2383 45),(R Z6688 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,Z7630,Z3540,Z3540⟩⟩,⟨⟨Z934,Z5007,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,(R Z7138 u44 44),Z2575,Z2575⟩,⟨Z3847,(R Z7828 u44 44),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R (R Z5071 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6066,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R Z7191 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨(R u24 Z1204 24),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R Z6300 u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u60 Z2959 60),(R Z7402 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4740,Z505,Z505⟩,⟨Z1383,Z5329,Z1383,Z1383⟩,⟨Z2281,Z6536,Z2281,Z2281⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7524 u44 44),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z732,(R (R Z4916 u14 14) u78 78),Z732,Z732⟩,⟨(R u29 Z1475 29),Z5535,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u104 Z2466 104),Z6949,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3633,Z7725,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4049 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1030,(R (R Z5091 u14 14) u78 78),Z1030,Z1030⟩,⟨(R Z1761 u100 100),Z6126,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2713 113),(R Z7273 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z304,Z4262,Z304,Z304⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5194,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2159 u44 44),(R (R Z6346 u64 64) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2998 u124 124),(R Z7438 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z539,(R (R Z4766 u14 14) u78 78),Z539,Z539⟩,⟨Z1405,Z5366,Z1405,Z1405⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,Z7562,Z3378,Z3378⟩⟩,⟨⟨Z795,Z4947,Z795,Z795⟩,⟨(R u93 Z1497 93),Z5575,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R Z7020 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3708,Z7761,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4132 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1108 24),(R (R Z5110 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z6182,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R Z7302 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u103 103),Z4350,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1328,Z5220,Z1328,Z1328⟩,⟨Z2187,(R Z6400 u64 64),Z2187,Z2187⟩,⟨(R u60 Z3061 60),(R (R Z7469 u44 44) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z559,Z4814,Z559,Z559⟩,⟨Z1421,Z5425,Z1421,Z1421⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,(R Z7612 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z907,Z4986,Z907,Z907⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3760,Z7792,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨(R u24 Z1158 24),(R (R Z5132 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1963 104),Z6244,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7369 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5263,Z1354,Z1354⟩,⟨Z2224,(R Z6446 u64 64),Z2224,Z2224⟩,⟨Z3197,(R (R Z7487 u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z599 68),(R Z4866 u100 100),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1442,(R (R Z5465 u100 100) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2393 45),Z6696,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3574,(R Z7690 u44 44),Z3574,Z3574⟩⟩,⟨⟨Z958,(R Z5030 u103 103),Z958,Z958⟩,⟨(R u93 Z1593 93),(R Z5725 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R Z7154 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3860,(R (R Z7832 u44 44) u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z996 24),(R (R Z5076 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6078,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7201 u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z277,Z4212,Z277,Z277⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5163 u14 14) u78 78),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2083,(R Z6314 u80 80),Z2083,Z2083⟩,⟨Z2978,(R Z7407 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z509,(R (R Z4752 u14 14) u78 78),Z509,Z509⟩,⟨Z1389,Z5335,Z1389,Z1389⟩,⟨(R (R Z2293 u100 100) u124 124),Z6548,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩,⟨⟨(R Z771 u80 80),Z4928,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5544 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u104 Z2475 104),Z6983,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3644,(R Z7731 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z5095 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨Z2731,Z7280,Z2731,Z2731⟩⟩,⟨⟨Z319,Z4314,Z319,Z319⟩,⟨(R u29 Z1267 29),(R Z5200 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2171,Z6362,Z2171,Z2171⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7443 u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z544,Z4772,Z544,Z544⟩,⟨Z1409,(R Z5377 u100 100),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3386,Z7579,Z3386,Z3386⟩⟩,⟨⟨(R Z799 u14 14),Z4960,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨(R u29 Z1501 29),Z5593,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),Z7027,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,(R Z7776 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4140 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R (R (R Z5117 u14 14) u78 78) u100 100),Z1128,Z1128⟩,⟨Z1931,Z6200,Z1931,Z1931⟩,⟨(R Z2784 u120 120),(R Z7313 u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z353,Z4374,Z353,Z353⟩,⟨Z1335,(R Z5227 u103 103),Z1335,Z1335⟩,⟨(R Z2210 u44 44),Z6414,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7473 u44 44) u64 64) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z563,Z4824,Z563,Z563⟩,⟨Z1425,Z5437,Z1425,Z1425⟩,⟨(R u45 Z2337 45),Z6662,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,(R Z7616 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z922,Z4995,Z922,Z922⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5658,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2551 113),(R Z7094 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3764,(R Z7819 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),(R (R Z4166 u14 14) u78 78),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨Z1186,(R (R Z5139 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1969,Z6258,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7381 u44 44),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4490,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,(R Z5287 u103 103),Z1358,Z1358⟩,⟨Z2231,Z6498,Z2231,Z2231⟩,⟨Z3208,(R Z7494 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4904 u14 14) u78 78),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1450,(R Z5511 u100 100),Z1450,Z1450⟩,⟨(R u45 Z2397 45),(R Z6706 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3589,(R Z7698 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z967,(R (R Z5057 u14 14) u78 78),Z967,Z967⟩,⟨(R u24 Z1623 24),Z5736,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2590 49),Z7158,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3866,(R Z7839 u64 64),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35321 ok35321)
