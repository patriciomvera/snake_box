import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s27473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 9298077834343338311710) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 138005219033120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781959)) (node (node (lf 1188989885655097348) (lf 900814488306475052) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 105015105872015) (lf 8265006130714777223212) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 1130538762238869612) (lf 44535523139655) (lf 44535523139655)) (lf 2007157)) (node (node (lf 1220629) (lf 13086916686) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167513) (lf 9076870023447705403414) (lf 5839167513) (lf 5839167513)) (lf 17248821441)) (node (node (lf 12349284502) (lf 8264961083723387158552) (lf 12349284502) (lf 12349284502)) (node (lf 12953559213) (lf 137999849668616) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 8560181070686570725444) (lf 140752589652176) (lf 140752589652176)) (lf 3359035))) (node (node (node (lf 1597573) (lf 774708756306296856) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 819750800967778350) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 1130511269750145062) (lf 7047028807) (lf 7047028807)) (lf 16040943819)) (node (node (lf 11610988683) (lf 1135002774548742190) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 9298122878036193493036) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 936838887815544840) (lf 53331750412361) (lf 53331750412361)) (lf 974951)) (node (node (lf 47832447000599) (lf 7526983234382605828120) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 900825484228100160) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 1044943972181000224) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293449)) (node (node (lf 86441664369572614550798350) (lf 918817892505059352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516151) (lf 1130511268005314572) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1153055658313941062) (lf 1990887) (lf 1990887)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 819744752982736926) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 918839888374759488) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 1130538758749208632) (lf 128107132035269) (lf 128107132035269)) (lf 15906480301)) (node (node (lf 25840603750407) (lf 1008906383028650038) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593222676) (lf 7896107279136445759534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704933395) (lf 140753863868424) (lf 5704933395) (lf 5704933395)) (lf 974953)) (node (node (lf 100615985488019) (lf 7379472332187444281368) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703145) (lf 7896125307828606435400) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 7305739405685070168100) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 303139) (lf 92369580621854) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 1130533258372415502) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852564549) (lf 3473755))) (node (node (node (lf 2617368583) (lf 109962438402120) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674252) (lf 123156577386580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 1130538759688732742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17248919785)) (node (node (lf 13959807116) (lf 109964249645128) (lf 13959807116) (lf 13959807116)) (node (lf 9002857885867424645268) (lf 864790090139303988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667543) (lf 1107966880112705556) (lf 7986667543) (lf 7986667543)) (lf 14020088509751603462204)) (node (node (lf 2214797335) (lf 9297942723055982067736) (lf 2214797335) (lf 2214797335)) (node (lf 2056381) (lf 8265105227498765598796) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 1153055656032239652) (lf 778319) (lf 778319)) (lf 3457325)) (node (node (lf 125905692598437) (lf 9297969747952281223198) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1130511268676403222) (lf 46734412161093) (lf 46734412161093)) (lf 7986815079) (lf 3309929)))) (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1008893184392724510) (lf 127005875314855) (lf 127005875314855)) (node (lf 963880284776317062) (lf 1130504672546062372) (lf 963880284776317062) (lf 963880284776317062)) (lf 1908841)) (node (node (lf 80396297311661228071944203) (lf 963864889196724268) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664260774) (lf 7896107278036934131756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197556295) (lf 1130538762373087342) (lf 61028197556295) (lf 61028197556295)) (lf 7852433461)) (node (node (lf 99516071190675) (lf 117653516222531) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 7896107283534492270646) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839069209) (lf 1098968476816801824) (lf 5839069209) (lf 5839069209)) (lf 3195139)) (node (node (lf 221195) (lf 864774696573861912) (lf 221195) (lf 221195)) (node (lf 1548469) (lf 138002668584968) (lf 1548469) (lf 1548469)) (node (lf 827459) (lf 9002947964452679057476) (lf 827459) (lf 827459)) (lf 3350935))) (node (node (node (lf 1597575) (lf 864780748853870616) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 1008901985317683246) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874309) (lf 1130533259983028262) (lf 57729796874309) (lf 57729796874309)) (lf 59930564993069)) (node (node (lf 11610988677) (lf 98966985883700) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 7527082325669036064814) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791060552) (lf 936856480001851400) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986667575)) (node (node (lf 84023517546408279848181778) (lf 8264852997332330070040) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3825655833) (lf 918839882737614912) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 1098992666072973344) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 104464276177038) (lf 83568521494552) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 1130533258238197772) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1153055658985029712) (lf 1925283) (lf 1925283)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 89620801552414) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 109962437705800) (lf 7315234853) (lf 7315234853)) (node (lf 127556839325892) (lf 1130531062973005892) (lf 127556839325892) (lf 127556839325892)) (lf 7449927759)) (node (node (lf 9961593105864873598986) (lf 900827140743299136) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 8265060175009817395246) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 6789140486433576091660) (lf 5704933445) (lf 5704933445)) (lf 7852597305)) (node (node (lf 118208171532423) (lf 7895981166252251250712) (lf 118208171532423) (lf 118208171532423)) (node (lf 7084382990303170461848) (lf 1008916274136858696) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1843421) (lf 7674728330355460833316) (lf 1843421) (lf 1843421)) (lf 3244321)) (node (node (lf 1351843) (lf 774706002963824670) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 1130494775867523092) (lf 140750441922748) (lf 140750441922748)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 4765048839) (lf 13087604814) (lf 4765048839) (lf 4765048839)) (node (lf 3154468903) (lf 7379481350381815316524) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 1130534362313244752) (lf 130305886871749) (lf 130305886871749)) (lf 140753462198504)) (node (node (lf 1704076) (lf 963880277192015939) (lf 1704076) (lf 1704076)) (node (lf 31339772698647) (lf 900818887158333492) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 9002839851673342902292) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345131196)) (node (node (lf 31338296188949) (lf 7527082313574408159256) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466539) (lf 1008923970718318670) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 9076870032243798425638) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 99517413499013) (lf 7379562407478526738462) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1130534358420930582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927751) (lf 3162479)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 6715398561535624495238) (lf 810742502201393196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 1130517866685792292) (lf 1646665) (lf 1646665)) (lf 15638241481)) (node (node (lf 909820592747806859) (lf 810743601377476654) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362461229) (lf 7896125292435443646508) (lf 4362461229) (lf 4362461229)) (node (lf 61028197523471) (lf 140754334695542) (lf 61028197523471) (lf 61028197523471)) (lf 138554908754148)) (node (node (lf 99516071190661) (lf 1008923970718318659) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256153) (lf 1098979471933243424) (lf 6510256153) (lf 6510256153)) (lf 3350935)) (node (node (lf 14765162636) (lf 9298023787849274884120) (lf 14765162636) (lf 14765162636)) (node (lf 2072765) (lf 138005084798984) (lf 2072765) (lf 2072765)) (node (lf 843811) (lf 1153051260133146692) (lf 843811) (lf 843811)) (lf 3522881))) (node (node (node (lf 7158066364012550996100) (lf 1008895936929988632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 918833291304992820) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 140754334040102) (lf 57729259970569) (lf 57729259970569)) (lf 16980484331)) (node (node (lf 13758734477) (lf 1135006073083625524) (lf 13758734477) (lf 13758734477)) (node (lf 31339638579237) (lf 7379517380278345973806) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712333) (lf 936857579513495560) (lf 1712333) (lf 1712333)) (lf 135805928259766)) (node (node (lf 100615582834835) (lf 92369177919512) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 1008911876090347584) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 1099008059235991584) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 999903581552427150) (lf 963853888913047576) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 1130538755796418572) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1153056760107286632) (lf 1876069) (lf 1876069)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 1008893184392585246) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 1135017068535447624) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 1130538759554515012) (lf 5302214667) (lf 5302214667)) (lf 16040911023)) (node (node (lf 10671480967) (lf 963875879145463872) (lf 10671480967) (lf 10671480967)) (node (lf 134702859460773) (lf 1008901980485746734) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704818709) (lf 9076861010750892507148) (lf 5704818709) (lf 5704818709)) (lf 2072827)) (node (node (lf 7896026205551489900690) (lf 6715398552731947221016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495894168) (lf 8265105225299742343240) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826911) (lf 8707800041680603316260) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1351717) (lf 7527055295275178770462) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1130517865612050452) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3539297))) (node (node (node (lf 11208417415) (lf 123156577935456) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 7896017206044386557996) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1130533264412213352) (lf 114912724033677) (lf 114912724033677)) (lf 140753327947984)) (node (node (lf 5570224147) (lf 1008916274136809539) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258007) (lf 918833285667848244) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 1098960780235374614) (lf 999917328870719638) (lf 999917328870719638)) (lf 210014640652382)) (node (node (lf 31338296188937) (lf 8264952076524132401176) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 1135030259721961556) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 1153056755678101542) (lf 6510223393) (lf 6510223393)) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 900806792127774750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878649893058) (lf 138001863180320) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 6912794663) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 94569274916908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1130537657895387172) (lf 40136939708425) (lf 40136939708425)) (lf 1925227)) (node (node (lf 1207006482449645572) (lf 900827139535339566) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 20401618988) (lf 963864884029325356) (lf 20401618988) (lf 20401618988)) (node (lf 100949364644899552838074382) (lf 129749620097032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041812513980596)) (node (node (lf 17044108140563) (lf 6420178589958019465240) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794649) (lf 936856480001851424) (lf 794649) (lf 794649)) (lf 3178761)) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1130485979237498892) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 8560226107782356140102) (lf 1990885) (lf 1990885)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 92369916772382) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 900819992307105846) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 1130531062167699512) (lf 7047028745) (lf 7047028745)) (lf 15906676941)) (node (node (lf 1171471) (lf 100066497560630) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 864786791604420654) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843409) (lf 1044949469739221000) (lf 1843409) (lf 1843409)) (lf 1112522164304265398)) (node (node (lf 118208171548823) (lf 1134999475275661336) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 8265105220901695832128) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 140753863868448) (lf 6510321749) (lf 6510321749)) (lf 3211543)) (node (node (lf 53330676293657) (lf 9298122867041077215256) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592313) (lf 1130494775464869902) (lf 4362592313) (lf 4362592313)) (node (lf 7047258149) (lf 1153056760375722092) (lf 7047258149) (lf 7047258149)) (lf 3375445))) (node (node (node (lf 1543577607) (lf 95668787241006) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 1008918477992099916) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 1130531063107223622) (lf 59928551710789) (lf 59928551710789)) (lf 16040960209)) (node (node (lf 96217938911367) (lf 1135012667535679552) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151175) (lf 1153012773601722382) (lf 5839151175) (lf 5839151175)) (lf 1711436585663037532)) (node (node (lf 1253401) (lf 783709903281045528) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 1135019264605536332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 1153035864822644772) (lf 6510338079) (lf 6510338079)) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 7527082316872943042590) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 1130537656821645332) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3342691))) (node (node (node (lf 9740205143286557491204) (lf 819749701120606252) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 8264961094718503436332) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 140754334580840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662547)) (node (node (lf 14161191059) (lf 112163272900684) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1135006070466052148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 7305658333195195957270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720439936224313406)) (node (node (lf 101715094462613) (lf 7527091320773662916632) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 137998641561608) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 9076897063737167347768) (lf 123709958095056) (lf 123709958095056)) (lf 3408183)) (node (node (lf 1368103) (lf 9298059819944828796958) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 138004547862560) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638257831) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 86867056377886) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 17180131355) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781927)) (node (node (lf 1138699) (lf 918828892922937388) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 7527172396562072010796) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806791) (lf 140754334613612) (lf 61028331806791) (lf 61028331806791)) (lf 8389566579)) (node (node (lf 46732801155093) (lf 117660831105102) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 7527172402059630149686) (lf 105015777091751) (lf 105015777091751)) (node (lf 794711) (lf 9076897045045469675542) (lf 794711) (lf 794711)) (lf 141304157438144)) (node (node (lf 12349284500) (lf 9297978751853001097240) (lf 12349284500) (lf 12349284500)) (node (lf 1581245) (lf 138001057775624) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 9002902928456405270596) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 1138823) (lf 783715955561054232) (lf 1138823) (lf 1138823)) (node (lf 101166412513444) (lf 900815594260594734) (lf 101166412513444) (lf 101166412513444)) (node (lf 4899528713) (lf 1130512369261789222) (lf 4899528713) (lf 4899528713)) (lf 15772246187)) (node (node (lf 13758472331) (lf 819754099167117364) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 891803990382395400) (lf 53331750395977) (lf 53331750395977)) (lf 974935)) (node (node (lf 47832447049751) (lf 711652309242986520) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 7896107289032050409536) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1107994367903711264) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 86441664369572064459407374) (lf 7896125281440327368728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1130512367516958732) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1153056757825585222) (lf 1892547) (lf 1892547)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 864780749256523806) (lf 2483200005) (lf 2483200005)) (node (lf 3020251149) (lf 1008911880922333248) (lf 3020251149) (lf 3020251149)) (node (lf 1044949476249747652) (lf 140754334187576) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298226494919463764140)) (node (node (lf 43433863667727) (lf 1008906378532118582) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 8265042160611307880494) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 140753998102536) (lf 16309215443) (lf 16309215443)) (lf 7986815033)) (node (node (lf 118208171532435) (lf 7527046284777389129752) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 8265060189303468556360) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 7674674287159932289060) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 319523) (lf 1008898686111711262) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 1130534357884059662) (lf 141300197744825) (lf 141300197744825)) (lf 7852564517) (lf 3490139))) (node (node (node (lf 4764852231) (lf 109964250382408) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 138549740404820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 140754334302278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906709713)) (node (node (lf 13959807116) (lf 109956800512067) (lf 13959807116) (lf 13959807116)) (node (lf 1499191) (lf 7896071253637961613364) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 6789140490831622602772) (lf 47834326425623) (lf 47834326425623)) (lf 141304224719085)) (node (node (lf 31337759301641) (lf 6715425574329711493144) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 1153056755543883812) (lf 6375989279) (lf 6375989279)) (lf 3457327)) (node (node (lf 99517145063557) (lf 819741998834958366) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 1130512368188047382) (lf 55531042086981) (lf 55531042086981)) (lf 7047274567) (lf 3342697)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 1134993975838146590) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 1130511269615927332) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1621353597059760200)) (node (node (lf 9597722763) (lf 1008900885470511148) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 8265042159511796252716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 140754334629998) (lf 43435743043599) (lf 43435743043599)) (lf 68727329169461)) (node (node (lf 12147925139) (lf 123151745450051) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 8265042165009354391606) (lf 135801968418983) (lf 135801968418983)) (node (lf 712729) (lf 1107975676205760544) (lf 712729) (lf 712729)) (lf 3219847)) (node (node (lf 12684796045) (lf 864774696976515096) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 138004279394312) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 1153035866970128452) (lf 827427) (lf 827427)) (lf 3375425))) (node (node (node (lf 1204363) (lf 900827138058944536) (lf 1204363) (lf 1204363)) (node (lf 127555698237606) (lf 819754099502661684) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535120437257) (lf 1130534359494672422) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005)) (node (node (lf 13758472325) (lf 98966985932852) (lf 13758472325) (lf 13758472325)) (node (lf 16308920467) (lf 810743596075876398) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1044942872669356040) (lf 14027432137) (lf 14027432137)) (lf 135805995245751)) (node (node (lf 84023517546404981246148614) (lf 9297870665461944008728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8265060184905422045248) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1107999865461932064) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 122056462221454) (lf 963853888912998424) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575599) (lf 1130534357749841932) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 9076861061328427384936) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 86867056287774) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 109962437754952) (lf 7315234829) (lf 7315234829)) (node (lf 127557309112518) (lf 1130533261996294212) (lf 127557309112518) (lf 127557309112518)) (lf 7449731119)) (node (node (lf 9961593105864873598982) (lf 918839888039215168) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 9298077843139431333934) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 7674584201973245181964) (lf 46734814781461) (lf 46734814781461)) (lf 958521)) (node (node (lf 118209782210711) (lf 8264916047727113371672) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992488) (lf 963880277192114248) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353229) (lf 9002893903664964468772) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 1368227) (lf 7895981169550786134046) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 1130504671472320532) (lf 140750441922744) (lf 140750441922744)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 10134610055) (lf 11275624532) (lf 10134610055) (lf 10134610055)) (node (lf 3154468879) (lf 8264925065921484406828) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 1130537660848177232) (lf 112713566560397) (lf 112713566560397)) (lf 130857723298000)) (node (node (lf 1204243) (lf 963880284506996808) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 7896107282434980642868) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 9003074038853966594068) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345000124)) (node (node (lf 2214797333) (lf 810731501045317656) (lf 2214797333) (lf 2214797333)) (node (lf 2056371) (lf 1135030259721961550) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1153052357631524902) (lf 14967038111) (lf 14967038111)) (lf 3309873)) (node (node (lf 125906229502117) (lf 864777995511398430) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1130538756467507222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 8486322024707362447522) (lf 819749701456150572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 1130531060825522212) (lf 44535120453701) (lf 44535120453701)) (lf 15638241449)) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 167130062766124) (lf 8265060173910305767468) (lf 167130062766124) (lf 167130062766124)) (node (lf 100949364644900102929465414) (lf 1062930883167813640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513980596)) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1008906378532208694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696393) (lf 1107986671322202144) (lf 696393) (lf 696393)) (lf 3449251)) (node (node (lf 14765490324) (lf 7527172385566955733016) (lf 14765490324) (lf 14765490324)) (node (lf 1564735) (lf 138005219033096) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9003083072441500418116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567))) (node (node (node (lf 1089541) (lf 1008889885857701912) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 98967321477172) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1130511270958104632) (lf 7047094345) (lf 7047094345)) (lf 15906726093)) (node (node (lf 11610988677) (lf 864791194952532022) (lf 11610988677) (lf 11610988677)) (node (lf 29140480991253) (lf 7527091332868290822190) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 1044943972181000200) (lf 15101206729) (lf 15101206729)) (lf 135805928128694)) (node (node (lf 118207768879251) (lf 92369177968664) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617616408) (lf 963875879145603136) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056395) (lf 1108015258624950304) (lf 2056395) (lf 2056395)) (lf 3522835)) (node (node (lf 35736342749209) (lf 1008889885857841176) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 140754333827084) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 9076870070726705397868) (lf 7315726437) (lf 7315726437)) (lf 3408207))) (node (node (node (lf 13221798021) (lf 1134996726899245086) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 112161460961356) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 140750642249755) (lf 13758980235) (lf 13758980235)) (lf 131407344877742)) (node (node (lf 11745222791) (lf 1008911880586788928) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 1135002771931168814) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 9076473702282449567758) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 7896026202252887867526) (lf 7084333434206809341976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845361676440) (lf 9298122893429356281928) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338135) (lf 8781587017975575740452) (lf 6510338135) (lf 6510338135)) (lf 3326245)) (node (node (lf 29140078338053) (lf 783713202218582046) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 1130531059751780372) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3162467))) (node (node (node (lf 13355901063) (lf 138549740724348) (lf 13355901063) (lf 13355901063)) (node (lf 7449600047) (lf 8264952087519248678956) (lf 7449600047) (lf 7449600047)) (node (lf 130306960629957) (lf 1130534363923857512) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395)) (node (node (lf 82814444134824463330082835) (lf 1008916280780783688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 8265060178308352278580) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 1107967979624333334) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 210014640652350)) (node (node (lf 2214797321) (lf 9297969744653746339864) (lf 2214797321) (lf 2214797321)) (node (lf 4362575925) (lf 9298167937122211463254) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600452128) (lf 8707746009480191049784) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424565)) (node (node (lf 8412490009117514285188) (lf 900806792530427934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 138001997414432) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040927463) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 734173610880778264) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 963864889532268588) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416071) (lf 1130538757407031332) (lf 5436416071) (lf 5436416071)) (lf 7449976939)) (node (node (lf 9887797121270128132100) (lf 1008901980485435427) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 134148203479048) (lf 1712209) (lf 1712209)) (lf 138554908639412)) (node (node (lf 17044108140551) (lf 6641539518842936737816) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653868811560468630) (lf 9298167919530025418806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 598041) (lf 1107993268392067104) (lf 598041) (lf 598041)) (lf 3211529)) (node (node (lf 18144022421519) (lf 8265042148516679974936) (lf 18144022421519) (lf 18144022421519)) (node (lf 532543) (lf 1130493675819008012) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 9002947965552190685254) (lf 1876163) (lf 1876163)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 774708756708950046) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 963870387090407478) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130533261190987832) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909)) (node (node (lf 25840603750411) (lf 100061195821110) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 8265006131814288850990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1098992666072973320) (lf 1728595) (lf 1728595)) (lf 7986913385)) (node (node (lf 100615582834823) (lf 6641602569237720039448) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719529) (lf 9298122889031309770816) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 140753998102560) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 1297071879269629976) (lf 9298167903037351002136) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592289) (lf 1130511268139532302) (lf 4362592289) (lf 4362592289)) (node (lf 7852630117) (lf 9076897093423981297774) (lf 7852630117) (lf 7852630117)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 98967322124340) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 1135019267558703180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 1130533262130511942) (lf 59928820162629) (lf 59928820162629)) (lf 17248936169)) (node (node (lf 783713206178758790) (lf 918844286085726280) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054855) (lf 9076861011850404134926) (lf 6376054855) (lf 6376054855)) (lf 1711436585663037500)) (node (node (lf 13745439023113) (lf 783709903683698712) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 963882476215369804) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 9003074047650059616292) (lf 6376054863) (lf 6376054863)) (lf 3309863)) (node (node (lf 10773348927598900822020) (lf 810734799580200990) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 1130538756333289492) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3178857))) (node (node (node (lf 1188989884648439812) (lf 864785697394393132) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91277957943849737030778894) (lf 7379562415175108132908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 1130534364192292972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515)) (node (node (lf 12013723795) (lf 112155823800387) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9298122882434240004148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 9076545764274534137878) (lf 6510272597) (lf 6510272597)) (lf 17249050849)) (node (node (lf 101165338640532) (lf 819738700300075032) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 137998775795720) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 1153055657374416952) (lf 140752589668572) (lf 140752589668572)) (lf 3424567)) (node (node (lf 10846928735012479320070) (lf 918821190637289502) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 138004682096672) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 1008893184392675358) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 17181925408) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959)) (node (node (lf 1006739467) (lf 94568939372588) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 900814488709169196) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 1130537662861443182) (lf 44535523106831) (lf 44535523106831)) (lf 8389566549)) (node (node (lf 10182836929063844724740) (lf 123151745400899) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 900819986267308086) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 828752495148040224) (lf 6510272537) (lf 6510272537)) (lf 3162371)) (node (node (lf 253979) (lf 7379562404179991855128) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 138001863180296) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 1153030369411907652) (lf 876645) (lf 876645)) (lf 3440955))) (node (node (node (lf 1204359) (lf 810737553325326360) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 95668786544686) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 1130517866820010022) (lf 57729259986953) (lf 57729259986953)) (lf 1941613)) (node (node (lf 13758472331) (lf 864790095440904244) (lf 13758472331) (lf 13758472331)) (node (lf 16308936883) (lf 7084360467899201519662) (lf 16308936883) (lf 16308936883)) (node (lf 1513254010252525640) (lf 1062950674377408520) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 974903)) (node (node (lf 84022336846697872777953286) (lf 711652309645639704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 8265042170506912530496) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 140750776483872) (lf 1810643) (lf 1810643)) (lf 3457291)) (node (node (lf 105014031999119) (lf 8265060162915189489688) (lf 105014031999119) (lf 105014031999119)) (node (lf 516143) (lf 1130517865075179532) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 9003074071839315427408) (lf 1892515) (lf 1892515)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 900827138461597726) (lf 4630683653) (lf 4630683653)) (node (lf 7315234859) (lf 1135012670488936512) (lf 7315234859) (lf 7315234859)) (node (lf 114362699792580) (lf 1130512371275055172) (lf 114362699792580) (lf 114362699792580)) (lf 1957999)) (node (node (lf 9961448981879698046982) (lf 1135007172595253302) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 9298059828740921819182) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1098955282677235724) (lf 14430134419) (lf 14430134419)) (lf 974905)) (node (node (lf 118209782145171) (lf 774702704026288152) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973658265) (lf 109956800561224) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 8707691955289546227748) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 352291) (lf 7379472335485979164702) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 1130538755930636302) (lf 106115624304824) (lf 106115624304824)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 2617434119) (lf 112161461657676) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 1008923975550238806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 1130531063778312272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17248919761)) (node (node (lf 13959807116) (lf 109964249694280) (lf 13959807116) (lf 13959807116)) (node (lf 31339772796967) (lf 8265006135112823734324) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 7674584206371291693076) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719069)) (node (node (lf 1677910025) (lf 7084360455804573614104) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 117653516222542) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 9002893904764476096550) (lf 778271) (lf 778271)) (lf 3178801)) (node (node (lf 125906229469349) (lf 819741999237611550) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 1130531059885998102) (lf 46734412128261) (lf 46734412128261)) (lf 7047274535) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 9298167906335885885470) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1130512369127571492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257865)) (node (node (lf 13624254603) (lf 1008900880973979692) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 9298059827641410191404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61029271330887) (lf 1130538762775740532) (lf 61029271330887) (lf 61029271330887)) (lf 139104664576181)) (node (node (lf 10268876933) (lf 138549404860500) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322663) (lf 9298059833138968330294) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510256201) (lf 1107976775717404704) (lf 6510256201) (lf 6510256201)) (lf 3293443)) (node (node (lf 14832279693) (lf 7896071238244798824472) (lf 14832279693) (lf 14832279693)) (node (lf 1548461) (lf 138004547862536) (lf 1548461) (lf 1548461)) (node (lf 876647) (lf 9003074065242245660740) (lf 876647) (lf 876647)) (lf 3408193))) (node (node (node (lf 1335435) (lf 918823944382414872) (lf 1335435) (lf 1335435)) (node (lf 127555698237604) (lf 864790095776448564) (lf 127555698237604) (lf 127555698237604)) (node (lf 7047028805) (lf 1130537658029604902) (lf 7047028805) (lf 7047028805)) (lf 13429788191944845590604)) (node (node (lf 1417357) (lf 98961684193332) (lf 1417357) (lf 1417357)) (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 1098986069003108360) (lf 14027432137) (lf 14027432137)) (lf 135805189939383)) (node (node (lf 84023517546408279848181766) (lf 900812294651969560) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 105558754050112) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 140751447654432) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 122058542669974) (lf 1008889885857792024) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575583) (lf 1098955282677194764) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 9076897090125446414440) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 963857187447791646) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 963880282695057480) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112516) (lf 1130534361507938372) (lf 127557309112516) (lf 127557309112516)) (lf 13503516619794991923246)) (node (node (lf 10671480971) (lf 918839882200670272) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025301) (lf 1008901980485697582) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820741) (lf 8707691942095406694412) (lf 6241820741) (lf 6241820741)) (lf 860217)) (node (node (lf 118209782145159) (lf 9297933715856727310360) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 1008916274136907848) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810637) (lf 7674737337554715590692) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 1400995) (lf 8264916051025648255006) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 1130511268542185492) (lf 140750441906360) (lf 140750441906360)) (lf 15638241445) (lf 3490145))) (node (node (node (lf 11208351879) (lf 13087604820) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 7379508371979579588652) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 1130538760359821392) (lf 130305886871693) (lf 130305886871693)) (lf 140753462198480)) (node (node (lf 1543675923) (lf 1008916274136809507) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 8265042163909842763828) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 9076861015148939018260) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 31337759285257) (lf 810731501447970840) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 1008923970718318676) (lf 2056363) (lf 2056363)) (node (lf 123160269340830) (lf 9076897053841562697766) (lf 123160269340830) (lf 123160269340830)) (lf 3195187)) (node (node (lf 125905692565637) (lf 8265006123018195828766) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 140754333909014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798663) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 864785697729937452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1130533259848810532) (lf 4899528773) (lf 4899528773)) (lf 15638012073)) (node (node (lf 42334217674763) (lf 864786796906020910) (lf 42334217674763) (lf 42334217674763)) (node (lf 20401471532) (lf 963864884029276204) (lf 20401471532) (lf 20401471532)) (node (lf 100948774286038799349235726) (lf 747680004065902600) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 138554908754100)) (node (node (lf 810731505810817156) (lf 1135030259721961539) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 963870381587464246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696345) (lf 140749836845088) (lf 696345) (lf 696345)) (lf 3482023)) (node (node (lf 14765490316) (lf 900803493592891416) (lf 14765490316) (lf 14765490316)) (node (lf 4362592311) (lf 17181925384) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1153055658179723332) (lf 1892581) (lf 1892581)) (lf 3178821))) (node (node (node (lf 872488965) (lf 1134996726496591896) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1008905283852566580) (lf 11611234443) (lf 11611234443)) (node (lf 5436416009) (lf 1130512370469748792) (lf 5436416009) (lf 5436416009)) (lf 15906726061)) (node (node (lf 13758472325) (lf 900827140072210486) (lf 13758472325) (lf 13758472325)) (node (lf 31339638464533) (lf 8264961095818015064110) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1098987168514752520) (lf 15101206729) (lf 15101206729)) (lf 1112522164304265398)) (node (node (lf 87421443301511) (lf 963862689435271192) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 1008911876090396736) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967398977738) (lf 1108016358136594464) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3195157)) (node (node (lf 53328528793625) (lf 1134990677303263256) (lf 53328528793625) (lf 53328528793625)) (node (lf 864796144030826654) (lf 137998239006734) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852597349) (lf 9076897092324469669996) (lf 7852597349) (lf 7852597349)) (lf 3457359))) (node (node (node (lf 1105927) (lf 1134993975838007326) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 112161461010508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 140754334285892) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960233)) (node (node (lf 11745353871) (lf 1008911876090257472) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 8265105211006091182126) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1107963581577822222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056427)) (node (node (lf 7896026205551489900678) (lf 7379481339386699038744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 9298167929425630068808) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 9002947946860493013028) (lf 6510338127) (lf 6510338127)) (lf 3162407)) (node (node (lf 55528894341157) (lf 8264925058224903012382) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1130533258775068692) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3195235))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 9297969755648862617644) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1130537662458789992) (lf 130305886822541) (lf 130305886822541)) (lf 13651122103080490516530)) (node (node (lf 10134659219) (lf 1135017065582231619) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 963869282075836468) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 6789140491931134230550) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 210014640521278)) (node (node (lf 3825475609) (lf 7084369463003828371480) (lf 3825475609) (lf 3825475609)) (node (lf 4362575917) (lf 137998104625160) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 1153029269094957112) (lf 141302345490641) (lf 141302345490641)) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 7896107270340352737310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 138002668584992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 878288798956634136) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1008900885806055468) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 140754334023716) (lf 57729796874311) (lf 57729796874311)) (lf 16040960235)) (node (node (lf 1207006484530044932) (lf 1008901984982138926) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3691421747) (lf 1135001672419541036) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 135247849324552) (lf 44535523156041) (lf 44535523156041)) (lf 2023543)) (node (node (lf 30238650343447) (lf 6715326495137909162008) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7527172407557188288576) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 140750642249760) (lf 778333) (lf 778333)) (lf 3227913)) (node (node (lf 34636696838159) (lf 9298059816646293913624) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1130494775330652172) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1153035867104346182) (lf 1876131) (lf 1876131)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 783715955963707422) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1008906383364194358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130534360702631992) (lf 128106595147973) (lf 128106595147973)) (lf 16980484301)) (node (node (lf 43432789794827) (lf 963877534855512118) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 900815588220796974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 140751447654408) (lf 5839167571) (lf 5839167571)) (lf 974965)) (node (node (lf 118207768879239) (lf 6715389545532692463640) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 9298167925027583557696) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 7674593222366639472676) (lf 8389402717) (lf 8389402717)) (lf 3359007)) (node (node (lf 1297089471455674392) (lf 900812295054622750) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4362575905) (lf 1130512367651176462) (lf 4362575905) (lf 4362575905)) (node (lf 7315693637) (lf 1153055660998295662) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 4764803079) (lf 100066833752118) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674276) (lf 123156577386574) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1130534361642156102) (lf 44535388872717) (lf 44535388872717)) (lf 16040927441)) (node (node (lf 14026924173) (lf 918844288233209928) (lf 14026924173) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 8264961099116549947444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667591) (lf 1153052356020912142) (lf 7986667591) (lf 7986667591)) (lf 1711436585662906428)) (node (node (lf 1677910037) (lf 7895990173451506008088) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 1008918473160163404) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 9076861023945032040484) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 99517413531813) (lf 810734799982854174) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1130493676490096662) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3211625))) (node (node (node (lf 9740205143286557491204) (lf 864785690951942188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96218744414351) (lf 864785692092792876) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1130537662727225452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880275)) (node (node (lf 14161207443) (lf 1008918473160097859) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 9298167918430513791028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167561) (lf 8707691947592964833302) (lf 5839167561) (lf 5839167561)) (lf 17249050817)) (node (node (lf 10268885140) (lf 819738700702728216) (lf 10268885140) (lf 10268885140)) (node (lf 8389107757) (lf 16844587016) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 1153056756886061112) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506487)) (node (node (lf 10847144907794593103878) (lf 918821191039942686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 138005084799008) (lf 47834058006599) (lf 47834058006599)) (lf 16040911047) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 963857187447930910) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789314) (lf 1130494776941264932) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9076870068535266164902)) (node (node (lf 2885804043) (lf 94568939421740) (lf 2885804043) (lf 2885804043)) (node (lf 855780147877691534) (lf 900814489111822380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806735) (lf 1108016358136594459) (lf 61028331806735) (lf 61028331806735)) (lf 8389566517)) (node (node (lf 10268876947) (lf 138546787237955) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 900819986669961270) (lf 135802102669479) (lf 135802102669479)) (node (lf 712777) (lf 936838887815544864) (lf 712777) (lf 712777)) (lf 3187075)) (node (node (lf 221203) (lf 7527136356769936703512) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 138001997414408) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 8560226106682844512324) (lf 942181) (lf 942181)) (lf 3522875))) (node (node (node (lf 1335431) (lf 819744752580083736) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 963865989043896366) (lf 127554691580068) (lf 127554691580068)) (node (lf 5436416069) (lf 1130531060959739942) (lf 5436416069) (lf 5436416069)) (lf 68726792478797)) (node (node (lf 1155205) (lf 918833290969448500) (lf 1155205) (lf 1155205)) (node (lf 12282388627) (lf 7379508373079091216430) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076936) (lf 891820483057057800) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 7895918115857467949080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 9298059838636526469184) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 1044949469739221024) (lf 1810635) (lf 1810635)) (lf 3490059)) (node (node (lf 122606218043535) (lf 9298077831044803428376) (lf 122606218043535) (lf 122606218043535)) (node (lf 516127) (lf 1130531059214909452) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 9076861048134287851600) (lf 1990891) (lf 1990891)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 918823944785068062) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 918844286421270600) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747652) (lf 1130517868833275972) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449960527)) (node (node (lf 9961593105863866925062) (lf 900825489529700416) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 918829987132964910) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1107962482066194444) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 958569)) (node (node (lf 100615985488007) (lf 774702704428941336) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288604825) (lf 963880277192065096) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980386013) (lf 1153022670682914852) (lf 16980386013) (lf 16980386013)) (lf 3178785)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1130493676355878932) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 4764917767) (lf 112163273637964) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1135030262674980960) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1130533262801600592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17248886993)) (node (node (lf 1704078) (lf 963880282359513160) (lf 1704078) (lf 1704078)) (node (lf 31339772796951) (lf 9298023803242437673012) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 8707691946493453205524) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719037)) (node (node (lf 18143619751945) (lf 7379508360984463310872) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056383) (lf 123151745450062) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9076861025044543668262) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 125905424130181) (lf 8264961087021922041886) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115943860034904130) (lf 1130533258909286422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7986864231) (lf 3309933)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 783720904437121068) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 936838887815544859) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638257833)) (node (node (lf 11476787339) (lf 1135001675037114412) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 918828887621337132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 52232104501263) (lf 140754334679156) (lf 52232104501263) (lf 52232104501263)) (lf 139104664461493)) (node (node (lf 12147957909) (lf 138546787287107) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 918834384776822838) (lf 135801968320663) (lf 135801968320663)) (node (lf 794709) (lf 1062950674377408544) (lf 794709) (lf 794709)) (lf 3326211)) (node (node (lf 12617678988) (lf 8265006119719660945432) (lf 12617678988) (lf 12617678988)) (node (lf 16980091053) (lf 138004682096648) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 9076861041537218084932) (lf 843843) (lf 843843)) (lf 3506497))) (node (node (node (lf 1335443) (lf 83568521404440) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 900818892795478068) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 1130538757541249062) (lf 4899512329) (lf 4899512329)) (lf 13429720636300764741676)) (node (node (lf 1679501) (lf 1008905279020490804) (lf 1679501) (lf 1679501)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 140750642249736) (lf 15101206733) (lf 15101206733)) (lf 135805928259798)) (node (node (lf 87421443301523) (lf 918826693161484312) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 963875879145553984) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 1108013059601661984) (lf 2056415) (lf 2056415)) (lf 3162383)) (node (node (lf 122058542669966) (lf 1134990677303214104) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292335) (lf 1130537656284774412) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1153055660595642472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 1008895937332641822) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 1008916278968844360) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1130537660042870852) (lf 5302231115) (lf 5302231115)) (lf 16040943791)) (node (node (lf 11745222795) (lf 105558753960000) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 963865983540953134) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 9003074034455920082956) (lf 7852433477) (lf 7852433477)) (lf 1693418338862825528)) (node (node (lf 6715326495144419672198) (lf 6641611576436974796824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 833265998702641304) (lf 1135017065582329928) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2072797) (lf 8560226089090658467876) (lf 2072797) (lf 2072797)) (lf 3227941)) (node (node (lf 1466531) (lf 7379481342685233922078) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1130512368053829652) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3514795))) (node (node (node (lf 13355835527) (lf 117659019796566) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 810742496564248620) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 140754334384208) (lf 130306155323589) (lf 130306155323589)) (lf 140753462165712)) (node (node (lf 3422740499) (lf 1008916278633300040) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 9298059832039456702516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 891795194289324054) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9335178535360133824700)) (node (node (lf 1677893641) (lf 7896017195049270280216) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187498) (lf 1135024762163740756) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1153055656166457382) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 6641602578041397330052) (lf 7527172388865490616350) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 137999715434528) (lf 125907840344261) (lf 125907840344261)) (lf 7986798631) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 900814494748966956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1130534359360454692) (lf 57729259987013) (lf 57729259987013)) (lf 1049465172316979368)) (node (node (lf 1206988890263601156) (lf 900815593925050414) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 20401618990) (lf 1008900880974069804) (lf 20401618990) (lf 20401618990)) (node (lf 100949364644900102929465358) (lf 891795194289242120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134706416615604)) (node (node (lf 1237015) (lf 6346391613663047041048) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008906378532257846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794697) (lf 891820483057057824) (lf 794697) (lf 794697)) (lf 3547567)) (node (node (lf 120958896734348) (lf 900803493995544600) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592303) (lf 1130484879725854732) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1153056757691367492) (lf 1925349) (lf 1925349)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 1134990677303123992) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 1135006073419169844) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130517868027969592) (lf 57729796874249) (lf 57729796874249)) (lf 16980484325)) (node (node (lf 13758734477) (lf 100066497511478) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 7379562416274619760686) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712329) (lf 140750776483848) (lf 1712329) (lf 1712329)) (lf 135805122822326)) (node (node (lf 100615985504407) (lf 1008898685709058072) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974313) (lf 1135012667535818816) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1108019656671526944) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 53330676293663) (lf 8265105198911463276568) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1130493675953225742) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1153055660864077932) (lf 7047258181) (lf 7047258181)) (lf 3244369))) (node (node (node (lf 1006706695) (lf 94569275613228) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 963882481718313036) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1130517868967493702) (lf 1679437) (lf 1679437)) (lf 17248936173)) (node (node (lf 96217938911371) (lf 1135012670153392192) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 7674584203072756809742) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 7527055291976643887128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 112155823816780) (lf 417835) (lf 417835)) (node (lf 794719) (lf 9076734923155465437220) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 10773132750418740527108) (lf 7379508364282998194206) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 1130534358286712852) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3309923))) (node (node (node (lf 1188963496369373188) (lf 810742501865848876) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049810471) (lf 7379517379178834346028) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 1130538761970434152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577896691)) (node (node (lf 12013707411) (lf 1135017070347386952) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1008905279020630068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 7674584207470803320854) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 210014103650366)) (node (node (lf 3825410057) (lf 7379517368183718068248) (lf 3825410057) (lf 3825410057)) (node (lf 8389140541) (lf 137998238859272) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474257) (lf 9076861034940148318264) (lf 141302345474257) (lf 141302345474257)) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 8265042151815214858270) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 138004279394336) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257863) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 92369916723224) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 1135001675372658732) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (lf 15906726091)) (node (node (lf 1155211) (lf 1008901980485607470) (lf 1155211) (lf 1155211)) (node (lf 92487031301390908245950482) (lf 8265105209906579554348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 828752495148040200) (lf 53331750412365) (lf 53331750412365)) (lf 974963)) (node (node (lf 47830836387863) (lf 7084261376612771282968) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 900825483825446976) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 936857579513495584) (lf 778267) (lf 778267)) (lf 3260681)) (node (node (lf 86441664369572614550798358) (lf 918817892102406168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9076861042636729712710) (lf 1925351) (lf 1925351)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 900825489865244736) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1130537659237564472) (lf 128107132035271) (lf 128107132035271)) (lf 16980484269)) (node (node (lf 43433863536651) (lf 1008906378532012067) (lf 43433863536651) (lf 43433863536651)) (node (lf 93091568025196665124454420) (lf 900815588623450158) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7718215763) (lf 1108015258624950280) (lf 7718215763) (lf 7718215763)) (lf 7986913337)) (node (node (lf 118209782161559) (lf 7084324427007554584600) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107875993) (lf 918844280784126024) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 7231952429390097743908) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 1297089473536073752) (lf 92369580572702) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362543137) (lf 1130531059349127182) (lf 4362543137) (lf 4362543137)) (node (lf 7315693605) (lf 1153056760912593012) (lf 7315693605) (lf 7315693605)) (lf 3440987))) (node (node (node (lf 1543626759) (lf 105564391891008) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 117659019165780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1130537660177088582) (lf 59928551661581) (lf 59928551661581)) (lf 17248936145)) (node (node (lf 1163404) (lf 109962102161480) (lf 1163404) (lf 1163404)) (node (lf 9002857884217955877012) (lf 7379562419573154644020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 1062930883167911956) (lf 5839052823) (lf 5839052823)) (lf 1711436585126035516)) (node (node (lf 18143619768329) (lf 8264925054926368129048) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 1135019264605585484) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 9076897052742051069988) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 95119098552453) (lf 8264952079822667284510) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1130504671606538262) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 3228009))) (node (node (node (lf 1188989885655097350) (lf 900814494413422636) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131403384971431) (lf 7896071249239915102252) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 1108015258624950299) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224480056519836713138)) (node (node (lf 945853788350218387) (lf 1135019264605519939) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 7379562420672666271798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 712789) (lf 9076861016248450646038) (lf 712789) (lf 712789)) (lf 141304224555201)) (node (node (lf 101165338640532) (lf 7896026202248525037592) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 137999715434504) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 7674737355146901635140) (lf 140752589668560) (lf 140752589668560)) (lf 3277113)) (node (node (lf 10847144912192639614982) (lf 8265060166213724373022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 135247849324571) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911015) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p27473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb439b82730b1e0b4c09584d71df6103401d8ef885a719dc60880ed19ca133471384e709d214d4311836f05a61b9c34942738c32355c6aa86770b9235642fb8c111c4e135c27384e9025a04ac009800501e203bc26685350c42354c00a85930cea1fc43f988030ff220443df84590c9a09cc2b286f4899b1b9434844598bee303c2b18e35087a35241f683eb099a11642904efb8bee0f6426b84ff081a0fb477cc43d1a913bde34f85929de73bcc6a74ef5838617c40ff4d078bf2395210ccd070bf2072c10c8267052d341e1df8d069d1f070c0b182e91d1e01fa779cd4d00ba3bac6a18ef31a7a072c2fc821f1caa085c67b830702ca355c03f8e810bd93bce6a685f10386017476e807f0e421f1c3ad81fd04e23bc66a9865b1ab13bbe13781fc9dd701741e881770d8a1b2c03f8d591aae355439187210bea19dc3c487c70f4e1d6c7748d3d1dd60c3c67b84df080617a4776c65b1aa53bae1e886b51bfe135c6a985e908053ba61e881c30be207fc20182e309ae1ad276fcd4d00ba355c2f6879f0ff61c6476f45ed87a217b426e84029dcf135c3594ee59c361e82771c7890f4d3b863e3875a8eb3070c2f8842307a2335c683817300fe1c8c39087890f8e1e9c3ad8401080607f424884dd04ce354c6ab85fb0d7205462d38652801339b43ed400780e234f40398d4d0be201ac66b80030002001c004826f0eb207f40cc875d0f121e9c20184d709ba05441848d569dbf01fc76ec1731a0d3b6e13881fc8a57169c34844f7879e170426783ec89eb13d429584f69c6701d47194ed989a20fb23e9c3d70fa53b5e0af8d069dab0bd47654ed382ca137c4cc44e58bda13942014ed180fa0c663e38720862f0c5c1b183189d9f172430b4ecb83863b2a3acc1c304de07f406287590e631fd43984ecd838607f4746807c9d97179403281fe880f0f6420342e180de102a16ec2e106ba0b72764c5670af1386603a8e1894eb04e42b584f282ab0ddc1b9837514e905460aa802502a11a6e0e4804b03dd1a5634d85990d293b1e37d857c8ec31fbc3b04ec58d0e1a2459b4ec38bb207da760c6770baa1a4a75fc569035d3af62a48ea09d770ec41d982189d730ebc1884eb78f121f8a0ecc1c1007e09340ec4eb58cee37fa759c0f502293ac607a808b00613abe36887028d6f19dc34b46b38d66168435b40fd81fa14d22c0c603043115fe2c085230afd3ab640c878786b21e4c3c34eab85f6204c3bdc7f90ef53aa61eb85d507f13a9e1eb85d907f13a9635886af061e13c2751c30909e13a862b485789d3f073411a80309d0b01747424e9d85d607fa74dc3ab07893a6601385ae9d2f17c4200c3d108013a561e8806908053a4e150836e9d23072c2ff85ae9d1f07fc746c7910e3139de20f8e769d1701ec3a6c74d1d131ff438d47698fea1da2743c60b03fa39fe3c887da8ecb1fec3b24e779cee39fc03d4e8587a21004741c07b1d031e7c73fc7fb0e3139f635d8c6c9cf710dc20e8b869cf31a145ec467d8b5e1b4c33e85349cef0f440e187550f3e07fc35384028fef0ca41988afe8e271c4c3fb4e7586ee1b6a739c53d0db139c61e783ea9cdf1d2c736c7fb0f3d39ae0e081d89cd30dec36d4e67879e16dc21483ea8e5b1cb43a74e65889e14ec2314dd987623762731c185073e04740cf4e61830a0e8c06181a09cbf0df431586de8ddb1f343e7878e879b152c37643cb879a0d6c1e5470b8e361c2600b870b0e11397631084549cb715cc37b8e59901a1f2272bc5cb07e139560e58305043e085a729c5b903b13946154836e9c9f0a841894e4d81ea054a3bfc7eb0efd392e1eb81c900a600c2168c2c505a20dba724c43d1c7511ce2e8847307f1391e119825a8e6b1ff439a47e98ff61fa2722cbc30a69390e2ec805307e91e6e3e3879a9c831ff43a64e3f8cee1ad271ec43f1c7717dc71a4e3981ee0dba71bc0f50ea7013c16a81148e231c443a9440987b2102271ac3d9081538ce1ec8e329c57077c018473d9c561cf26ebc64505191ed66eb87b49c6718142054e318c06085a717c1cb043138b607a814e9c57203c3e44e2984660a32713c3d9081d3896302840e9c47072c30282189c430e0c1e4472d8fea1cb270fc38507911ec640787b08fcb1fd43f24e1d8da21bb270dc7fd0f2d386630282168e2b1c543da475f90061d7a70bc8010f9538562a68e1387060652708c79b0f8e1d426e2c54d1b8938362a78e0c9c1f1e5c3fe87dc9c1b0e440ca4e0b87360e9455b4e098d0e0dec36e4e0787060f12702c6d30cf214d2701c233051138062ca86b09bff17ec3584dfd8dea37ee40687fe9bf30e041e24df7868e0f126fac3431b9137ce0e681cf06dd37be6f783c09be308cc1304def9b8e1bda6f6cde3078137ae0ee838704b503f607e81ac8ee3200c3b84de987b60f7429a4de7853a0af26f2c2a104660e1c1b74de390021e326f0c331065a259a6efc389021e064a6eec19503220e2408a4ddb867e06026ecc13703591f4e2ea83f68f231fec3aa47178e2e1e42383c7070fa6164a6ebc7ef10291d8e3f787629bab159437b4dd381ea00c2400c803100137463c58dcf901e1cf26e6c8170e871f3c3a1480d901e20326e5c3411b930dfc1e24dc7901a203c3c54dc5816e0e340ca4dc38b4e165c1c8854f03261bbc08786969b8306142ac8399033d) (q (ReplayFast.packedGroup 6 0x7240f94211839608421f9c3d707e50fe61eb83f88dd71b4437546e98da21ba2206c3d908190ab60e782ac898f0f7426341ef839207ba377c6d10ddd0fd61eb83f487e30f5c1f8458180e216026a6c6011aa1341e0388d069a9301d47114d4387ae390a69ec47107e90996097803084bf097c1af826489db10b42764cf78c0238d2672c04509d9335e2fe8e34802717440094ca1875e37923f1c23f012d1d7615781148eb31e243ae475586020dba390c1c304e23a1a311ce7f0c1517b62ab8e5a8b03072c1878e308013002430544ed879e16dc76c440f87a2188a1f6c4d306130f3c1f641ff838607fa139c07103960c3c2c04005994209cc6a1840f0bda33dc00284d70612353427687588bdb001426b83091a9a386469e8eef0872059403f80050bca070c39087c70eb63b2c0fe8ed505c609c46ab8d530d8e3ad46aa440f9a86328413980050c12089c002875909ae0c246a6840f0c0a001436387d51aa9103e3f180048613001421c83d10bc601742018edd1a9109ce0028ca1087209cc6a185ed1dde335c67b80731c4a34f420787550ff61c647708ce504320c243ac4e2583963bb266bceef000a10e40b28e191a7a103c608cc110ea9103e00285e507b2335c779840e9c3300140e58e190fc70c1c3acc6c11aad17b613983d9000a182411380751c4909ce0028ca1087218246a6844b0bc601746a185ed1a7a089c0e18a4d09be137467b8d57061209cc672803702de01f439187210f121f1c3f1875b03fa09c46a985fb1c7d09ce0028439149a13746ab84df19ee0c242f68d3d00ba09cc03587588bdb017400285e308723b4c672803702de01f46a487230bda1e246ab87e31dbd3b4e00284391dea3b4c67b8071060a393277ac05d000a178c1e8843902b205e46a4862319ed350e00286cd1a853bce30285fd1a7a354c76dc1c31db5335e002807500de34f47758cd69ddf016c77781cb1a793bc60e583071c313bbe02d80591a7a33dc776c3051c313bae2f28cca9dd301bc7134ee38b6e177c3054ee1806e01ea76fc603060e38fe71f860b0b6a355276bc6030d5d3ade3f087c70e4201ea74ec7231d6e182a6a7ceb70e4535260028425081530463fd871900fd1e06186807c800b001465043f79d1a01da002cd4f0f020f640028411085e35242e583f718213a2639082950f8e1daa72ac5f71ab3104471a4d5187b201cc276840c98231e0400284111c76353a1fbc01907ed1cbe3fd872e981f092c2de845f0c311fae31482948f3f00ac06d47818f023532092c00f02491e06002842319411cee407878106b1001e39d87eb0e3d00166a78005000e01bc66b8ca100e633dc03a8d3d00aa059403f87210f8e1d6c66585eb1de11cc60e1826f00fe3a340fd40079a9e00146078ca1182234f46a685f10e621e7c0358cd700aa332c3aa87fb0e32001c03d4ccb83863bba3cfcca119ee3b5c6088cf71a9a34f42f883d100aa137c201879f0ff61c6403f8ca08e6305646a68ca1181e0154665813d027605e4672803700f21c8c3c487a70bda1cc2665cc111a7a015467b8ca11a9a17c41e884df08061e7c3fd871902b201fa608c06d01cd1ade26f86b6981f35346508eeb1a851fce2f4849108011ade1e886b68fe30eb40d446b78be21adc3f6c2e91de91f5633b86b0800b001465047bf839638623cbc0691de91c3e00b84031dc61c3a3b2c56b0e6f0eb40d747318d66355a372c3d707ed1ade27484028d6b100406387310f4519d61c1818e8c531d943aa462389be100a310c7fb0e6d162e2c5858305d207fa009c3d7009a004a040c1c30101186630d862e8c2f03b409545bb8092374a2c7c3d105ea139477a84e99dc21e92009c47507e900166a780130009139e09f818088173a0403f401580ba17b2009c0151aa216f46a483d7002617dc20540139a9a004c2fa8ede802701746a885bb1aaa139c39187890f4e17b46ab86770025139e76e807e802716242c187230e421e243e387a70eb6100c77484d709be004c69e42178396085a22cc5f7087a172c30b43eb8386016c040c5ef1d3901fe03f800101010b4e1e7803b07d909ce26b84df19ee08660bc8e4c800b353c00280158cc23562009c6b5061e33da002cd4f1aa23bcc0028d3d00b6004c6a182730e361ff43cb82191c7610f46a483cf00760fb41f584f709a2005422f8d5519ca355c66582cd05ea012467b81791d6500561e7801484e70f6403d80330076352421e85cb07ed086602d81c30e361c843fe87c70f2e1d6c0ff858f0bde355c71d843d1a92005601d83ed09ee13441698d55059a3392009c05b02ee01fc38d87fd0f2e1c843e3875b00b61b146ac8d5700260b8c174845909da33da009c1c303fe17ac77640059aa217dc0e582191a86395410f8cf7042e085402c816505c60c1c133807f1aae1c6c390871909c21ff43e387fb0faa1e5c3b58737025600540098005043e17dc35e8d551ab23b3c21e865b1a920a546a983eb0c52179c77b42199aa209cc0bb85f71c6a10f46a4803b01021c843e3876b0431133611d836e88b317dc1ec840d0d6a10f433b8d4906163552205c43d08150c367448796861700ec27b42d3807613dc6aa85c90d6d09ce1718177039617dc1ec86c50d9635646ab8d55061e0c2c18685c90cee33dc2d7805900fe1c6c39187190ffa1e243fd87d50f2e) (ReplayFast.packedGroup 6 0x386c3c887690502359c0e5872f19a2022c02480c700621d7e07a8cfe8e5f1cbc02780511aba39746c7472f990238ec21e8d8f1cba35741dcc21d1e05031e08b8db30502359c0e5801100de17dc1ec808b0092031c717821500620a9c10f83151c32036a140c5eb1db5031e6d980111902099c14b83b71a660efc6bb80c705023d0a063c18b0092022c03783d91be600c407b810702160dbc13e831b069900466d98cbf19b609d40088d7707721e4439780c71ace341c67f8ed3090e12446d38d9f00ea38f21dcc0111aee1d7c65f80570e321ca403d8077077233440428f451eab3c446764f45877233442088cbf1e8a3d3e2178d8e9e8b1d7c2e580510b0e0fd46ae84571e0f091c04d43b9882232fc7888ced00923c1c6c784350b960ee2783c42f197d1d7e65f8033007200dc6ae8ced0b0f08842e680c9859207d2008ccbf1b663d146688011006600e401d8d5d1b1e17340bb80c90e3201fc208843507731f1c6d340c9997e1e4473680c70192359c6cf82b180ea3922008cf4519a232fc6d980571eb21c6473680c90022367a064cf070fe5031e2f587c2810f0adc7a740119b6631fc13a8cbf1e8a015c7ac871b0e321c743b48f550e5e03240638011001e021c7208295052e0dd41df83b90aca1bd440888170ebe1c943a1824f0562067c0ed82e70b0e0a7a7aacdb3090e3d5421f8da69e8b32fc6d9827500ae00d40428f590e321cbc063848709223d547a28da69eb332fc0bb80769eab32fc02b8db309223d546cf8cff1c76058c03a80771ace1c642f58f578f221f0a7aac4911b3e3d4e0398e3a9ea317147384f398bee3ce27a7c5c303b539762e28e5c9e9b17a401a8f4b89063a127a4c2a106293d1e2fb82e09e8b10fc6cf4f439ace17ac0fe4f4182e634ca783ccbf1e0e10640268d8e9e7f01ec79ece8d03f90fa665f8f2b07d2367a79dc1671a653ce621f82e087d338f46d3845d07d13cde65f8d071e6b05dc6bb43ed87da36d2799c0711e053cc630282149e5717a402e803509063cac2004f07997e104420f84191e0d3cb602b8f2c9e5f057c6994f2d8fe63cae740807884ab0b1c12a4f2988e20fca793c41d0c15002600484009e4b3c2c7384ed39da634ca791c03f048e39aa790c65b1b713c7e02282b503b53c7603282e903fd3c6e2eb81f49e33148c2794f17826603fa78ac3bf147d3c4e2e681f29e13390478441258ae234ca062c05f0e5e188409280c4837f0efc0ba81be9e2305ac6994f0f89a20c22786c0470b720c24785ce1b1e131f743054f05885a3c1212ac25503dd3c1e6d38d8f0b961f1a782c5c51cd638441844f038bf21734650c217042a07d465081f282c305846994f018bb207d277fc381078a0d941304efd8bb207ca77dce410646076a77cc6c91b693bde1c4854d03253bd63668d768ebb011c3ae81da9de71b1c6da447f8e4a1de417d447b88f6149c23f47fb8be201a413884830ff50fa602283e89d2f178c20e84010f4639b43db87db1d2d3bbe14285ff1c5d1fe614287f89b833704711440f80ce103a776c33d07893bae15082d69dcb09fc1b740cb847616ba064c0cb0016032276fc6a313553b7613a864c9da7017c7694ed9875a0f22769c19b0195399e22d8e6687d313441f44ecd86be0652407c5fd1c4d0186030880e9c4701047114ecb83fe13a42014ec38242100a74bc4a50c16115c74b4ebb86b60c6a75ac5cb07e93a9e1c181929d4b011427b4e978b620fd2743c2a301fd39fe29181929cef3b9420147458e8a1482229c4530121399660685349cc30da418d4e5d88ba39c26e0ce0f1c7d11ae046846b1b81396e71f85b7008a1f7470d83089caf178c2004e5380c23baa721c5e503f938fe2db860a9c6313a43cb4e2388ba399a3fdc7fb1bc9370e2e883f49a7b0eac7034ce5813e00c2407ce230be209bc3fd48038e020f2a3fec54903211fee3d3875903f91fe62ff82148feb181420647ef8bde39da3f6c6031d491f6602d8ecc8e43179439047d78b66182a35bc0690d6d1f3e0298ea68f9b1b546e147c787ae34f23e2c0571dd51f0e02d8cca8b1701942c5458f80d2163a272c3d109c91f0603487ec8f7b070472947bb893e39920d0c1850341075e0e081d683b707040ed43e7879e0f9a1f4c3cf07d1068e0c281a2833f06140cf41fb838607ea201c3d1080507f60e181fc87ff0f441ff4793885a3392079c79301e51d163c987448e671f3c39940898f9e02223d7c7cf0f991e263e787ae8e471e24391470d8f8e1c323d2c7c70f491c163f787048f5b1fbc3d647738ff21dca393c8030e4d1c9640187248f57200c3d5476d901e1db23bbc80f0eed1ede3fa87b68e931fd43a4429f8ffa0a7a395c7fd0e55005e3fd80168b271f642c947858fae164a290c7c50a411e0e3e085208edb1eec29047338f861482393c7bd0a410d663c283588e4b1e0c1ac429f8eda0a7a079c73301e5022639380888e0b1c9404440178e0a005a386c70d002d388e2f88069090a10023f9c0630fe50056211801485c30f641704e1983963aea6fcc1c91d8507662df81d89bcb01a474b4dc187b639721e6c6d10799355e2b18e609aab0eac6fc447387ae11ca6a9c3d71cad19fe369867e847b073411e421583960852109c1cb042511561ed84549aa306dc6e041f7839207da0fac1c903e907c60e481f083e7))) (q (q (ReplayFast.packedGroup 6 0x1f4c0628d670b0617c42f28d9f1b56185c6ae8f2319a2012427580251c7a039a0dfcd771d1232fc66d80570e5e363c01d807b0e3a1d2469981bf002215c46d38db98cbe36e2754ce89197e336c02b872f1b1e00ec03d87190f2203146b3858319953a2665f8f4f0e5f3a246688edb1b56031c6d3872f1d513b6e65f84391d533b6c0628d67197e336c38c87910dce1f163e28daa9d133a246d587d300a23b940628d670bca32fc66d808507e6115c75487570f853aa665f80351d513b960628d67197e3a246d585e519b6104479b8f570e313a2666d8cbf006a03146b38e891b3e17c42118ee50882369c2428e849dcb1f4c2e580510dc93aa639580989d13172c3e98051087a1b9271dc037085e3c3a650c04b03e51f4e67686e71b5603146b38cbf006e336c02b8e530eb60c640b780768ebf107c3aec65d1b4d1b9e79080108cf71d340ed4617809e161a275c5c50eb90fbe2ec805319410fb670d8cbf006a0c0439587e303e10c062d885d90bae0fb46c742cf809e0b3c1c681ee84ff013c2eb82d503e909562268e34833b01341f940c5997e336c02b80c5033a09546cf8edd0601095612a827f0c2e334402686c71d5236d2141c4eb1c4d095630b8cd1002217fc03a8d5904fe182465f8c8108e219c412a83ef0ebe1c6c72086cd0d8e35dc6da821b1aba00e42dc81db055e1a5434b86e70b4e19ec32982831dc91d7e65f807b00fe00e40bb87d31ab9185e00885ff00ea356465f803500f61c6c72083010b2316e4791427f997e363c218803b00f60c643f08e3f0bc6367c6dc860904fd0c0671d8d5c852f0ea46fa427f8022197c226825580ea00442ff8e34833b066c00840c599b60044062819b9e4236aa062c6cd197e00442ff8057190235dc06282130f7e085c141827f1b3e009400c80711dba33fc6ae8f4506de0b0c156859903e903166bb8cbf002217fc02b8c8105c60c14181830119fe1d7c133827f04160dbc0628033033635740258053009e33446c78ced010a0f3c21885b701da01ec38d83190e121f842c8860a833700cc65f85b91dba367c7138e3509ae104403d871b0e321c7472086210ed23c8c0ed829719a20abc1db804906a633b40ac8616818b0dc46bb8cbf00ae31fc7a28d9f1c4e38d426b841104aa357401c85b900f61c6c38c871d1c8218843b481db1cd60a5c1578241076e0d4c0ac80c5025606740cd80ef0e4a1e341e04255997e09541638cd103de3cdc11f8e889e8b32fc02b8edd1aba09547a28cd09dbb178c2128edc8ebf0c1467f8301060600442ff8cbf00ae0854011801900ea367c21285e30ebe357476ec0390b723b4a3afcc811dba3d1466882550ebd3d162f18cbf084a3cdc7a1c7191cda103a76ec1ef03e60b1c2cb8db3847a0dba2c2c03b00f904962d385970d2d00466d980111b56049466885851dba35747a0c5b90bbe3c247914f37806a3ca602b807a9e0703d416481149dbb3b7438c87911b6632fc7818d671e23016c1404f039dba0c643f085851b6600446d585df1c7e182c6c785b10b6a1b340298db51aee0b2c10d81f49c4b086c7124edd8b0a3b6e65f8f4100fd3b4e74e807a9cab176402986e48b0b32fc00884391b5504960088dab197e049420884370862369c6c7804d1e51075e03d8cbe824b049465f8e5519b6015c03d8e5519b6075c6cf8db3002236ac2ef871906321fa43f08e3f0c16363c2c285b11dba129c2438da69cab004406e866a9c771b343e9c21b1aed1e8e0bb807e8ebf09441b741259b6600446d581d71b3e32fc01d8d8f007235742ec84a71b4e00dc67680330bbe1e8c6da85b5024a182c24387e119b60c64045806f00fe34cc725815f0ebd129e21d8488824b00446d58033197e00e46ae803b1b1e00dc67687a31b6a16d46d985df0c161f7c3db8125094d1e8e2ec83e985aa02c61fc80b103ed075e6d980111b56177c65f805d0fa6100474287a3006600e401d87b71aba363c1f485d903ae369a3e9c4910906336c06e8da687d332fc01c803b1aba363c2ec847107f1075e252845707f100262ef84830011031e2e584410911004665f80c71b3e108c6d980c71b3e17a465f805d07d2363c2e580111ace09c43fd81fd1b4e1d6c2208319091201ec01a8cd080230fa46c78db3018e367c2f48cbf00ba0044640806d0f8e35740eb80391e96369a3e3c0530771075e2e584410912334465f8d5d007201ec38d8e4104be091c79181d7142e170c10f8db51aee0ad4676848d80a21f4a244c04d0f8d0fa66d980c71b3e17a465f805d002231fc01d8e8500f6122424684830e361c6438e8e1b1c821e4473687690502100c6b383e91aba171479183091ce214fc25e85bb88ca1eb43c143e987d2103c67f43e98bf201b410e821504ce341c6bb8d33077e0a5a063c0111b6632fc640806f1e72369c063800100b2016c67f8d671e6e10d403f871b1c76386c6c785bb1aba0ee4025804f19a20fa467645bb9e72369c65f8435039601bc1ec8e5d1da63344676808b0b75031e008806f1caa36cc65f80c719da00dc78880770e321e441408d670e36386c0088f391b4e01bc6408e3b1b1e0fa46688ed31aba012c1dc4ed3997e00dc2e28f0e9c7701bc72440c780223ce46d3806f197e1cbc063803b1c92363a397c435197d031e6d980111e72369c03783d9197e01ec38d87190e3a) (ReplayFast.packedGroup 6 0x1d4e1a383ca8e93035414647358f122022397c3a91c411c7e22a85348dcf02b40ca462187520cd46e44589809e07ba2c3c3a703461bd4276c1170d3a0c52275c201050d13562e681f08953152470944518a920652200c07308110f1e1d4833d078d0196200806500d2019c64a40658802328c0328c968803016402d805d19f10fb602d84230be201f4740840287d31714791433380ae01da0ebc16d1e3e00463a6807e801f0044790800e833701ac6e941278be207f2082c76d01db1ee426a40c59d06100a058ce8b1e4502267068694801f32fc6d5819b1aba003c02c805b00ba33fc6b38d9f1c4a3bd2007cdab0112367c0588ced020a066c6ae80110bfa03140378d59197e00dc0eb83190fc21c743b487190c421e4438d8e2709ae0bcc007844d02de1b1c36680531b6a35dc10d82cb1ace37e40e185e51c8607fc11f860b04ce0b8c14c8589076e0d341998cff01da049c38481990106036a199c1331c96022c0744105802217f4062806f1ab20bcc65f843b020902c66d58ef50162066c6ae804f1b5602246cf80110bfa03140378d59001e32fc10d82c91ace17941f487db0fbe1f843c88769063207fc171834d076e075c01d833287d336ac007819b1aba086c6b385e5016202246cf83e9063236ac00885fd018a01bc6ac819b1aba32fc30585b51b6a1d4c07a807f02ca33fa1f4cdab001e066c6ae821b1ace179416480b1009e02246cf80110bfa03140378d590eb61dac0ff82e3069a0edc71f83339b1e37e411f8298816302246cf8011018a0bcc0588db9089902c60cd8d5d0f9e115c65f8011018a01bc2fe8d5902b201fc38e87b705e610ec6d38d330ae212a2044ccbf011200cc01d8037006a363c6768cd1033635742ec8333059202c2199c19b1aba17646d58d770d920fa46da409d80da3bba044ccbf1b5610940eb87191cda178c2078d33018a36ac2f18cbf084a066c6ae81d70e3239b420184d719fe1e441998d670f2e0b8c721826703760664035871b0e561cd438e874906321f841f684eb1aee0864676809d19a202240458e4b020b0b446c74089997e1e44721826919fe178c2128e6d0806135c3cb82e3018a01ac6bb821919da0e740e1840107a202e463f80eb002e1144044877d05f60a7408241bb80d61e7c0ab409d997e36ac21285e3033635740dd82911c7e02746c784570f9d13ae007831d04550cce062806b0336357465f8dab084a075c38c87910bc639b420183ed0e3e1dfc38e87490e361cac00780111dde0a1410d8d77066600ac0a080da8667066c6ae8cbf1b5610943648db50bae0b8c062806b07f6072469983bf06660abc2758cd10096022c06d8e4b0062037409b8447105513ae1df81bb0332036c00d80830fc607da1f6c4d7033635740078cbf07da13ac67f84ed04363cd2276c00f1ace08ac3cb82e304323d52275c00f197e058c0908d770f2e086c6b343ed818a01b40358d6719fe04843cb42cf80723a2c2c8419b997e066c6cf805d1dba36aa0cdc1d1001e031400885fd00de389c0cd8cd1011608b41138eef050a0b3c18180db0ad606b2167ceef050a052c06d419b9b5600442fe80c500de356465f803903a2003c2c8822d044e1d447778319060a01ec02c8cfe801f0b3c65f8011018a06fc6b3805b001e357401c807b06321f840cd85e5060316e430542cf818a004465f841105e6367c21282cf1b550bce0378cd6859f00443af8cbe801f004465f84eb001e104466b8d9f084a107c3ae8daa801f0b3c676827f1b6a32fc00880c5037e359c02d800f1b3e13ac66b82f30d8e36aa179c04f197e10f42c38d8f1aee0bbe01d81770f0213da167c011059e363c0cd8cbf002203140df8d6700b60b4601b8ee1061a13b2167c4eb001e367c0088cd700a6176421e81f51b561b1c6da82cb1de9058602580e8801f0044007819a811f135c1718eca801f003c676827f1de5003e0478161002203140df8d670be20f4465f805b006e01f438d8719063239b43f08de50806003c1658db50b6a182a007c55b197e00dc70d8301002203140df8d670172191463f81f500a6012c6c78cd10b6e0c2471183ed097a003c179408f82c2004406281bf1ace17c42758cbf00b632046bb82ef059e33b401b807d0e361c6470d87350f2239b4180879708060b8c26b86c91b6a0b442db8d8f00a607d415786e70056023c0d281568dcf32fc01b8e4b01d60412168c011018a06fc6b385f11aee32fc0b0805b059e33b401b8e9d00f9023e00d808f05a207d2167c27f1df1058665f8f35197e05841648f3b19d905860b08cff1eaa13ac0e480c5009e03d416781f503de166c0188e9f01160982275ccbf018a01ac67f8f2f197e03140378d9f0dce36ac2128011037e359c2f8806b19fe3d0c03f42f39c36016c0e1803b0b6e1c241848e7108a214fc24b87150f050bbe00880c5037e359c2f88cff197e016c7478d76837f01b43fc40c5837e3a2465f8cdb00ae1cbc6c7803b00f61c643c887d3018a359c1778d5d009e161c3e242ef997e1cbc6c7803b1d12336c02b807b0e36386c0df87d309d613dc754817919fe056418e8e41020203146b38c7f1cd6076c1bc82410e620bbc1798edb8e76332e3b782bc89d73a2465f8cdb00ae1cbc6c7803b00f61c643c880c51ace332c0df8e89197e336c02b872f1b1e00ec03d871b1c82)) (q (ReplayFast.packedGroup 6 0x3aa45a5447f84263d9c1e3847e95df02bc0c8447f863a11fa56dc29d1b6111fe2a484b901ce03a405c80af1b2e05547648d6315b62bbc5a9847f16192b6e1cc8b0315d62b6c2af812312821daa581c3990d0e36d45848b030abe1a8c6fe86e09b6b0e640c2829d1de62d046d8c6870dc21ffc402873b0ee63daa6cbca7b15be2c9c57f8b1d06fa1a1c2b2876b1ae337ec3704d6394ee29b4544847f853a3bca109c3c71ece11fc6d382128d9f19140fc83ab0511084e1c182131f321b3c7768a4f0ab2358c51c44a9821e12a40c782d7014e175c0f94d6394a2292c70a8d5d0c56291a401c53d1c111c4e3438db884271b3c37e83cb06860e143cf8eed0a9e38343758e1d0d3618dc00986970b4219dc7678213149e1c4c2878b068e271a946b18db11b2e35c42f2850f1e191b3e1a386cf10063e62367c3470d9e1c4c7bc8383068e3bb47398aed15de2b6c2ac837d0a7a1dac6da87c49ce7043c0c146cf8d9e1c4e38087528d9f3e841c18f9f068e3de477683a70ab20de40c28e731ee63ab4408881304621dc43bd87130d9e2b12739cb0d156214f470487ff101a39cc6ea4fa3898a03fa7d0c185074e15941c183791f3e3bb45618b0b04623ab27cfc3ab1bed38761c28e1c9f0b15941d386a91f093e761c18eec9f3701b41084dd5874e37527ccca8b0a1e2a1a7cbcb3f0a1e2d0a7caca4b0a1e293a7c9cac30a1e2afa7c8c10f031d3e3e2e981f29f1b0eac6fa4f8b8a861b7a756c6a5053a3ab437a4f8988ca113c5a44f8784820ae2716c30500e238b27c2c1231f071be44a0cdcd034511fe1e38f671b4e25044cd8a8b070638545a1856508fe2d541be862b0a861b7c3ff880d0ed62c2c1d483c50676293a23fc383074e061437e854f0dd61e7c1e583c903262b0c18e82cd075208c45768b0b06f21a9408e829d08fd25060c28559036a25041c183a71c2a264c29d8f83133a1bf42a786eb0f3e0f2c1e4819312aa0b341d4823112ce25dc1bc8f73053a3ab27c1c62b06fa0e0c36f87ff101a1dac4bb83a9078a0cec4964dd78172375a7c0cdfb0fa53dfe1d48e069efb04040c746cf853a0e8434383230d4a0aec36782f903a218240fc82249ef71a1c7344f798dfa0f2a7bbc5d70ba61bba7bac343079538560578e149ee7155c3af46e18c56150c3704f71872238727b7c5431cbd3d9e7b389f69edb0cfc1114f6b86ae090415d4f69889e11927b3c549097215e42b389f509fe27ca7b2c5670af93d8e37d857e9eb7082c75c43c7878e3d6a31ac63b0c6a16ba7b0c39b1ebf15747544f5d87361bd27adcd5913ef27dc4f94eed87523bb27acc33b078927de28789f69eaf2034373c5570ed50f1e1e386e71ab23d566d68b249e9f13fc5914f4b874e3aa27a1c4af0a8a15e2054c0a91e853d160ee82d69e8702840184f3b83ba088a79bc2a105b53b96296847c9d3b1a747724cdb88fa11e42e886e48e671ccc40446e78dce0f1c66d8d59071a06dc6d580ad13360654706818f0a6e2d54080810f021a041c5a68aed0d160efc1bb86dd100a1dcc2cc82c105360a740e88b0b04b60d9474f813b0622081c52746e799b60c7474e86e7036e3564056899b071a0654706818f169a14dc5aa8101021e2bb479ac29d0d161662797c7ff101a3c862b2876a8e6b1cd42304ef9889e1182373c3c719b626143738e8f1d1236d45934e89870e3a22373c3c719b6261474e831d071a371458e8b210a7e1b9c056854f031e2c9c080810f15be3bd614e859986f61662779c39f0abe048c35381a305f61dec3a04eef815a037a6acc38d1ab13a761c68e9c9dcb04fc2794e9d99b60f1c6ac8e9c9d971bec6cf4ea98d461bd274ece9d130a06dc4cd4e9d9d3a2c2c19f8a4e9d3b06dc6d6c50f164136ae46481b711e5340e056818f04c2096c08687b98ba607d22ccc2bd0ee6201436e44a9821e0b6a1e3c4a91b560e042cc83c707920f2c1b28343068e1ee42a786e68f73294418e87b916162b6c29e80ad06f61a1c704818f04b6201408081d10ee60b023dcc5650ed620444008a4f0a7a38242878ae88b333a3c2548dab07021ee419e8343068e1a54056818f02f2043407480df0cbe199c33282611be2097c11a81f501b616c42cc859500aa01bc03686b109ea340c6da8dc91b7635b43908dac9a071a546814e8f815a38323dcc7b91ba72d542878b4e8f733a3c2b283a707020f141d48d550f72374c3ff880d0dee1dac739c64b1609374e6da8dd3169a359c5764dd39ba639ca747c3811d13043c711c0ad031d374e31280ad1dfd372635186a51611340e5868aef16a62d3c35281230d12340a6dcc689169d2a9e03680308f732b145538abf15621ee46b34db58d0a1a1c5744dab99b612a46c74da78e02367e25c857e9b1f266c6bbc50f132d35763b58685102220047394cdb836606d46ae8cda9acf15047044d5d895233e26acc5490dcd34ce35282fa99ff1a1436c4cf98a2a2d32676c2cd0d29336e65f85491649335e0398e2c895302b42544cd184de0bda65fc38d0dcd328e2b48dd88ebb0ecc3ae4c97874e1bd464acdcd034132062b0844f0fc531fe32586f68ff320444008e088fc71bdc3da84968fa7150434286dc8f8b37ec36e47b99bf61daa2bdc5670af51e7e1d583c88f1304042a48ea68f031aa437a477f8ac21dae1d0875f8d4a1bd23aec0d51d7d) (ReplayFast.packedGroup 6 0x37062148dc08e63016c3984cdb893e336a03bc03700ed325e2b28c969e57107c7954e5d807e3972787c0451e1d03ce0c380f28e0b0624382429f838e0a7a7f4c5651fd11e061d087809ea3011c7a8412780d2049a0f8c5d703e10c2e217830a850717f41414e2d82f238b2370c37d0dc1139603384e49fdf0eb475f464d892217a413a861b0c990d562e983549fb717547ed4efd80a63bf225dc54f09751fd603a87f49bf3014c6fc4fed875a11fa7f5c2751ba93fa61d386f49d73080475c47818aba1e02176c5651b9e20340cf82ed0de93f9e10182229fcb08143288e029fc70d941ad825c823f157c08f819e9fc302b40744e1f8dfa387a72cce590de913ae1d784ea8a43113c29f85209fbf06bc0444aa785120a340458aa69fbb0ddc3e94e778a9a06521aac04b04b207da17fc03b0b6e178c17f807d0e361c6470d8e6d061213fc7c442ff8bc600ec2db85150a1639dc18442fd85fe0d5417e4e4380b6390a7edc05107f13f6602385c506113f5e28d85190a162d427eac2af0d29188e31181fc9fa701ac06d4fd18b6e10b43904fcf868e088a7e6c0470b8a39aa74cc21d1f7900a60148e989f8317a47e04ed19e3e05b476887509f4f120c7d341d78b8a075a78fc5c51e3d3f2e3ce872300fd3f2602d87209f8f115c7e2c5b71ce13f0e2f887c29f8312447424fbf887611bc6a14fbd8096174c12c81f29f770c347704fb984de058c17483331d1a07ea7dbc5c5008e3a2e7458e6a9f6b058c03f4fb38aca06827d8c01901b53ebe6e883c09e6301d47984fad8aca3c846e68e629f5716443b3c76705293d3620f8f4c8fd709c43f582808d6f108c35b4fa982ca137c1f64e11808e17141f48e111ce10fde02d83f705013e9e2f48e848e5b1cb404d4d63809e358a7d2c05d1d0600527d0c0db01bd3e7e182822c9dbb017476e4f9180d21c8235ac0630d693e2602e84029ee718747484f71860e1ac27b6c05d1ed305dc03e4f678b3e190a2c9c7110b2507661758a2a802300440ec407780b2056c03b4ed380ba16cc21285e31da53d3e186807a8fcf1f9c3cd8e708ecf39043b34f4b84ea0a52786c5f9042918a613885eb00b60a5431481fc9c8b09c47224f099d1a01ea754c3990781397e78487bc87df181403a83ee83e30b2c0f8463984020cfc11546338c6618e42d74dfd8a7a37b436f4de7839a072c1434db59c1a01242304dab828605240184d718412089a6b1c2d50e1d33a611c828c99b714ec7b44b558c6e18c42d74b438d1a1a3c2d74adb876215ac0a581ac958716842ca86969283113422285f71c4d23be1d88137035123b62b58139035511fe2b5813903590f1e1d88147035102561008eb904560da432d828881133d9c23f81b30112265c27f80948427080414540959ece084c04483c7012a11fc0d98b0313311ec62ca859f0c8619aa3b0c20106a512ee1c886ea88ff084c04489850a2a2c82232c3a712810f1e0da81b71309025659281b3133502261098f67078e11fc6d58f55036e022404a424f8a9e3dc2044c24f01122a2c0c28399049e2bb434088ef012602bc04f80a716861c3c25d8b5508c204040838b4d006214fc527818507320cb41ba828f16160a7415e87750f5a119412285651d59119614884651586132e06980e689770cb41ba8db1053a2c2c1488ac3149e08047b644618a9e358a127ca4f01e3043c1a28182812b3d546d581b715160dd41cc8185012a024c057809f014e2d0c078846116aa150c31586e10ffe201c3d6824f031a2d345a484cb077e33a45278345067e2bb456d8b0a88cb126c7c4424f836e024c04f80a701e211845aa80af168611940c9824f021e2bb2232c1b7012602bc5a1809f014e03c42308b550c560dd4370880705222b0c3d687ff1b9e150c4778399030a0d740c58b490ac6113c232876d093612ec07380b901a6068c018811701fd093e1ba86e1100e1d8440287730c5623bc0c98101020e093c0188a4f03a20a3c585831f1bcd1186477854f0722358c37586ef020e199401880e701a60a4456140f1836e03c45aa854f1b6a2bb43448b4c81e306dc3428b4c812b2a2c1ba88f111da0e647068b55169a150466d8b430c5603a406f849b01722d2404a86e10d162bac5764095889e158c0c287ff100e373c3d8876d0f5a118423283e5012a03c266dc4b101d11c3e2eb81f6857f153c6da428f867e081c111424f849e0d5c15f428b851e0d9414540f18346125424b80f109c6019c2f4870e95d70e247c844cb830a158c227876d0996119a51fc55f1e9511fe109847f0a9228fa544ce05098d2a1e3998e5e8b7714fc2dd447f950e13fc7b383990aca2bac543837308fe1bd440888010fa62c0c66d447f878e11fc6dc86a515122c0c5848291158229341008f0d044608ac08685cd03ed336e7658b52960715247544a8994ee139c5444a878a922a1c25780af0af21ff4296810d19b52a1e76583c71ece0e642b28aeb06e615246fe8567169e2cfc5438b030e2635c2786c47f03052bae6dc8ae91b72152427f8aeb1d5312e47644e1d8e2e14826fec4b90af111fe23f8db98a92377a6dac10f1ac511fe765847e9b2f02bc7064d638722064a51fcb2109723b247a7447f88fe0cfc6b18213147d358e23f833f078e055452885491ece0e6425c8ec9149a159435186f5102220043e98a4a9607)))) (q (q (ReplayFast.packedGroup 6 0x18142d7500388ea400a72cce590ae543f62ab8f5ca1f70d8c1ad82d8a1f3153c37750f7873617b216ec4371e810b1680e819283d30e1c0f482dd058a0b5a87ac5d30c850a8e26282a2a1e7181431949938a32264a295c5cf0a56190a878c5c90b9a0b62829c38b20a543be877898b0a0a2cca877c51109f62632876d0ed136a14145b750ed8a2213ec4dc50eb8a06143c50342c5870e0b12874c38b16861bba873c54d08ed439613984eea1c7072487140ab815600c278bc59d0b52190a151c2a31e2d3d9e2ca8f66a027012480950e38396088a870c5d107e1400e2e89002858f1464281850f13610b0e16382c2a1bf175434850dd8a06143c59950db871240366f9900d06dd43662d085950d2141060e481cf2081435e30883f8a1ab1464492c50f1249434e2878a0a9cef02bc73b50418b5a167482050d1836a20a26f6cfdd06ee37b2867c8011edd43362878932a19715641cc873d8ae61cf40d050c98a32430a6d6c5171b59431e28789fca18b149407f50c38a1e262a2afc53d06ee3f7436f89470c562682091c55f0246068a229c1b308a51ee6130804f0f7143066fd86dea17f0a7485a50bd8d3616240c750a78bae1a4a57bcaf7214e2bf257bc68715ed3b4601d8ed08e9b01f43a68e6aa13f427c57e50bb816604340c750b9868a078c11140b58a9a043405a507d826241f285bcf2f1acd3aae0918eaaa02b15ac80a44ed875e13b257bc68515ed41c61b982bc816b02d40c85061a0c20af213bc80d205a09da3eac3770dbd04a640681290a3e1daa33bcd7d1af61f5433b90708cfb180433e45978b2a165a3a0c7411cc542ce1a38f788e831d043bd90b2a16b08c41bc8724a1671a9481a50b18a86382281ac29d064240d20a8c5a102a1047e1d3811f1ebd42be00d802b022940862308db502293ae61d78201074e159475c9021062542b61c18ed883c3078412f50ab8baa1a5a81fc613207d42a619082faa14f1a245b850a583a2189412f50a38ac228126e3cdc71e41421e851908715c9428e19683231601114e1d3845285770a7415d50a184020ebc7014def873637ba155c6d305560dba6ebcdcf101a375a848c68b0a82040c2cc4b698aba15845b44f5986e6423a096c3a91eb104a614e9090801b04b40068128a13f0c7c58d509d83be08b284dc1c9039608922cbc5970ca537de1d68df6a13304847554315854e0c5284bc5e503fd42561d6909387020f22848c6a504ed423e1cd907ea11b1e2c4068f5ea117137c0cf50898bee16ba843c32715b906c61d881b0a10b19dc56186b0a1070eb470f43598ee60d62840c289067e0da475c507f865a0f0283ec2a71d713aae1d086a91d561e0283dc5cd03e913b66e7880d09da0da46eb50799bf63d7a83bc3950781375e1d38dd6a0eb1a742795073853a204440987710ef60af40ae82faa0e31654349506f8ff23c82836c80d0d3a3d72780c0531e0141ae0258f1aa0971a9482550378756387a812c1e320493ece2b283a7033d37461d38fb299f340dc6e844a9871212a24cdc99b0a3633e24cdc9b30a26266a81bd01b206d374680d8b0088a70f046e88e62814b08e40528452a0d30e6c2b083c11b8e1daa833c64501720a2a178c2f10ffd41960e681cb051132566ea83a70aca3252266c6d509990bc640682f10c8a3752178c39f030a373c4068fb305e202e439d822f0519051e0a3814100610bc61d085651fd20bc40cf5055a0aa12ea5b6c51516d9380633b8e010d2140e66fd903889db15941d38dcf101a13b2831c2d70bae0b6a830c10108c1403e16c85d3201d417e1be87d28c7b205c37c454b8a9618f4377411f902e1d0c08f4277873a20343bb82770e7541762fc8e2ea0b7116c7a841b18ad6052c0d850598c021ac2385c70b00f9415e1d68df4a0ab0b3423050538a9e118416686ee8fc715843f14f5b82763d6a162c369058a097280bd0171485408634e81172041414637e863f049d413e37e863f0cd141362948ff6a0971a8c58c504985420c42823c1ad00d606ba822c7ff101a1e02821c2711a69410634882d8a07f183c2d7503d8c9634d281dc5f50d6140e61d28f5ea06f0ca44c75035823a0bea819c1170635398e2b28e62a0630e5419283c0a05f0ddc36e502d8a3e1bd213bc2770de540ae2b086f4a0531a7432286f8a04f077412f502582220b5a1e6c63d079931fe2b08c7ea04701ac0be4fff9ffe2062810cfe91b9a067a276cfe909da067a80fc20d1c050d5e1cd83569baf37546eb8fb29dcb148c77242378daa08dc1b743578ffe202c176c2ed1ffd099609a826484ef0d5c13b82f881b3200436f40d781b2035a16ec1e902220b7280ec10b022600c280dc331064e260280ccdd10341405e1988936a02b36ac0d640d781ae00c2809c109006140460d680fd02a519fe152867ea01f0b6416d804f03e540361518030819737cc065836ea0170e641ca89e6a01301b410b500783ba089a802cfaf1cc5400e02683f885870b0c1b750018592097a7ffc71707813ff61cc81a082ff045c0bf4ffb83ca08b27fcc23909d53fde1c481929feb08cc12e4ff38c9e19442d742ff882e0bfa7dcc05b1f713fc62f287d69bfb0ddc6fe4f6980b63da27b6c4231ed93e962118fa49ed70de47b54d5d8aae3572168c42d05a13c160238f04801310740044f278bc63c9a799c21d1e65) (q (ReplayFast.packedGroup 6 0xdc5e649858daa44ba4bbcc4d0daa44b462847c3a22e179430545ef8da61b442c7406180b600542f2814b050217bc03082cb059232145eb85b5006e04863058d4f1d29018602d82811ca62f0c2ec83d70bca07fc17186d50a6614bc29481c900c2322433e8c5d1056441403f8bab06aa31ec7f887db1cda303c0908be900d61f0a415c7191cda3b9c607406180b60a0436986d10d7601823e1c05b06aa022c63d8e4b1fe203d43f08bd706323b822f7c0151ca644ac2f2805b03fe052c36986d10bf617bc3d291050f8620ac7f886bb116a25dc1aa90a7175d25de36986d1214e31f245ac5d90daa1b4416581dd18fa2ebc23a8642905700540a585e500b607fc729912b0bf617bc3d287c30fb639b489a47c380b644141718bc5176201ec03f803702b22f6c1648355001e3fc43ed8e6d181e135c0908beb00d639323d2c5e50da61b4438c83191cda1f84607860b0d4e16d42c78c8c8bdf44ac2fd85fd0da61b4463086bb18be163e16590a683f703745d54061a14e321200ac14b044207245c58c27105601842f783d700a644ac2ee85fd0bf6316463b858f17ca00543ad87c3177e25dc0fd40158f4a00522f7c14b04422e2c624803b00c220ac61381fb0eb60c6474a41fb80b61b540fd8c770bde07f40ff82670ca617f462c9135094f1e9c3918e9483f71b5436985fb1bfe194c171826703f50186030882b029608845c58c2700b631cc140875b0632129c624873180763a52253cc2700b631cc140875b063244145d3804b0f4a17ac0e483d70bb2129c62c8de50922103c5df8be512ee1cc2030c82b029608845c58c2700b6018463982810eb61fac18c823f00f600ec01b8c4917a60b246fc406182960884632882b184e018445a85fd05e644ac22648b5844231644c2912b011e22d463b4985844231645c58c650392168c2fd8c770b1e2f9445a80530fde25de0358035006e2e9c7588bd2916b31645c58c65189200ec3f74061984e1b541b68367050e2efc3298061113317f462c482b829608845c587f7085e312240ec6d506da0d9c2fe82f3050e194a3fbc4111ca91cc6613805b18e63c2414046a9a25617f4639823f0c5117c60ac8eb2829708ac307814a89d31a8c64843df8fee25dc1938984829707242e6908907be226435486d50da644ac2d784e9188a00ec0a5842b18ae11963338c628297308c08b86d30be21a7435786b1029604fc17181770e6220747f4856508c917c6611805b18c23c241f544e986ce0dac274803b083220ac18985f106d60d9c18986150d4a22d22f8cc2f0be2185445a83290fb23244138865b191120ae27484190da61abc358813f02ee18544154e319c62303a274c6d3184217c48a48c510d5e1ac426b82e3228a1e5c2748f88a29330842f883eb0eb61e9402e86a318aa100c20f8667188d0f7e8a4889903922e2c2e6860f22562e141ef9089170e2e0436a86d30b5e455c5c99145011f17c403486d30d5e023c358515797020d9c1b5869d05d60c4c8ab86151169455e5c384131712199c5ca50898daa1b4c1ec9088a2ab1b54299852f0a52314462283d90cf9454e01a8037172d45462ec914f8da61b44348514d8d922e428a5c5fb171d436636886bb21b230fa44cc899186644ac8a4860f187122661158b83229630d420c81c90b9a183c60f86d506da1b4c1b385af229a0a2461e82710c2a22628a6c65b1885452e36a86d303920f648a48c390b9a42228a4c6090455451e22f8e708b0b10c42c24bdf9c360c2a354c22b0c1e1aa245ecc5508322e52354c1c906d60d9c188822b0b9a40ec36a86d3225616bc115852f0a620f6427c836b06ce0c4430a86a9228e22f45c98c610832314245ec8bd05d60bd45ef51479702308c20c8c20917b1a8c45e46a98a5e14c41ec84f906d60d9c18888b511d61aa46208c2f05d22faa8a2d145170a108c6225145882a10bc5c3503b8da640ea8a1cc350d92317a8a0c42d227f10cc623513d98da1b0c61b513b98861b0c6485139884210b462251378bae1a4289ac6a9181d44ce3618c60a2631a0431286d8a25f17f4329512d8bf6194a895c6d50da607241eb85d90b5d449e1338652a247448c60f8c330bca38fa891c3d90daa14cc369852f0a520724891867d0b5e17f489391298d863142893cee30d863222892cc7b1dc6312a891c5d30bae44842f286c9185944863eb911f8d9231f288ec6c3185d446e36686c11881446662c8c4908322e2a88bc5b70b6a313a37fc3850dfd44561248e6aa22717cc2ff82268c471794311463d8aca0e946ab864b0e8618f2888c1ad0111443e1939076a21b15a41d681aca21700ec2de83088e9b09243a6506b859641aa884d109196e10bc6c25109882a108c657510785c61e443cb5105806a01ea84cc03900f53a5602d807a981f17c474a47e788be01043f38c0e9cb3155c72c4a4f87c2293a80ac3ad20291bfe37f86eaa0ff0a7484c43cd870a1bf41e6507d86e641fa786c06d1e1941961d381a285ff017417f4f6d80723db2091c39f0245413619f907c96d3155c5b44c7f874a31fa141c073050536c61be8db08b0f15942c34aa7a0ca2a9a756c3a11d59340e1c68d028fdf01a43f74095875e0252161c2c9209a0b0a879c3d9039643ca881c519122d44060dc881aa1a306dc868435786ae3dba06cc37701b10a8e08482a2a1ff) (ReplayFast.packedGroup 6 0x1b4452d85ef1cf10b6e00a845b08ba2f547de8b9683eb2ed423c8bd114621b4c3688691176a2f441fd840b002a1b5436983610da20dac0e48bd905b6061c0fa8021009616bc5bc8447172e3d342f98bd6946300541b086d106d6174c2eb906317aa2f6422d8a5514b61a2c5184bb589ca3b5c5dd8ed7176a0fec205801505fe3b542678b909daf2ed41fd840b002a31242728c75099e3b562248a4a9d6f017401b816d00f93ac673687910daa1b4c43185af0c0617ec6108c4d1bca192c0934e81a222301273eced3001d062636986031ee1061e5288a4b0d1628ba00bc1870312005a064c04f01912ed625b8bb49cf7321413f8bd688bf3144007845f17612ed61b08529176a03740ca4bb58a5e19741b3840b1fbe0db41468bfb176a09d42488abc9c9b09c45114e4b9c96107c20c8c469c972e242098b848817104472a840b228911e600a85330a5211e47de84769c6f108c20d8b8891bb39ec5c4842518ad102e20588dc83df00541b6836103de07d42e982608817102c0f3843918921aa60f381c90bb2353c61380150d523bf26ffc6c30d7630cc2f78c4e97c33224510c6bb1909237620587f7170918b635d8b9083cb2e3c5c0836d06ce0a240f2440b885a079c2178b8a83cf07242e6908883cb09c45104015802a07942088e3303ca102c00a821d170e10e462c41e58c5a005410e840b11ba31640f28c57043630d45f08beb18ba079c7714beb8cbe318a5f3c05902c6161246ec015043a086c5f081c91a9e175c46e862c97cb01ec5ef871a91bb1f5c01d8c3918ea05dc7e584f68faf1b343638c3e8c5b18b42058015043608740e48c45186631246a785d717c918b62058015043608740e485d92256353c12cc603186a44cc62c41e58816005410d821d039207942eb8d4f186a316412c8c452256180c8994259839200540f285d71a9e102c3168c5b043a31645f0821b186a1b5436887d708ae1174321825917451f5e2db803b1ce21e7439187a28c5b005410e840b039207942eb8d4f09361b5429986d30a5218943168477088e311422d88dd1d2219aa316cbe1002a102c0e481e50bae353c10e8c59043630d489585dd0fae1f8418c8fb500fe2f8c0ac816d1c6e2f3a0f2c015043a0794302912b04ab126c302807504a907960f286250c5a2f8420580150436087461a8c5903ce44822f8c03b1ccd07962058015043607245f581e50bb237fa0f3c7e1063201fc0b88bf283cb2fac3168be1002a086c72585d303ce079461d8c4b18fa44843ee87e11c360c647528fb500fe2f542f88be69c972fac2058015043607246ffd1431a9f1b5436983d921fd2fae2058015043a1b5436981c918b231c41ec86051a9d18b65f0840b002a086c10e86d50da607242ee912b0c5a2fac62c8c7107b2353e2e985ae97d7005410e821b08162f842ee912b039218b436a86d30bbe2fac2e985af07b2317432b8c6297d7447c61d462d8a66126c294862508ee177436a86d317d2116c3168ffb0b5e0f6422388dc97d330cc6248be58d92313a316c533093614a431284770b06163401d845b1ce21e643ce87e50e4618b45f28be90d9a30fa5f4c6850d0e2bc25f2c7a318712f8620580150436087436a86d303922e2c5c18b8707b218145f085ae8817102c00a821d1716086c5c186d30da22f94364869117212f9600a821d08162e2c10d8b8317c3175c8a64b778bfe1b542428653050a2dda5edc65f18f12f2674083fe8817005410e821b081630e45e485d70d9631d25e4c015043a086c2058c3907f61b4c2978531229e31d435f87ed18ed102e00a840b2256180c5e486c90d8645446464bc9802a102c895860304364364620440b884a178c02e80150436102c6198e3f00763ada205c2ff0815139636986d1226d102e5e48c4f081605640b68163179a38dc5f0440b884a178c20584e51f111ae616a835489cb135c00a842509ca2f8489486d30c060c3c35c44e589ae1b4c2728ed718a12f2600a821b05fe1b24619414b8da63b5a030c5e31c7d005600a80611702052c61087c305fe308a5e2c04f1e051f0e1ec86d50a6614bc29481c90d8230bc33e85d71169052e030814b002a1f0c6118bbf8a5e0f5c0e485d90a521b54299867d185e17bc35d8c2c8f8744ac02980611702052c00a822107f601743e1844b184a3a5c2418c2b0bf61b0461747c380c200545c087c3006a00dc5ce8bc908e23f6c45ac6c718591f0e030814b002a2e0489582210da61b447698c2908de1b1c7b38c2d200e429a2c7c6d320b110ee2198b8880c3018400a843b0d8e2e4221dc5ef029501860a585ef002a01843c887db087610943e1814b002a01843ad83190f221f6c21d84250bde016c8828ff10d8e2ebc45a835518f910ee03087910fb61d6c18c87571c3600542f2814b0da61b4421d8bbf0b1e2f0e2ec83d70daa14cc297852903921cc42da8c5f0cfa1b04646443b88762efe2f7911700b62eec01d8431061214542c24bbb8d8e313a4bbc5b708620b4a21dc6d30da2163c21d8fbf0d8e317a21dce55082210ec7f88c5a8e631cc421b860a8e631b54299852f0a52315c635867d1cf9018600a843902961b4c368858f002a01843e187e106321cc402d814b002a01843f083190fb639b41408e530bca07fc1718e4304ce31345dd89771daa2f840358985188a303c26b821900f6))) (q (q (ReplayFast.packedGroup 6 0x7b462c42938bba17cc2fa85f918ba3184611861b0ce6070c38341ed830e1192005c1e7012e07b46398c49007607d400585bd081600541b683670fce2e9c14985811e6203741464581987231cc61385eb04e205dc3ec4293812e079c0f68c73189217bc1498c75184e016c1408bdf0ead07b604b81e717b607d204bc1f5012e07b4626865f18a907b604b81f503da2e3c32f8b9483db025c0fa81ed030e2fac62e41ed812e07d400585b303da17bc2c086c71909160636a85fd0ca6099c149840b0f86117e02d862283db0f640fa86d50da607240f685dd0b5e175c3eb41ed801616cc2058f0b001616cc205860b0fc20c64205830b0f4600546198c3f0f2609fc5e5409783ea025c2ef800b0b66102c0e481ed170a182c3ed8791060e30846a783e78bae2eea183c2711c850a4e00a852f0a6218143df80751c4a0c1c2798e2683db07d404b800b0b66102c00a87e7052607b45ba906b17220f9c70d87dd1dc50f9e205801509ee1aec0008b930e423bc45c041ed881616cc3f386450c4a005401d8ee30fba1f8470d831903da102c00a836d06c209840f88baf1d4a2e5c1648588852707d4005840b0b661f9c04b80151dc61f743ed87e11c361e4418c829310c62dd45cf803b17ce3f145cc83e704ce09c47988b9c87cf002c31280150392390c5ce8d4f0b02175c22f86bd175d0a4e20586091dc61f7c3b487dd1c3607d404b800b0c8a16cc00a86d107ce442c433862514c6292c315866909660a4c1db870290c7102c77187dd1c3600544318793099e2de413f8b9090cf099c1388f311701218e00a840b03ea3b8c01d8645012e1f8418c81ec903b2924322864b1c660a2451141ed86da0d9c06e8e9500f60a3402b8f311771025e00585b3030e102c62287e717463b8c3f08319170e00ec06e807b00ae2ef2005c18703da31140058c5a80831aec62f400b970e198c62c840b00163b8c32c8c5c80670c3474a400b802a3ef45d1804108161f743f08e1b0e560c64019807b047e002c04b41ed8816005436a86d303920f640f381ed189231c47de85d3174e353c2d78041184e17742fe8c7304e22e2c2cac05b1e7d07b61ec86d50da607240f685fd0b5e174c32f8c8283e738cc40e41ed8b2a07b40f98c7b096207ba0f9c40b1dc61f7470d803303e600ec5c641f38066102c00a886303e6175c27b8c7c90c70d84294804f0096065a019c40b002a3e3c0f780331f8d16560c381c91896174c269cdff22a907b61ec840b0daa14cc2978529039207b48928ee30ba6353c33e9123191217bc51041ed8fba386c205801503da31ec7de8bab00821e4c27b8e7a83db0f6436a85330da614bc29481c903da180433e863505b7175c3638c7c83db1f6c3c882db07b200541b686d306c214bc1b3853103923cc430287bf00ea353c31a81ed1c4e0984553814509e50b6e16d8665185209c47218b8c85b730c41388e43172907d60c38c5703ce31940f5818718ae079c63283d90daa14cc29785290392175c33e85ef227907be36a86d121e907ae3638c6a830f2ed423c840b002a1b540fa8c47030e2f3413f82db1892178c88b81eb17423ef4625860b0fb61f7c736876903de032416485950b1208fc14a826709a6120c3298c4c89a7379472b8c2100aa08520f7cbf106c20d9c3688c33078a2902031c063090a395a0f5c09305b600540fa8187179a09fc02781ef05922fa20c3c1f5002a0d842948101030e312c7de8196830f2ed40fa84790816005436a86d30da2072431282db1892178c2d9860b0fb6219c4318a51148e18ac50b866b030e3ac47488c5109a630820c3c40b002a1b442eb81eb030e313a433c2db176a0fec22344d39cda1e4489a879685b707d45da840b002a07242e682db188e1b5436988630b5e17cc626848314910b6e62386d50da6183462a85af0cb63134241886883eb2ed423c840b002a1b5436981c91462294c2e681f508b6291c4338bd883eb294c2e681f5176a102c00a81c9229e1b543698c6b05b6134c4368bd894a728c40fa8045176a11e4205801514a6175c52a85e300c22f4463540619cce383c0304a5598ca31d422d84d314a9294e51885bd03ea01145da840b0da61b4452985e30c16396c3ee84d31c36399c52b4a5394622ed423c83fb08160054632845b088e291a518c1f5176a102c36986d11462319c2e98a5318ca178c72d84d314af1a446354a3183ea2ed423c840b002a13945eb8a31148a134c525886d18de295c6384c6f802a1b5436981c91f7a174c5d38bd98c1a16ba518c01508ba29542698c7d1462195463a4bd78bc637040fa84e50bc6102c5228bd189a6396a522c01518fa3ef45d742db8da2292c3428a5083eb0b6c0fa804f002a29141648589015a07ba522cbb5002a09fc63586cb186d29061df8a45148218ac14c4bb38082451a529c66118dd0b6e00a81f504fe0b6c22d845d14a6295c7de86611765295e2e6840b002a1b5436981c918fa295c2d785f90be630a452dc7fb18f5295e267886c94a7117422d801504fe294c52b801504fe3ef461d911f18e1295e5cf8baf0d922e9a529c01501920b242e98589015a2ea216dcbb508f2005416d8a54946332142418a5285b700545da847910ce102c52383fb0daa1b4c29785310392110c2e685af0bea13bc27f8a5683eb2ed423c801517a20b6c0fa8a55002a) (ReplayFast.packedGroup 6 0x134c12a44df87b60f742ba85770a69135622f83d9082a349222fc45f07b20f5c20d8d1689a70f642698d1f0cce3492269c41507ae34743338d188817102c1ec83d70956329c20d8ca88957109c20a8cb0881710bc20541c785420e1c7a241c5838a071c3924479901a31fa22fc47908be0f5c2ba857717e237a223ec44f0e6911e61eb8d1888cb168c2d586ae88bf0f5c68e440b87b20f5c21a84231afd0fee2df874c86070c0c3aa43f180ae10dc03d43e780b20f9a1f7c7911cda3b0c0ff43eb80ba00e474543e78072058c03e42eb87061e7a16dc45d1c210a662de8bb2852b0a5467784e11a450a5626f84dd19e509662df911484ab095469384211a3d0956219841b1a4107be2dc8f2683db11bc2e783f083cf011c18441878a8e1bfa010c3ef002b00840c3800b2256005478081ed186e0b2c63586c70d7a079a0f6c6c50d9a079e63685f518c9079662186cd18f1061e0058e5509561f3a05bc6cd1875025e62e84dd1911008600585d9002a02dc04b80c9030e0084354800b225617742058c59179e17cc2fc803718ba07d46114021830e005400585d9012e032478082cb016e126c89585dd1dfa08fc1eb840b0daa1b4c0e4802118be2f3c2da803702421cc461187df0fc23a443b4831918ba0a547a5807704ce2ef45f183051f3500860e4800b0bb2353c04b8bbf001644ac00a8f01030e07242ec852f07ae14a436a85330cfa025c16580b70042126c2ee840b00b6079c03d83190fc22f0a04bc0b7001644ac2ec83d7002a1b54299852f06ce14a41b581c9012e2e1c5c18d4f0cfa17f45c0831317260bac0f24097816e002c89580970bf2181412c4097816e00540058efd047e44ac04b86a918b2308c2f9805b0fd6317204bc0b70042002c89585dd081600540f68fbd012e2e8c61a8c23006a1654361827118c217ec62e40978c12002c89585dd002a3bf411f85d907ae102c36a85330a5e14a40e4867d0bfa025c0f78c3d03ea307a0f7d11d00b61b0c3f58c8883db00540058efd047e44ac62d8c290bfa016c3f58c7a816f061c005912b016e180c36a83d70da6176474885f903de09540f68c890d8630f20f6c2550936002c205801503da3e9c13f91530527400c3354255804200546388c731f7a3d345d341ef802a002c2ec80c91e020b2c0c386d507ae1b4c05b8e91225617e40f78021002a31c46398bd317ee3ef40b38f2b174d07be0c3800b225602dc30186d507ae1b4c2ec8e9117c207b602e80211e9a00242da8a44830f126c0108015171a3ef407440b78816002c89580b703de008400a81870be617ec6388c2718ee3ef404b87ee830f061c010800b2256005420587fb18f631cc7de85f503da322401a87ee83df0db41b38b81171617cc1448b8f090609c43068abc816f102c05b81ef17021fec5c741ef8c120fec005912b0c0e008400a840b00ba061c0f7807b006a07b47de8a5a83df1c64883882a83db1fec5d54187804200546148c2b1f7a3d345ce40b78c120084005912b002a17ec05b8187185230bc7de80971f49061e005912b0bf600840f3840b030e3a520f3c6090016176400a8037012e3ef40078bd50d86032461d4187801644ac2fd80151dfa08fc20587190e3a1e4473687690f2e303c14c83270d4e1e9462040978016176400a803522a6032404b40b7801644ac2fd80151e022e4c3618b83059618b204bcba717621b0c5cf402180161f3c00a8efd0a6614a4312849b016e11f2005c021012e079c12a800a812f061c01081e7012e002c20581ed0b6607bc610805b08be1c841338985189907be00581870816025c01081e703da17c470d87dd1fe21f0a0f6cc49184e00ec2de845b006700cc73841878042079c04b840b030e312c638803b0b6e07b461481218bca04820f6c18703921b4c36a802107b207b463d85fd0b5e175c63e8097189600ec2058015037e2f0402b8be483db061c01081e718e207240f68c2905b6353a0f6c187189600840f38c710b6e025c2058fc8830f07b401081e707b2025c005849b08f2102c00a86d303923ef42e981ef0c6a353c2fe818708ba2e9c5d58b9d0b6e3f220c3c1c90042174c0f3818709a631220fac2710b2907b601081e70016126c226800b093611e42058015148d0086005849b08f2061c2058015188a008422381ed18b63ef45d1845d148d07b60c38c450042002c24d844708f2102c00a845b148d008604b8187188a00ec005840b03ea316c2de845b1ce21e643f28021047e18641f38c5c8043061c622800b03ea316c22d80970076102c2de8e710f2a1e442e683cf002a1b5436981c909aa3c4c01085af0bea17e41498c611846317c1f582cb1869025e0c381ed012d0f9e32d8c6283eb061c0f3866118c5025e0c38b87012e2e2c1ec800b093611e436981c909ca1b1c3608c7d191a07bc3008634812f0f64005849b08f21b5436981c9012e07d46248c7308b617f42d785d718ea133c24d852f0a522fdc2bc857116b907d60fa8c4d03921b4c36a83d90bfa0f9c2d741f583ea002c22d86c70392353c2eb800b093611e400a852f0a5215e45fe857114b107d6005862507b2126c20586d50da6072433585fd0b5e175c45a85e50bfa16cc36a860b0fba386c7338001224e188a04bc00b0c8a189424d866a8017061c04b800b171607b60f38b868017025c0fa81870016)) (q (ReplayFast.packedGroup 6 0x19cc6348015000a07041e7861b0bce1c1c3a5840a83cb104c2158e33170d025e1258b9a80cf00a4033865b0cce025a0a5c2490fd5025e2fb814b0cc23b3c22c836d06ce0a2400a836104ba025c0f28483085e109c5c44483942e120c1248e4d1851120e00a8c070dfe09c455f41e5802a0db41b0825d171e31a41ec8435142d052e00a836d06c20d9c330828904ba07945c78c6907b210d443f814a83cb079400a8005184a120c63341e5802a07945c08b7f171a120e138824910ea052a0f2c015086a07946148c1507fb09c42f5805b1e7a42620f2c14b002a21fc44b824904e2301a0a5c6132111025e00a8c2118962e146058c4d049218a2033c0290cb600a4033814b03ca0db41b38289001614c429784ef0daa1b4c333860f0c2638dc2d788e711be225c325809683cb14c429784ef002a0db41b083670cb61984333828904ba07946128c2f1856106c24184dd168d07960f283d904e2288c51283fd144d0f6600a8c17049231ea0f2ca19142e0ff450d414b984600546068b870072016c3308c5b0b7e0924735874b0f220a0432d8c5c80cf14bc298903b1d46052a014c0670052318c2118b9482971b4c2fa86ae80cf019c26b81e51862052c27441e58b1e31e403381e5191617cc26b86d307b107960f2864503f20db41b382891c990796005864503f2163c63c86d506da1b4c1b3828904e2225c81f40678b1e31e40148c6303ca1e6c2538c8b0bd2019c3d387590fde30c403482809057192c52447ef8a5e14c44154067981e100c61880671a0e2fb2253c00b0f36163c63c802918c6079400a8c1d0daa1b4c29786d10a6217cc253886114a23b3c2d78c8f0b62172c62a87ef0f42303c618882b9a0e062427c47ef808e386c72081e70d16076a253c015094e30723cdc58f18f200a463181e5002a307452684a7843e30c45ca8c0f0072129a2c7c79b03ca0624618802918c6163c6458421002a30742dc8f908b1f00a463186d30a5e14c42c78c310fda1e6a2c7c79b08421fba279c6a514ed1386212830f8d4a28e217ac271015500a61878c910a5e0d9c1b58531005231542c78bed09e613843fa8c3106360bd4584842f1729163e1878c910d823d4c63c4029861e00a42fb858e8f371b04648458f8b1e3242014c30f192200a42c7c6c118f100a636a86d30b9600a471a430f8a5e0d9c6a68e81061e31e43008cf70daa1b4c0148b950b9610bc62a430f972a35345f681e5002a307401c805902ca10e403e87190f2206242c78c3105c6425a0f2c1e518860c3c81d8c910d7e2114647430f98861b4463c86c92276380464741e583ca218c0e5830f18c6353c6218015183a2e5401c85c90b96323c62a80870ea21e6c185430f8016218c0e58c43002a307436a836d0da60d841b5830f18f217e42d785c90b96171c8788c8f117a320c12e82b7049229b2187cc43002a30745ca8039084a16e41878bed07ce1c6c720882b03b50c3e431830f2275218e1718c43002a30745ca836706d630c418983111a9a318c3cb875b06323db2422c6d30da21724348482b802a307436882af056e1a5464747ef8bf6023a07ec0f901fa0d6c0c947e78016098412e808b1c551f7e1b4835f05ad02ae1238faa8147002c05180aa8fb3002c0538ce48d870cbc1988a2c8d6b400c85586ee8a0b1ad43618a610a0a297a361c5110a02299235ac933126e13ec49a42d5a1de0b5226ac00b0ba63dca001c6b500063a121ebcb5109fe2d3216acb35167214044c7400b801613541eb82d50d851f0e63f8dcd1aad181e19686068f4b0354477479986e60cac1e0474987661d223cac56b00c11e4e08a81928afb15242be433587520cd23b4c3ab1c051d566dd82711ad91d361c087531eea0f241b28d028e6302b412d4335866a3d22392c33b1efd1c862de87e68dff005460584cf18311bb600a82490009188e1b686228dd337ec7b741b181aa06c2361c50f11c91aa62db80471e491a9e05c8c9480c30354030467da1823752311c01504b9186689c91188c1b00541b6836104b9124e1fe84928c0f1bb41e04603893e15ca2f8c4b701cd17be37e84ba8b9b02b407245b5815a37c22d5c38f0c7e1ba22d1c115031d166e8008efe8b0337ec6ea45779bc63aa22bac3410795137e1cd84de8aa30e440cb44e58a9a2bba26fc373211a423a26ac2d507ae23ca269c3772061105e3158d9087b31abc27443d787b20f5c25b84448017105c16a8549097215fc75086fb11ee02240054465853a3aaa22fc39f0e81102e1248fcc85ab0f5c1ec82d508160f74333910887bb108c21c842f1b010b5620582d50cce0f641eb83dd088710542108caa87bb329c1edc42d19650b561ec83d72211095616a825e80c30ecc0d7400b897215fc00584b904aa0f641ed83d707ba1c0420b84430a9214d42b388eb08ca1a8c68d8d2b00c2348a20bc4b9082d110e12a83d907b60f7446485491d7a0e6c29a88450aa2159c6ea88eb08ca205c35187432116348a20bc3d907ae1112030c3db07ae120c47080610c4a116c87388f880c30f641ed83d707ba152429a85670886119448186610d46003a005c4b904aa1b5c2cd83d90b560f5c0058bf1180a2fcc5f78bf500c22fec24189010d221a145fe4061808e196c32b8bf700c22fe212ac45f04aa0f645f984170826134c5fb425589aa117c26f83d9084e) (ReplayFast.packedGroup 6 0x1ac2004ce5d061a4412000c02900ce00040048b8b0082062463b8e3318b2005460980391f49023e5d3801318e101066138015044e304c01c836d06ce197c1448c7304e20fdc28d8a22801300040338029002a010404782270872197c1b683670512288c004882b1855002600a805b001209c460b82cf03f505ce02d9098811f023c0148067000201040f9836d06ce0a2400a83611702089c5c782710cca097417a8a0e811f10a4020808f17022e1c35186a51c61023e00a8b8116fe2e4c5c385b9011e3e448a54041831238cc0208b9307de06245c9801516fe14bc1b38b7d22223f7c182809d171e3d045ba817305a6004c5c24173802a0db41b0825d05ea13ca020ce3303120104187802900020d8416e808902e637dc25c8eae82e7062416e82190a5e14c427781731331086616e83610a520d9c2979111060a01c426b821903250b760c482dc861f062429785311c660c3c5be804118020f6418286a309f22932187ce33031214bc1b3830f060a4444020842988422e1a187c1890a5e0d9c3df830f00823f7c04480d51f350106212913918c20814020430f8f7e06245c9830f07df44e4102862c87b330045be84e117e50b763608c00840b1b4c36890de83cb10e421d4097a19e1e32023c8dd18ca2e2c20f8c58801314cc29785290a6209bc7224001808e040c0338029002a079404b8205000200146098c1516fe303421b85b31e4e285c33587db044e39b40318429176d000600a82dd11ba16e450b822707b21f743ed8e411cda1ef4000803917122e1c0048e5716ee2e3a1ecc3d918ae0fae2f1830087b307bc18086a10312318216ecc6518e22e2c62c85bf083e0faa102c09702061b5436885d10026190c32b820518ca2e2c5d38c591e9a31ca102c00b05ba005436988dd10fe285c5428633044e1774102830114d21f743258e410b222eaa16ec01507b1025e00a80970026195c16e83d9800a2dfc6068b9b1e9a305a16ec247174e2dd476e8ba2812f005416e82f5012e30546388edd18b5025e00582f5012e013400a82491826303421b85b31e4e178c02e8ed30fb61f840048e97006e0c641ec8485178e01fc5db808b0852089c603886107de066c5ee44298daa17fc142865285eb00545bf824917190796014806703ca011a16ec6ed18cd07960f2866b03d70bcc0734097802a07ac04b8c1483d709241238ba883cb040c00a86d50da61b442e880130c86195c879822703ca07ac0028ba518d20bd461241eb86da0d9c14481eb002a2e046038c2b05ba2e720f5c0150bca07ac2148b7f182e2e6c21b8271006a1652214c5b9048e11dc5ba41eb942e283c21b8271171d079600a8c1317162e9c6398c27048e18a2081c01506da0d8412d80130c45011e03380150206304c6328c490b8a011c11f8b8b08563edc1f5805b18b238cc613404780ce040c6248c65084e019c0818c49002a304c2e2804703ca1b5436986d103d6190c22b8f510f3a1c440ed82af0d2631d426782af0da61b4434c8b4f0d0e31d20f5c067002a304c2e280470da2173c63a84f70f3a1c4438981da8207079408186d30da21b1c63585cf0d21040e01481e503d610a42db81030cae0b4c01d8121094e177c7d38dc1174638cc5ce44a7802a305c16d8baa85a70b4c5c74103805207940f5842902060b4c32b8b8e85a700545bf80470b6e1b5436885df1dc61aa43ee84571c3639040f38fcd03b608fc32185cf0d122e42081c02900ce07940f584a7039610a42db80150a6614bc29485310076040c32b8c171dc63e9c3ee8e651c36353c16985cf0dfd040e0148067094e002c76e803b039610a42db865709ba3b8c3ee87e11c36390418c81e703b60fc403f807b020601647198bbd17c62f3c0458049033513767198c5c894f10a400a836d06ce089c2538c0717023b7432b8c23103a30aa253c4290b6e00541b683670cae0a245118271182e2e3c023812088ef10dc22cc039024107ae00a8c0b0b722e1421b803902423b7422c8c2083cb019c00a836d0a660d8429486d104ba11dc0f28c0b1892312c0e085bf049207ac5468a831102285c3138227170a062401c8c510f7a178434f859283d744fc62441e58a5214cc23b8067002a079425385db09ba13a40f5800b09d2005436a86d308b610a424188db0cd630642d785fb0d76306a274c00b002a0db41b0825d0daa1b4c6098c650492116c5418883082619ac44c85ae89bb002c294853308ee00541b6836104ba1b5436985dd0b5e13746098c650492116c44144dd839617948a08c2508b6236a253c06703ca14a42998477002a0db41b0825d09ba129c2f085e5228213a422d8a830492306c0c48c0689d331b40c48c2489bb00541b6836104ba019c6098c650492116c2138a82894f45042de80150906001422d80150da23c940228ced178d120e2de80470492397a0f2c0150da2319c60a8c71008e171421481e5090638fc3ee8e411faa076a241c5e10bca003c0c48c2883cb002c63880150daa1b4c2ed8c7d03ca17742f285af039630a20f2c015182a17140238e3f0fba386c72081e70d12076a033c00b0052005436a836d0da60d84297836700ce072c2fc821f1a0e16bc3308ecf0b96196c333825d03ca44445fc801517de092450b41e583ca392c22cce331889079600586d30daa072c2d785b1031207946338c6b18da))))) (q (q (q (ReplayFast.packedGroup 6 0x37521e4c82110f23eb441d43c391160a4444e42d785ae212216cc8b91bda23120e7c1cb039a0ecc26e418786e60dd443b414f8a9e1542000c5ad00020ea42d286b10786061c1d583ad0726072c013802f039e0d041a1814f1072159442c881f0d4a047467d826f04e23e0a0e7c1c900020d6c0c381cf05b216742d68f790d210f0e00083a910ba134c45c8515104d061e00083a9078621740c3800107860eac1d688591072215c42d81850aca0df41e4426d901a1cec13686f6878700041d483ab09ee224c43c84e1030e1b5c253859d0b5a1a4c27c83c321c513e61be81cb039235bc23c82710b021b6a27bc1870dae129c00083ab075216942ce85ad0d621a4c27b889106461a946bc83c31b7d13de2ce85ad030e1b5c34984a7000216b41d485a50d62072c3528dbf0eaa0f0c32d909a89c3061c253800107560ea41d68393107620fc420883d053a08c41be84d310360c8427086a5099d13863ff86e11c2a211a0c3c4a700020eac1d483ad0726061c41d8853107e210441e8231053a0de441c84d310360c8435284cf0ede4182267c80d0eee1cec17c851f099d061e25380010756061c43a88a109c2134c42c44e187520eac4498891053a0e4c411811d064213843bc8d3289c30ea41d5889306420a741bc877120c1061e00083a9030e138427b84f90f8622da27cc02f0752009c1d6814f0b5a1694358839309f22094352811d19e513e60c2829d216a1d0441044f789a6138400083a910ba00041c9885b030a14ca0c3c4e1030a00041d4839309ee163c27c85ad0b3a061a2c7c59d0b5a061c45845318c96030c7c244f78b3a16b427b8531116113de0c2800107520e4c27b85930ea6163a2c9c00107520e4c1e190e30b1f2174299c29d216a215a27cc88f217e231227bc18509ee42fc27c44e18aca00041d483931022138445186a50df2192c45444e180020ea42708001075214cc408856500020e4c3af45338b3a16b446281878d2e061a270c8110aca06142ce85ad09c21b9c46285318d2e17ba270c88b09c2230227cc88b036a208227bc8c1036a209a279c27504e23362253c4a70d0217ba270c23106f23ab2253c001094e138470a8f1689c30eb41d483ab1c2a16b42d286b109c213cc315800f0d0e1a9445144f38d0e229a270c8b110a62314450845386f206142b283c984623ab2000c59d0b5a114c368836109c21a4c27983c908ee000420886d10396072460c8c2d048e09245d78c7d1e2e198422b847518ea313c2f286a889e713842ce85ad08a61b4434984a7191e1c0427084530da2215c447800110ee222c29e85570c2a382484d87ff067620343b5887889c3372c27044e98d4a2312270c45306c21b44820834310d6145440f44798492358223bc4790d0e11da26ec0d5050d13566a282471999134e0e581c91f9d13461cd8d671bc61e62267c2710df1129e43b8687111d122642d868710e511e64588689121911de34288aa88a70e0c6f94451853a42a2187c3af04660a341c6836f054e0aa4054830e887717dc77444298402393a1f7c3dd09560f662218ca686273ebc0cf402380460064189436d8a821c9a107c20f05150dae1d980d503510c4e2b4821901a206aa188c3830a9211440c9910d00923fba187c233050e37c426a825a861b41b43c543098ad23afc00581ac85eb12d42bf425384a6095c1b740c58072107c0624033807610ac019409b8496026a024c08b0092002a174c42f0f450b9e0d782dd86b606520f3c5c509a2079a020c15b00810a7e03784088257394c746833281df03bc173829f0e7204aa16bc3770fa6378c269419b809a400c1fc85d50ddd023630f808d08a9002e005819a85a7002c80a42c580160b1215ac00b21d10996005900c84c7002c86d424d8016404a114c00b2039051e00581468433002c13240d78016035a065c00b019508160058f7283ff002c31a41fb80163fca0f9c00b1b5507b60058b5483cb002c5a140a9801602a20ecc00b1d3d06260058e908207002c2d74031801600c205bc42b20b5023e2f2805b0072023c0ff80b7065201f205bc5b91df61c6a047c05b0b7200e43ab875b1c820c640ed832f00f9021e02783b880cf3eec71d40479ce216ec18440418072016403e402988f21ffa000c0290082000402386d30a5e14c43f6911a808f38cc014c0410c12000400a836d06c20dac114802903ca019c043804708722dfc5c8842d170a175424681ed09120b5c5bc8b8d16ea098c15a824d1421021e21c8b8280cf10e45c04047802a0dac1b0868105b21824114836708722dfc15b8421008e2e1c6a6831116f60ba451540298082000400a86d100520d841b5911b0fae019c24682d71d81019e366801518122e0c60f8c330bca016c7e88483187a195c05b404797262e0c1b3836b008e2e02020c041005200040334081864a114a033c36706c20f1429785291d5e199c2bc404180020104014404786260762020c015182630e41b0836b171608b401c806705b231d415b8087145e1d2c3c88041008e38cc30c4047802a304c0818a110492091c0474041971630e4613805b01020a0463b8c730082197c023406780ce00541168c3906c20d9c0c48bf7078a3c52033c36706d6019c71980410625019e00a822d0f7e01040338c768313081430c40678d8a30e2020c6d306ce0dac6a686010622) (q (ReplayFast.packedGroup 6 0x1dc69a86591cf901de2f281f480a700f469780030087342c02986c70d9a34dc689821b061d004e01b84371f4e01dc03f8d2319e605b47128d128007000c66a803d1a5e3384009800f00861f7472085912006331a021cc9d1a5e010c691842503de017469582cf00d70374663404380663434697860500d602143028285008318743294013993a00cc6868d2f0086074412c87511c820c643ee80131a46181403583010082177c6798d35037e3e7c04e406b88220b82009c42507d5000e64e80130822000c685803d1a5e015c167806b07fa331a042cd350bbe0c02009c0031a1600cc6868ce10086004c00782591c821f7401e8d2f00c6178c210830080d700f469780031a16338402182590ea20c6421c8f288027000c68580331a1a00f46978ce1008601ac13a8d350bfe099c2dc85d10026331c0428591048e17843a8845706320fd400c82151c5e32741168077060a33ca035c021001e004c0558cc680c738cc691402184b209243b3400399c2000c01b8c9c800732742ec8053007a34bc670802102da056c6898cf300063434729875b06323a5420886e480070c1410d8e2500e2084410b8d2304ce17742ff84250006124469a4021825634340318d230042086c31a406380d6104419987191cda3b4c7968063050101ae19987191cda04ac6868d431c66348c7698063001e11bc695403d807a348c21e82b11a1a00cc72a8d0a807b01ac66a8ce102a634ac0638441198e00f404d8d43193a16fc685409b818e331c042845708de003c04d87290fd21934353415380d603ae24d80e680d73384075806b00de01b46798c9d1a46343401b8fa881d7392469181731a1632743118d0d19c205bc01b805b17fe30047d483ed084633cc26b84db09b201f438c87911e2234d4075865d1a5503ae02d807d0e3239b46f287910f2e0b8c09382670376069c0d2826907a2070c02980b90936120412882210306054c07580e90e16024c23587050c3214dc3c142519e2641ec1c380e9019a0944132417399c205cc69580c71e72331c6918c9d0b7f05bc211801108b3198c007417399c2126c0218173082210f464e80e91a4605bc02e83fb07fb400c0074173993a126c021843502de03a403f80130e36003c720825880d31b2469b4033993a05cc68d842f0b7e34bc0b98d1b0b8a00e40348d2308b2335479c8d2b07fa00cc69a845b0d5116fe0b98d1b0b8a00e421881208503003c69a86591a5505ce01c805b00d2348c0b98d2f0b7216fc1408e531a6a33541798411024116fe01c87570f223904348859104b210446638013001d05ce01c805b00d2348c21e81730b7e33541378f290e361c64720879104b207f4007858300263c8c66345bf80d2348c17983fd1a6905ce21a81731a551166137845904b2003c2df8d2f0caa198c69a8d2b08560ff22dfc05b0862390c3c8869088b31d4418c842f1e5105ce0348d231e72031c06f406980d2108c64e4069993a116403481731a561a64663803f0b7e0ff400786551a6905ce01c84590ff634d40b9871b1c821aee12c86a98caa003a34cc03908b21aa438c8f290d311aa6034879105021a9e32e8d3488b334bc2dc86a708b23272353c4211a5d1a6606e8cd48d2300e438c807a8ce73a3478846358d9a344a004c0091da2331c0248ce08c6705bc0b28ce1009233ca316c39121f10b760d581a90a460b72187c2cb1e350bbe21782ee850f007400c815283130ebc6f38233050e082c0c4830e8c1b16c47544189875e08cc1438e290da61b54306863b0311094e7448d02802b00541294087802a021a221c423088512ae21784aa8c53016c8824627864241fa311c0150f8d187e00a8f32877300541dc441d82f22f12031c41d00c511b62b29064811b11b4046461b864641ca30cd047202109de1ce827683d304440f442c587120b12058c1b7219500fe01f80b08bf70e7c81a45f5868a40922f7c3a91c3d16c6276878a89e713cc66e826f1ad500b61e4802c8a670d1482043c9839a07241dec38d0e6100b60168856877714cc75443b38396073414482870c8a1a9a016c02d10421454443402d800221ec01683bb077a0ecc43a90e3067e0d1443b81cb10f20a742d485a50b5a221435886530d4a31fc3258c871ad220641348786876700b42f7800110f60ecc43c81cf107606dc0d9888b104215246dc8877053a12e40738ec901723bcc44443b3830e073c41d4187800221ec0d98821067e438a016d0e30bde000443d81cd005a21e419b8187076613ac0e780b9107622141cc8ea90ac640621d9c02d10f20cdc43b800110f6061c2f78875072e0f043c58dcf101a137c4448adb1076098e7f58dd0805b16c400082e3069a00b443a82e30b5216940e585ad0d621a9468682710ca634d2016c2e30b4a007c0e680270b5a00b41e486b10d4a0ecc60082628b63000443d833f068a21e40c38877000221ec887878b101a373c14e83950bde16c443a85f38d4a09da2d8c1cb039e16c22f7c31d21c5178601f872d1cd5176e25a8ea08b770cdc1a288b31f5a20a22d8c4a7107516be74780008b2b0c7c14e90708b270b341a6458f8b3a16b46dc86968b030c9c42e45778cb20a2a214c3370851154635288268a671e2c6e7880d094d13e67978fdc89ef14f40db84e186ee0cb42bb8e0889bb0a7484844d38a7a40ba253cdd120ce) (ReplayFast.packedGroup 6 0x3a01fc0031a3639c4787845b08ba338400786b9198d00de0108d23001234340018d1b00763c742c585eb1ce234d432a800f08b634ac79c8fb919a900860048d0d00b6000c68d803b1d060024686879705ca049c3e080111a16303c6f28021001e195481e402180b6000c68d803b038616f48858e7100421c6c7b440358012343432a90428043156c67981c90006346c1e78bff07c63c3c6708021009e1c2404180bf00163352010c4c101e61482008c0410013000c68d8c9d085e004467080031a36002410e8d0b0b8a327401d821f1a26072c0108d2300ba00fc66380370e36390412c8035001e34ac32a8fa71a6900de0018d1b00763ca41f3809a806b000c68d8009043a342c2e28c9d0042348c02e803f198e00ec12c800f0caa037469a8fc119a900860018d1b0012327401d821d1a16008438d8e4104b2011a010c01119c2000c68d8009193a00ec10f8d13043a342c0e58f2907ce33546798f390092008469540118006346c0048c9d0076087c689821d1a1605b478f875106320ccc66a80111a463ce4695842b03ad004620c8eb68013004464e80031a3600246708045006e335402b80350f3a1c8c2178078806b00d422c8c9d001233840018d1b0b7a38ea01bc035002232740018d1b00123384022806d037e3ce469a8d230832017401b800f07f61c846858cc700960ee201bc663006b32740018d1b00123384695842b006a344c0eb8d0b01ce01b40b083b8806b32746838cf300b2000c68d842b00220024670804500f21c6c70d8ea51a6e00d4663906b03ce342a01ac0031a36397414c8d0b001e0b2c0f8863f0d29004664e800919c205b40ad8d131a0e33ca004cc9d002234ac0018d1b007610ac0048cf300b200d4685861704fe344c69b81630b8201e438d8e1b1ce2116c22e800f1d32331a01ac0111a56002467980590006346c215803b00a601ea004c03509ae17e403880091c4e348a004c071010e342c6838d130006346c0088d2b0856072c02e800900ea3352008c0350006346c64e803b0022104421f8d23052a017468380711a26021c0bb8d0b00fa1c6c7208084802332740018d1b006a135c3fa8d230832198c00781cb052a341c0388d13010e018c0bb8d0b19aa004401b4035808600d2042c0031a36198c205800e8087199c69d40358006346c0218f0d1e62348c64e84190069010e64e8d2b0006346c02186171a1617146838cf30bf2300402c842b00ea3354804827d060600fc0c58cc680eb02e4073404380ea039c03a8cd500863274031c0630006346c20c803b1e521c6473687f30d4d01d60218c9d0006346c03681bf010e34d468580751a563ce43318d23001e106402e85e9081639bc2014075837e34d40018d1b007610ac7d380628087344c0218d23087e01d40438d0b0006346c64e8d2b05d2014e38d8e1b016e011e00786611a75010e64e805d0822000c68d804300da06fc0438d351a1617a42e280c5007e01ac69540438822335401a8c9d00ba104468980031a36126c02183ff0f421e9c70d872306163db469b827f1a15010e0bb805d0006346c01d8bff0916123c17482ef0e361c6469b8e1b1c8239b413f8f891a16160c1fd8fd907d21324023403599aa327402e80031a3600ec6958485179201ea010c2db198d000e64e80211a5e014c67980031a4601cc72440038006008469780431a16185c689805100a633cc0bb81c90846021466a80490016331c041803500fe1c6c39587cf08ae0262042c0431a160084697800300a2014c679861f1a1a108c30b8d1302ee30447e140538006008469780431a16185c6898177022e06040298d2309ea0a5435b8d0d043a24d2029c003004234bc0218d0b0c2e344c21e848d0d9634da021c0211a5e010c69182b10081010e0108d2f0846017401c804319e6059403e871b0e323904736840f0bd21aec69a4043806634340e58003004234bc211805308ae00e402880f51a0e01c468980311eda010c041871b0e3a34dc39587b7091a1104695808519aa12142524085839601247838cc680a7000c0108d2f00a2172c1fc40438b8600e47b682b70cf500860298d0d0086014c68680211dba348a029c08500a6000c0198d0b059237146fc40858f9e01a60198d0a80a7014c2088d130c12000c0428cc700d2014c20880211a4601741678042810b014c2088003011e0214010c0750041023e3048d1300d33434115808f1a1609fc034409b99e6012466a40859a26014c3048003089611c47ed806880ef086c06440378092331a010c053004234d42ef86050822000c01b807f0d9a1b1c18c8d131a6e34ec3f082cd0d2a182c37185b3001d00de0e5800300a205dc0b28d1319e603d471683050062386471780d719d1008601b86cd1a26014c208800300a217547ed84570042003c102847508e611a47028cc7050633cc02c82cf1a1619046b140218b66008410d8d0b0072092403b8258804309fc7988d0b04ce00e401040778e9e39043f287dd0c5e163430540538006123401b40418066343201ece331a1900de3638d368007000c685803d19c2327401b805300ee348c3fb8c9d1a1a016c69781210b6601ec00787190f220c1c7218d3504ce17f40204077993a014c686803d1a5e338401b842500ee34ac3fd81211a6a16cc00786571a7501de01e8d2f084a014c6868ce1006e))) (q (q (ReplayFast.packedGroup 6 0x2bc47d40c7818e159c48984ff121d035e3a2819e81930ddc81786bf1d51031e2a484b50af103161508f3705be0cdc65040bf9b9e203413140b787a60f5439340ab871a16d2054c32706520c8c4b240a380da3b34048409b820e01b204cc569011f011c0d6408788de4382042c53d0ff21b9a041c39b06ee14f41e086c50d961f1487e407d81fa14d203dc64b0bd901e611c809080930354145400180020122011c001004501de000830880e70004188407180021f9a036c0010fb101ae00080a280170004005406980020b4a033c0010589019600082b480c700041264053800208a2023c001028d01060008218807f000406b403d800207fa01dc00103f500e600081f2806300040f6402f80020792016c0010151009e0008102803f00040184013831e06441ad800f8a4606b2000c041001e004c00081cf003e00b401382910a2e225a013c517118d004e0078001004e07340e483bd039e004a013c021001d007e0e581c9003d008625c8ebc803f185411340138786234a007c59d0082004c007801f007616b4010869302b2072c0e4822708ee072c0e48d6f1ac23304016803907ee11e46de86551b6d007e0008d9f0079003e02090e30082000400985a50b3a072c00f80270b5a0724007803b068a1c0c349854908ee00bc0c98179044e185432d86670cc202243728ec9081a12ac0328d931b1a352c0a58d64805f0004007803b0e06152419f8027005e12e402d8ec90316055c0be400f800216740e5801f039a00bc2d681c9007a014c2a486fb1ab2003c1ad83890d260d3423b8ddd015e00fc02382890cb6089a023c04710760a4441e40478366061c1488822807f210c0c28389114a235c43d83710b5216740e486431196011c7b78d5b0ffe091c120873b199e0acc0c58cea801f000401e8d590df616a42d2859d0b5a39dc321803f0d62018c459887b0d4a011c00740638b4a16b435880630366145442440638b3a16a432188350aa22084416862b001d00fe0008337005e007c01e85490f2500f601f803c80270104009803b039600bc0e490210446089c829866120a900ee2ce81cb0b5a072415f86970c5a12ec33082268027010400085a50b5a018c0108013066e1ac401d800300ce210c40d82d71081019e0098337063a0e9c35282d90b75018e2ce85ad0d2611dc2d4859d039234240168247049208fc6628d31015e190a02ec5491d91016e25c80e880a70e6c1d383a51086073c44a4041800201040e681c900a5015e2b480588083015c02085af10bd010641c80410396016c016829110b20eec1d983af0b01016e0e681c906ea0ef442b405790e620e402b800110bd015e1e4885706ee0104148885907660d6c1d78e7710ba0d5c43240418b4a16740e685ad03920104000885f00ae20e40d98549103e36e41de885b10ae016c4398693091212e4764886f0d5e28fc35188111abe20041248e6880b7163c37d84ba80b3151c25c8ec680af000402b885710be0a440e7885880af3564020c0570002010202bc1cd03920004029c85f039e0ef4029400187920002029c85705222162022c3ef011100fe01f8045109d011e46b862b1195011601e90d1036620c2021c3891ced010642f8839036e21c201fd0d1220100f642190d111a500ee2d285ad0d6213a400140379fba1ffc4068f6080671f1451f4021871214ca009c389208100261bb80808007002469780031a3610b400180130012113464e80031a3600ec01987e106323ca466a87dd1c36008414c806a806b39fc0d64021801e32740018d1b00661f7470d830b1a6e173c01987dd1c36000c68d80091a5e16dc7878ce1193a00ec3f083191e52335472080211a1a072c03f82e90c66344c663807707d2342a019c0091a5e000c68d8ee31a6a00846868c9d0066003c3668d13006a015c02c8cd519e60c1404e4035801234bc3638d370d9a344c0108d0d193a000c68d82d119c200d468585d700ed00d601d824907f6145478240338012000c0098659089900860018d1b001234bc2f28e3f193a000c68d80091a5e00cc68581c900b61f6c3f087910632394c2c2862919aa18cc6634013801234bc31a80371a4600840018d1b001234bc009800f006a120c6854035806e348c01080031a36002469785b7193a00d469b860b0fc20c6401d82cb158600f2009c0130cca34ea01acc9d0006346c5ef8034807b0b847948cd4804300240108d2e8027004c69d40218bca00f2009cc9d0006346c0048d2f007600d470d8fc51a5611746638e67001e00dc69189770b6e00fc69a85df0c161f6c3f0879106320fc466a806f0116008468581c906aa08a41838ce100263432010ce410006346c0048d2f0b6e076c3448d370dc6008201fc03703d6348a01bc0091a5e000c68d82ff193900d63ee871b0006346c64e803b001234bc7718f291a6a335417982ff1a45008670d8e411ea23f3422b823f0a5500461538fa2801332740018d1b085e000c68d80091a1a0084670801100b6019c2de86a88043008468980091a1a185c03440119a6a008468980091a1a016c0088d0b0c2e33843398ee08043002468680031a3600ec01a80210eb60c647b44035800610bc68d40218012343402d80031a3600ec7a780111a160024686805b0006346c01d80211a4600dc67980731c7a0c2c6958d37007e160c2de81fd006a) (ReplayFast.packedGroup 6 0x86c1018e471fea00b4155803c84430e0431f904f04420972161c6e712f5096e161825a861314648664307875a3fb456d834f078909ce6e1848d0ddd051613984f080230514008407183b201c2181c227222638ba180c53d0a76269a17fd00308990bbe29282b519ae13ba176c2610ba6096a048c01f005a0242174c439085a32a2172c0c305990b7e2878b568257155c09541579caa097a09cc1390ad6055c53a42dd95b60b6e1a680a91a290b661cb907c85af373c1bb810285a3098412f804f03b10b362ac873c824b049431640a985a202a416642d38a1e2ae2168c0a9059f0cc41968962859b25d41978ad8858b3b14573868515c10ade1cd87c905da1f4211bc38d06de08dc1198652856b149478c42b385420c6a158c66504bd0a8e2938090853300ac262871e816702cc0ef825e84c704f413142958a1e2cb2142c63f1be10a0e1b986070ae50a0628c850f135109f631f862c84cb143c4f542638266007a12cc405088909461d180c30395093608a867484530c8426e421f8a1e2cda00cc0250032045210ec02b01ee36ca10cc70f06aa18b210bc2c716da26da108c1010b2908162878a9883ab074c0ea81ea806b04bc083803483ff1ffc4068c7f165d07f61f0846283f71a1c3428af483db0e3485d41eb83d607b20fac53d0ae6385c7b741f3821a02cc33a41f18ac237ba0f7c6d31ca100fe63f8b64802f00fc00b41ed807e1e120f5c03f0e19079e63f8a9483b715544d541d7864a401204cc3b10132022c75f41cd88c2000470641cb8c96127c640419b8dfa41541e5418b8fa605e66fd86e682cb192c6f740fd8a7a03f209dc49f0c9643da095c5730fa21c5c7ac41038f161ffc1e086cb09a503f67b78e170c0503ce15083371d7103b638082ea818f130c33f40b78d7a1b7201fc0c7016e00fc428890b0a2a13fc4198013122100fe05b80c70aca03cc419803f122a040c46a80fd0a82242a01fc0c7016e242c01f84bb0d02383423080af020203b2079c0b7018e04aa035c1b31eb100fe06380b7007e214409d89151216145427f88331222118415f806b0202041c45781e70d1203b60bc80ec80d702dc063890b0a2623c427f89110a2a20cc01f8851074e159409d89151c1a118415f8101020e22bc34480ed02f23714035888d080a06041bc84f5063a1a7437a88110ee203cc15e86ab053a230a079c0c7016e242c45786890a2623c41c8854f079e0f4435a84491b06076c34b40ed879e0f5407980ec807f02dc063813b122a242c28a84ff1066244423081390ad60434083803e827702dc06386d70e06040c419812b8a2a242a081c0b7018e0f541e9890b09fe24447f68851030a1594081836d020220447538f211fd214942918e9d118503ce0c2812a807f031c0d5803f120903861c680ad032d00fe2b080c707a20f4c05c803f0336227a06bc373221d02de2ab80d707aa0f4c079890f0a72144428684fb106e23d4489801310aa061405b876d0e7e1ecc3d48907027623fc05784ad1c2a038446c80b9036e374209dc3cf0f76127c0c58093017212dc07040f38aae153c0b281d71c26143c0798e150a761bf409d41658a1e05940e583cf07a2145c47184611c1a365c0e6809b02c6101468b41e7827a01ac70641e580da38320edc5c90b8e18b20ebc50f119d035e06b81658a06075a05ac4e5015e153405a810702c9075e287890881af143c06b41d1821e0a8c575806d027a05f206bc1cb0aae14f41ea83d301ae07344678fed109606143b687ff1c1222b40e7c3431ce507360db884b0027004c476810d020e05ca06bc5570a7a1b5c06383d507a6035c46787030106300c70e40d787aa0f4c7f6884b030a0e9c06b876d0e4e045c3ff88111c121bd479088ad0d3a0cd445d41cb8a32143c41741c9871a388a009c13908fe23b4009836306b603440c990c500d9069e2b581730356069c17341c3815a097a09dce0d012611841e783d507a612ec1278fdb0c4a314c09d41bf8ad61d941d68e0d08c200040d641a7813e00e20d2c4c50286042c743419b8c9631fc3da849883170f441e98555092904ee3b687a908cd04c6098813b00d905e60638179121614fc47e418782e60b720bcc5390a7623ea0b2c19506b605cc0d482e7026a0594020417381a205ca0bbc8ef02de05ce066801e82df03441e341658a5a028a0b1c3910a9e066c0a780511fb60fe42e8862c801f0eb40078ea682c3040427240c782c22c0c06381630a2623a20b1c4ff02c32c0c48480c70a0e238a095c3d507a604aa0aecdd5090e37420adc5691e85055e27881538c020b820a5c08d00f904ae2b2876c818f12d42a48ec9018e3af442684ff1095049e393812a818f0bd437d80c681af06141ea83d301ad031e06381270296142c489414b89660172093c565018e152409381470a1606140818908828f12d4764412b90223d7a093c18507aa0f4c080815d0f12049c7d9873f06da233c1bb839906620c4a093c18507aa0f4c0d9854903223564057887d119a150c543412186ee3aa2082c3311bd9031e06384b30afe1c0446784ff00ba2342081c3cf07aa0f4c2a086850209031e2b280c7096603f429b85430a823b242bc81030242189473a87ff101a28fc4844121896623ec0578ee482071a1c4178db9115903f60c283d507a61db439387ff102240bc35e8fe881e7)) (q (ReplayFast.packedGroup 6 0x31601c82390a3214ec0d785590ae603141d385590ae61f4438b87cb1002396415180c90d4a260a11cc0390a3240dc11c81af074e156429d8e5903ea1a944c18725127108e6016831284670ebc749420d8cda19bc2e3864283df0ebc1c68233015a37c417681ef007a00ec80f41bf819e034c00f41b58402398427540c580221f22017c6d107220ebc150836f047213342a7820d04160194017830f00a618dc0624179815a09fa008c80d1fd21a746ea86451b9e3ecc08b8dd10172129c1d784ed041608046eb8ce906a60d7c029801100da0ad40cb40c7901a373c1d78dd71f663fa4253823b022e1a74106802f018e00c415a806482771884392823304bd00b6119813b04be0eac7038e21070602ac01686570ed104ee056825a80f7197c1454039807201ec09d817912ae06d44e881bf034a2b6c5658aa9156608a4563417982f2086c03d417980f605e409d8921030a0e9412e8e8f128608c4747894308c204042a783830dfa387c1e586eb07520c7482a868112f225a414e83791db509760bc813b00f6269c180825d128626841be82ab0fa50976056867513420974155c7ff101a31fc4cf425d9ace25a40cfc59b0c4a33fa0bcc36d007104ee0bc807b043604ec0cf4251a066068a10dcadb055642b209dc039036a04ec0bcc07b02f2420c10d42218dfa0e142d5863f04c2097483585d705960b64110421b80f605e437e8e1f07960ea412784bb08c2383482a8631013e2b0c10d80190ca6036c279417980f605e412890ac82f30ccc0bc425180f6094456d82aa84a30cd40bcc2c900f60b7c0bc8251125505e6128891702f22472128c25105ad0b7e16f82510e4a24c219ac07b066a0ccc155c3ad0ad606b40a190470e6e0e0c0d2817300da0c1c33a8e13009e149407486670556089a199c33500720b240da8333036a0e942ab91031ede1ffc4068c7f0dea1a944f14335807206d4164807b05bf2b6c199872515b626fc63f86e922050b5e4a289af0dd20b0a164c07b05ae425484983cb06ca02b41de8675009e0b2416f42d780f60e041b88cbf015a148c33a833505ae43540568675071e166c3128251135e25ec6ae89a8871f09444d7897b010a25aa1b8c07b00720e0465f80ad0a4619d41b682d7875a06940d6830705ae3aca1b6c1b521a90cd6056867515b61884392801904be08d47d042df803204540158fa084bf0e0c05683bd0f7219d20a7c3a5217d00e601c807b04be053c4ab8acb2106274437e8fad0e5e2aca0a7c25f007201ec0a790830a32269a0a7c2df0dfa0cd43e1814e866b267c4fd8fad0e5e2c3a16fcb590f86280212fc03906da01ec01c825f075a15ac56d81ad0eca050c0b9853d066a126c16f4335874a155c2b985ed0f92192c40686e7161d097e01c814f0f86097a01cc1af00710cce28c892a86271464287894685bb143c4e942818a32067a01cc28500f60a0416e84b702760eb42b58765019a06b401c82df814e03a2140c53b074a17b4325828085bb14ec2ac85730f92373c6e880b90be10b5e0ef82b1856203a20a2c14509dd08662aa8218850b146428b8d7684e70144139409183b202420e5c3a50395086629d86028097012c10c427f871e0a1213ec3af0851096e6aa823307560e0412d426b874a133a0f5c39d0be505261968db081630e64189407b84d60b7c13580b100f612844c940b183d6052413580b1037206dc49040b184d602c412fc519133d02c6058826b029207ac0a785190732255c4d382d71aad02c613580b105bd053e490851113f902c6058851904d61f0c4ab40b180f609ac0a481eb0936274414889c70c7e02b413e80b1029e097c13f85d70c2a19ac16cc1510d2d09ae03d81af893e0a020a4c1eb029206bc13581b915b625e40d28969010a269a0a4c1eb00f6127c0d7826b037205244ac426b835e0b720bcc1791edd07ae03d851903d509561c5802f0dd507ae4c3849f131101ee28c807b033f143c4ad40b1815a09f431f80b08277246428889d280f7146403d40c187ca0f8c0f540b184aa053a03dc07b066a0ccc09d80b10a761f0c4cf40b186660cd403d813b09ae0304199807b066a04ec13580b10186067c4b5426b8ab215cc3e8871705b1067e14880b10186251431f80b1018624c405690268277248429d813b124503061cc85590ae61f246e7819f0fa21c5c3e58801016203040618185135e0ddc36e812109ee09ac3c3868301dd0b961d182e486db14644ab4149872e14ec0a4434f86ea443a19ac1af06660b762b78703034a0b7203dc98912a6261c199853b074a01ea0a4cadb0ad6069419a81a515b615ac1a780b90356050c0a4835780da037a1a7c34f039625ec18f896a869f0a440e5897b12d626a44a2868b053a0e340568f7d0b310cd64d7898312e60c7c14e81cb18fe02e440981ab0ef6045c6684333a19206dc0dc8925219206e42b78adb035e0694054834d0e060a64194c6951af61a1c342896c8533143c4da41af8ade0a6418841a58ad606940d780a7013e05cc01c81aa835f15ac0d28319030e00e40b981ae86330e24089818e862315ac368824f0a9e38346da808d00fa069a14cc56b0e063abc2a78e0d08c236d40d3810b00fa0a64046812485471a944ba41af835e0d9415182e6861f014c0a7430b83ee013c025814e85573524872421b803238ba016cfe50466) (ReplayFast.packedGroup 6 0xe440c982bf15a2040455786890b2a13fc3b78ad5101a004c7f489d48097012402582bf155d012e157854f0722064c706804b01360a3c514428d80920b7c146829103d7153c1c88193020229e418f829d06e607ac3b7828885cb0334084817a851b012414682df85220afc539428d855e0a442a7839103263834025809b051e28720c3c339051902460568173030e04d404842d9871a07b4056818f01be041c0df42d7821a0642165caeb021e04c40bd42bb8dc6403a159c31f05750aae0c781011de90a3615084a882230a4455741098212044400f4289953629e4344859484ff042400f42519d520f041cb89d480671a1c1bd80328483159c2be42398c5619f20f1c64b05ad01260248da70275048e3c08dcd0245063683c818c827704ec0f1804884431ba47af41e38972261c765899100ba2634110891f0eba254c1d281e284430e9c4c38ecb132226340f1cd59127e0df47af88111002078a0c6c5431ede382449d413b809204ec0c689a100ae269c3ae895705563f720c6c921134215941cc899f0442268c2b38059134e3f7427c87ff12f2373c4068c7f1eba1bdc4ab869d0c8a24bc1d782010319088627f89a0827701246ac8049004204ea10ec0291edd04ee09d821d06ee078c3ff8b03101a373c1cd8f5f124e25742b28fe91baa3c8434e864512fe0ebc49a820104260a2405c836904a1087676582ca827704ec1bb81e30ffe203463f81fd852225120f1c5431ede08e436e413b9d960a444a6411598fe3b7c7ae40b78a7e113c24e81fc8093045409d80b7022a04ec4a581e313762694110895f0f2a26dc5b486a31ede1ffc406821d0de219140244221822a04ec4d6894b03c626ec4d2822113021ba43bf422195b618844db89710d0e40e437041e3822a420c09dc929022a078c11089a50a8604ec4c08f21102220047048971126e07741a08dcb1fc644c487d413b925218844b88e090ffe20346ea89ad0c9604ec4af4221934a04544a5837d0c56150c0c282b312e21a1c37087ff100a202c6e7880d0ee624dc1108981073e0c8c14e8f6b0f0d08861be83a9025a0cec1ae835f0b0e19f405c82750c8a0a344af41e3822a26ec81b86fd1c3e0f2c1b282211376252c49481150aca387c1d489810dfa0f2c18e8393206e257c0c286a5126e15d44b8814f053a20443bc86f904e20be20a6c55b089e12742494115822a02b4062899a822b04544dd89a51296078c315898f06ee150c0a6895f0f2a1b7c3ff880d024a08720a6c62b029a263a0f1c98f125204544dd89a5129618ac1bb85430dbe1ffc406829112be24dc0f18f211301078e2a186df0ffe20346e783af040219f47f486450d3a0636109828901720da4819846c80f3149c0c68053019e01e20a6c54306ee1b7c13f87fe822b3a3c4d282d9029a045416f898f13020e5480d894b06ea24a42a784610976061408086811ac6164c6a38241126e3f9c1678971053a0d642ca4115824a24a42b28115089e26b20a6c2d9131e252c4d68561029a260480d893700f6078c16fc795136e13fc4d941e3931e0dd43528f5d10221dc4494854f08c20b3c0c2810103c625c203dc0d30996080c03d41e39d5a0a747c3414d85b226b42b089a5089e049408ac3af131e0e6c4a589290a9e06144d9853f024e26dc08a88110ee21eac39382df126e080417282cf029a078a172c9b30a7e11840808e0d0126263c1ba89710d120b0412484c908cd0b7e1d7898f063a0cb480b897104020b3c0a69048822b153c6ea8fe90c8a1a7407b802f059e034c14540f788c236d41d790211d66045407b876106350b6612f894a85af030c3f142438486101a167c3891fee042c0368194859724ac2b281850736152425c89af089e26d429f81271d9226e2093c4bd024d0b26094878a817f3dbc05f87fe85870a444b042b785e23dba159c62113020ac63748f208547371c7ac42999ffe3d7213fc80d18fe26b212fc98f04bb0a444af425b9b0e10bc65c425585c2039a121c29f048509161ee83d8848717f4719828a84731a144a3421d84721e0410e8980847326dc3ae895c843b1d744a841038da23a3c081419780a6065a103c38d015a0c640c7810b02e6037a0f1c3372091073628789c8835f127c172418b815a0cdc0ee8deb0fbe08d402982071e7505e614581cd0565045675983150229049606a812482831b44081ce0d1b6a040c04f804706d504ae2bb865f049d04961d88125035101261b5874900920d7c1828e9a824b05bc0a083568193133414586510191040e706809f08c20e442a783b102de01b4033821d0c62049205bc3ad1c0e42b40568cbf0cea148c0d6841d0561020e1bb839b0106040c3c6880d100202dc87e40ef86fa062a008c0110a32143c4d040c984aa195c032403983c608b2008c0110ad6018401c40c5896e03a2008d0d5002200e40629037036e4322062c011036e4324062851901920c4c14c8f6f0a1e1ffc7ab897c81931c9418440c78a2e0222062c03902f200440db8519007200b44c881ef015625d43128d5d131500460628039047214640d780c7074e15640c2853b09ae15cc72c82cd0f921f2c3e88dcf101a1eac38b8fb300be004415183751d520adc16782af0d3e03bc39d82c3048a090c66d40c782f214ec063849f1289031e49f83a70ab215cc72c812b0f921a9449d80c71279)))) (q (q (q (ReplayFast.packedGroup 6 0xa44017807b0a0900be56a850115a1005e002801700aa2aec017854f0976093c167868f0d1a034c018803b041d00be00b8055157600bc58089ed0d4a15941cf800507161bd440988170ef61d0c02f813b19f2047417d82fd0a9e11b414d81f9059e02e403d828b06a20aec327865100c9017e15f800480ab005c0178b0113da1a941cf804b023a159437a8b31102e030c3a1846c8097001415f8048805f005c4f6800505422cac1c5854f059e012c55d83af005e034c064404b84622cd429f83a705c60614598805518fd005e00282bf002e33e409d80f920160dd41e0878b0f1a203407a880d0f56373c1ba81851f5a37447d98fe91baa0714588805f02321a8434f8b17162614fc2278487017a012a00bc291027600142a780bb0976093c347868d0062005c80b80b1075e00bc01d80cb0516034c03340b193aa06cc05840bb800a153c148839b0276030480b80b10366270a058c00507360dd41c582af0da20f043c5880d016208cc50289d506ca15840178def0dea191434e817881630dd41e0878d0f561e2c4068dcf000a06142b280b11ba237547f481c50236046405d802f077502ee2f38ac915a22b3405d869f0a7e113c243804b8c8e012a060c0c103660b3c03d89d481830dd40608a0513aa0cc42b0827d061a0f02060c375030a03cc2b28ac915a2226c56683310a7e113c1288def01621e2c3c686490c8e046c08c8dcf0eda1eac6e884bf0176121c025c0c11df2092c2314017866e082430782251ac61182002c005002e012c37e87531439012e00b800502b2365c540804b152503d64f386a505e1032e0678ce880ab113c32580c30aca204440a88170e4e1d8c38a874304f6125c24c846d093a138c7184017800a0e442308101002e1bf41e590b30f3e3bb418e8a3514520de451e829d061204443b74017800a005c572828905be2aba00bc00501ea01540a5800502b2365c07a8103210e005c0a84055800a365c0ac82030195005e1d0829d06f23834230809b00aa04046cb815904620ccc0de87470256004c3528b6904ee1bd43b788110572053c0e081d3002d04ae19a812b13d9054600281591b2e03d4081831900260544101814b08a60a444f64151800a365c0ac80ca82970bb455d41039602012c58840f5860200140ac8d971c1a118404d828f0197290c0258a58800b00141e680490206032c53c9083139a047437e854f1d4e0bac25d824f2042421400c8a6b158603d435280311c5e33ec0a882711a01040e081800501960f3402486fd2106153c75382eb097642141e58e0d1b6a04043408ac300323acc18e809f1c5e052c4ef8aaf023a1a9467d826f01b6334a0a5c379053a0af43b787770222275435285fa822308c4352826a8207001406583cd06260122002c0cb000a252c5398a790222040c3ca8627153d040e06581028223001453980cb150207ac535410394f229cc4a58a81139a06cc151400588c236d400281031d660daa081c103022e290a081c0cb06020d3411686151335001600280cb072239dc09d810315ca06cc4ef410386f203e458089ed166a0e7c35286890c363fa2002c0cb069a33e4180814b000a2b944b88add13be0dd4040400581960c0467c834d0296040c088814b06f200144f389ed072a41dc352878b101a40ac502400586f2117c1d38565160222fc6f780b107820eec08d81190f162c4c6e7880d0c8e19246e88fe9017a1244243869f03aa00146a084b71c6504464c78981054624a2081c0cb060233e41a6814b02060444572414b8a9e1b447068db51a0a0c64124856b034e052c687410384be0de40658cf90206279c4f689d5059241da081c0cb08be0c3c1488b00819717bc0da8103062a252c06581b3024a2732065c103062a032c1cd8a7306e6252c195835304ba0a340d889cc862b032c18a81030722049473b89c3036604ea18ac3750206032c092901706a60e6c14689c2836b032c5214117852228a207cc1b3062903de1d38dcf101a37447d980b9022e084c81481b48197040c1d782010da2153c1c88125060211847068e7701ee408404f82a701f2133422a85350ada1ab435580cb0c26089a12eca7309be2a7a081c103072239dc09d825d06ae0e4473b8b2b1662113c55d864b13da030c1d28e0d013e118400c80db01d61f8a1abc10303660d5a12ec10304ba0d6655d89ed0f862cc212ec25d06af275414889cc84bb09741ab851515a10d5e3e1851516cd097612e894a868337e423d433593fe2c44199c1850aca3ab218dc61b0de90c66359904b00050c5628a8a088627145458b430f956a117c557430b8a16085a0ebc3950366075a05dc0bd01762b32184c2bd0d122982182c4bb0622118435985931af908ce4ea823313bd06d61d781b486030e442a78f77061508561478235021104e609c88ec82573a3c02540b7842a0c6a025c049009604ac05b828885e3428c7ae4289857e080c51a40b785e2153c1c881931c1a2a6c080809301360a24069877501ce1eb425b8a97016e2a2a178c2af210e080c1a582af0a9e0e440b181931c1a42f404d80d301ce12dc1788d3f1aea09243328d7285e3293c53042038a9e0e440c98e0d0136034c03d84cb040615dc127412b809204ac025428d8b620f02095c54f0722064c706809b01a6082c073812b0515012e024828d00960bb655a86a50a9e) (ReplayFast.packedGroup 6 0x297a008c50f000e3e740088119002e145c5838085169d005e003850f2166005a00fc14b0305005e28b8a4a801b12dc2f880e90116029c131817d013600bc20283f90c22112a003c0070336003400380a5002e43746d68265003e04442ac821f01fa0a52006c0070022003436b801f0c5636b434a82c50ae212dc6d28da90cc20bfc074401f800e0294095400d800e087c0068007014a04446d6400d800e011410f4007801a001c08a803f09ee046a006c007002e0732003c0bd00220454003800d0a760dd41cc81b70ab20cb4754878b0f1e373c3d781a10ae602e4075400d836e1564006850f15f1003605a829103ea041c08680c9093606fc0734007822a02f405184d7014a005c0ac80110126007c8698f6f1012202c3d787170432035c060869514061a142868cf1193601fc003800c818304fc4f14093817a005c060812f1ede20143b981ab0266024c3438ddb02fa08444f240938266005c05e80c1025e06ac7b788070f5a18ac29d81350126336c6ed818102fa0c740808f3513c504ce0088017014602f408a80c1025e3dbc402877306ea04cc09f813d00da1a5409a89e50d0e0e5414e82b30292091c5d641358a1a0314044412f802e0454869401f93c23dbc40487af003d045605e853b014602940088115022204bc28781350946127c5a24135873206dc2ac8282825f143c08cc51715d1045605180a5002e0444287851713e504462308e0d0136058c01740c18022005c28789dc817b004400b80a5017a431c060850f09ee2d7a060c50f15e102f62308e0d013602940b180a3005e04ea05ac399036e3dbc31587ff1bfa373c18e81188147028c008856f0a0602d438186951a7207ec2878b6e816b02940b180b50a1e145c5a540b59c1a118404d84b7088a01bc2f840a3836e005c8754045814a005c2b78e0d013e1184083839102c6153c368856d008a1bbc3e68455151214d2022c4611c1a041c1c8854f0da2023429a84c70b4219e425d81a70cc2011201fc011007d00d601a87fe80c300d43c5403f8a1e29ba01acdcf101a057200fc9d90432276a00bc013016a005c030850f21ba00fc01a8503003e2a6201ac3ad070600d46da81e502e602f2030c013002e143c01f8291035d00fe2818ace803f2dbc01f86e916b5005e030836b01aa148c2968135025e01b405182d7003d004602180f5002e045400880c1008606dc08890dc828b1ba43b540c1839e385407a4011855e03040084103868a0a84100904d1eb642e400f80cf1ff103060bf8103018204560e890ea820705fc0d880f1029a045408185031475040e2ac8503022a05fc6ef8537021e139415f81b50ae6040c24f8144836b1f2c3e888010e2e0d3c0da414d82fe3e340a641b595323f7455041b186720b2a0d7c503040906ae28789c0834f1bac33286ee8337143c53e40838a1e020c4da418d8a7a14e44da417f808603d20bcc24507ba110c1ed40ff80a6063a008c503002103be00884d7058d004607f801101de3a24310837f20a202b428c89b9031e25fc4d8859b0c4a3572077c1cf0c42066c28c8949137225fc07789b082ef1854225401181fe00441a18151821e2bac04f80a704c605ea008c0ff1c2a00420a5c001030103fe08a80c90152052c0a6815102ee06dc29d81af1d1203fa0bbce890522272a0a8c53b0a32249c0db81af1355053608a90dc8297045402181458a1e2d6a0a0cd49028904ee2878517167d04ae2878b288237143c54e411982fe354208ac3891cee04460e880108207143c5b240c98192143c55540c98192073c054810305a606dc16e4103820614f404182d28207032415f850f15a50326081811a815302a408880c9002e2a947f6812a8207010c00881028193030408c8e15018202a408a80c882230444060813b1fda140c2878af48277044406080a9022b004c57184fb15c1044606081150222371400841158192420c0608e15043614644b4811512de0e940c640c9818202a428c8964802b0ab400a40c1802e069416340a98192030405480130257140c556411b8a32253a054c0c90152046600881118a32140c4b740c18192030400982910122140c53840c1819202a4008851912d225bc08881151d1e0a4449d40a99b2e0edc2b78703015203040dc896f09fe25b2060c519018102a61db8adb01520d3416d81b9065225ca048c1c9197e07b408385270121045628c8972822325ac0e58c7f0c9602e4408881510021c547b7814d1276259c25b85cc8193032400b828082071464281895c81ff0a4454a40c9802e032207cc8ef067204dc0b782e4819303d46cb80c901eb004416340c99b8a010c28c801101ea032408a88111002157a07ac55303b503260d290ec802f377c57580a7013e005a060c9730a7a020a05ec1350fe102ee25880af01c902c60bd8107021a05da052c4b1011f02bc074407b819e0292033c3b1011d01961ae8eba80c73294687816719cd017e02f82e904b5017e2138433086a32aa02accb9084232c200dc01b1f61011622684070089012e57b8d7a80630564185402f896e096200bc0410a4a148c0d681ab06c603440b9806301fd00167478005071639dc00b8a9b0a2a012a00bc005033600bc0028017009606940ac82d4805f012c0ac8031005e005c67c831120960c12018c141002d00be025801702b200142a781a5059e)) (q (ReplayFast.packedGroup 6 0xc8c232814e8347001404281e104b6068c1a381b483473fb40ae818504f207a40d181d506f2159475682311a7a09ba13cc3431f1a415c137815d035214c40a8821883470e840d48dc504da113c005802d015a057413780e90186192c24d87e2810b001404281a2838f12dc062861501ce19bc33880d501a20d5418141a3843214041194085834602140ae81590406071c062803e838f1e5413780ad052207520d1c085000a053e005815c810b071c13f8185000a096c1cf811d050a07a414e832105d609bc2b2827905ee1de43be814f0e8607540d180ad010909e62b2826f04b604741cf86a508a21df43bd87431026068c13c86f8850b00142ba81b484ff00140a581b31f5a096a0e3c0050e061bf40e3401f82ae007c073423d83de42c40d541ef83f23dbc0fa41c78a2a08ca0d6c0ed032b065419d833d1c2a012428a81ae832b0ebc70341718bee1ec20b7c325065609920b6c39b074a05fa04bc375012e0f020b4c7030095055e25a80e880ab015421a8433083632ca0a4c17f030e09bc13b826b06ee050e2b181d680ab015421c84231b31050615a8ec8825b36e407dc043009102de1cd82988047008c2b48549013604340b982e681432a843e98a9880e70134074406da1c2055a031cecb0009002e00583ad0ad606b40a190470eca2b6c1c18795034a05cc0368e21031e0654074804f0a4a199c1838141044d011e27f824a801f018c0078c9902d2324a007c16d02e2337a005c3830016011c05081950a46376407d400b801602dc3f8800f01a2026c03940b78016027c053804100e7385402480730061002e1d68383031e06542918737035a0334005810d050d0286074804782de04941c1812d075a029c03680ad013e011c05082a7047a169c2cf86af016d03ee0398e15009212dc7eb40a1875a0e0c0508737035a03ec005836f0a523a9a050c3ad0706148c2978e391d4d00f60a481dd007a071c050828f04fd031e1df80f5000a07bc06381758e061a541468d3881eb03d40248205065a010c0f640f582b20a2407a8adb06620a8410d40f58662082419781eb02b20a14144817501e603d2150c4ff04890a6e2e585d10ce1045e0bc8f94800f001c08b4005800e0012024c00700910a5600383d6851b001c57b4289800e33e2142c007202d0a0e0038b188503001c494427d800e252a13dc00714d509de00389d484e3001c4af426f800e2b5a136c00716c509ae0038ab484cb001c56e4263800e2c4212fc007161509760038b0084b7001c58d4259800e2d32128c00716b9093e0038a088497001c4d94247800e2c5a122c007166908de0038ad08467001c5b8422d800e2a7a112c00716a1087e0038b608437001c59c4219800e2dca10ac00713fd084600389e6841f001c4ef4209800e27b2102c007131d080e0038b3c83fb001c59541f9800e29ca0fac00715e507b6003897083d7001c57241e9800e2bf20f2c0071301078600389ba83b7001c53c41d5800e2a8a0e9c007139907460038a96839f001c54941cd800e2a020e5c0071535071600389368383001c53241bf800e28d20dec007145106ee0038a1c8373001c51e41b7800e290a0dac00714cd06be0038a608357001c52c41a9800e2daa0d3c00716cd06860038b128337001c52e4191800e2b220c6c00715a9061e0038acc82ff001c55d4165800e26b20b1c007140905760038a0c8077001c5a44027815a42841d78fe502ba00ec01382a9046d057631d81e08297052c0038b031679052e0a58b3a829b001c75e8b3c829713fc59b40278da61b54013414983ba0e1c6f582151dd500f61c38345213a07a42fa860f054a00f209ec4d50492092c664413b8a923fda09ac06f101d04ce7c08c7e825f001c5398aa31ace2a6a095c5651ff9012e0038695009504a600389c28237001c592832d15d9046608c8a630d0e28ca08cc6850d1228da088c007213d03f62b0816481eb001c1ac40c78206061a060c00709fe2dc205ec201210102ee82286dc816b0c8c09440a9800e412a041c0071c12359c2a18b5c802f2cc4003c0c10152001c04180f5037206dc02180b5002e044448d40b5815202d405d808301ea06dc0dc8007124902d605a80bd018e03f405480831b8a001c07a81b912b60a444a340fd800e020c07a81b91ace1a2c3ff8805101a1dcc63f80fc818f02a40418dc5000e03d40dc81fd12b102f604180a91b8a001c07a81b9036e0edc05e8291123102d605480831b8a02d4060800701ea06e41db80c7137225343ca82c281eb03d428c8007218504561ad81ac82231e544b740838a3202d407a8007031a020c86440fd818202a44ae84e515b604042ca895081eb385405440ef8d3616240c840eb837605ea06bc409080201bc0d440c9881201bc06f40bb81aa02ea063c991036e24aa060c4d7000e0b1a05ec917036e24fa05acd970153001c07a4017802e02a448d40a380823f4a003c007015a03a424d8cbf0a6e02d42ac80a30ae61f2c40082d901be02e416683a3019212dc747851710062b1205ac007015a037c05c80e9096e0e3473b82d90122145c4f889cf039627ba051c007015a03a425b8091018d024e1d2826c810b02e406f407f8a823cd2022c3451e7500fe142899a805f03245574017855e03ba008c52305dd001e0038e150a1e004425b85f1001a03a400f83470a06) (ReplayFast.packedGroup 6 0xba0fac29f01cd038610e822301c2098c0fa822504a213fc10f8e89034a01240d98214844b098c19383951bda09420fac1f50d0e0c9c1c68cbf015a14dc15540e184460874070818b035503861298215045e1b5c1db81f5065a0384024823103550386343832d015a0ddc0d9879909c21e3429b8771100203847bd81010449094e0488adb009209061288501043d08be1cc8397042a02240c84225a14a0b02111c21d1d1e09b210ec21d152213fc547421d839e017425a8197151d086612782191ab2272210cc24f0972087438089eb0432023c4fe421d9b3e093a10cc24f00c6282c1cd84b90442017450341a7846e31fc0d341f78e0613ca001c42f000506662188002832f144c00141958856000a0c6c4350005060e284800282f313f4001416f8846000a0abc41f0005053620d800282871064001413d882a000a09cc4130005041e25c81cc80db067403640ff871203fa011c1070045016602c800480af015c0024133884e000a093c3770452093c0a181a6817f05bc05f4007800e06ea092c14904e1047e11f83410279035606a8702823715840b1410587421a94406902d04310086010851d0a3e1b7410c87fe817b12f405e4103815e0122015c07505e619ba012c02b004a036a02fc05f089a000a019c03304dd03e604783f881ef12e42f8815701a603dc4a09003009a435c33540f78cb6203c02a40d58dae030205fc1e5063e07b202ac44b00aa000a05bc29b0dc90226005879501aa0dac3ae80050e06049405486b30be2330c00184010846368a03ac44707de000a01ec179000500de1f08002806b0e240cb402d8a36000a010c3a10635000e0018e150042000c7aa8d97164e010c56f8687005a27a404484af163e2c8434a8d67006a34a2016c0210006056c7aa40038042000c044800b005a2c7458f8d590eba12e402b8a7b156e08740a640038006008458f8003006e00840168e0b1ab229ec55b8b1d007a2c8c2b38059043a2c9a01ec02104421a8c593863d00ae27a201bc02100062c740168b1f089e1d744f483a70aca061425c8549164214fc76481271645000e01684b90a921c047108f650752000a016c0211eaa3e5c005808913ee00dc7c983ab000a00b40ca8dd31f32040c1be82b6806f00847aa8f97006e00ee08b803e806f00847aa80051ba6002c4fb8089017e3e62010c03b09723d8c01d8b03007a008403a8021007600f425c839b016e00dc4cc8105169500de1bb8021026600dc4cb40b780763af44fc407580ea293408f892c80eb0084001803d00ea2d4c08f899c80eb159401e802106ee060c0908def016e1e2c3518dcf01ee3ff413a8ac0807b00ec25c802101f200f403a80e70172374464b873f0d4620045a98fdd169501d602e803a807b00ec25c805d00ea00ec1cd80210006328c4fc89f5137a088426f833f138a00f44eb4075807612e401080750236000c65189f913ea00dc4f9411b9d9214942a2813913dd01d601d84b900ba00ec25c8075011e2d0203ac03b004212e43518075192d03e6765803b804203e40818327000a0edc6e98377007503e600283b71ba6088c07c89f70732046c7c980c70331046e0fb82911f3103e60c687a501f2046c7c9422383ee3e640c680890f4a0a447c941f7831a07dc048808883ef06340fb82d91f2507de0fb811b872e00141db8dd3023606620fbce89031b06340028dd301120e6c1db80f5033337b412c418d800a00841db818d034a05d20c6cdd3044a00dc12c4021804206320b5c3730d4a0c9c1cd86870c361dac28e816b1de90636044818d1b1e145412c418d80260a52010c0210111060e1db833107be378407989550f8626520a7c1b7065606fa099c55d0d460cc405b410382062c140c18aff029e2c3412f875d15620ddc0998b06829f097c0a780570111060e005808904be1c0425c82410005040e044810304be0174001414f84be1bec2a3810304be3d9400141038972097a04bc39b012d000e3598dc9000502f622787330dc102ee1d780bc80d70014381404f809e0804035404f85b202ec081833f0c72088c30981f7009e060a05dc195096200140db81b5037606ac0e0839b044101ae25b8f950a0e0702019c68706f61b5c157806b02fe00cc196819904d6053c009825b017606320cccadb031a13fc11b414f8e0609ac1a686a50ced01ae0058277033200cc11782710a2a08da019c2770aca1a1c1bd86d702fe1c0c196803304e201ac0d9878d09c237bc40085430c8a1b6c0c88625029d00ce0bf856504b63824837803304a61ffc135818d04f6203409f8cbf1eba1494291907484b7150411b4253855e05fc19686d720de09ac0038231867e05a2117cf9d046e42dc13541f398fe066a0ecc16318fe09da08bc74d070237140f980ad01d2063c06f8107045e0d1c12981d900de12dc33383f3022d08be05680e90e9a199477f42198d4a0e84191829d101a1ddc05a873b0de60be413b822f0d9d068e38082f4803f12d400f414f896219b207dc03101f504461bb837d039903c63528246807700ec7aa906904bd0306002808503c2030407881b4818300140a7808503c2030410c82030222096c009815d0aca06140f4829d04060dcc1ca86a51eba3ab440888130ee21dec17c826904de0b640ea828d1ed5030600280c0829f001412d808503c209e40f481a30432))) (q (q (ReplayFast.packedGroup 6 0xde2a08037009d016e00b81a10102058a022c4b9000a12c400184b7093601bc022803100d2150c02d862b1ede1ffc403880d0f5a069c01b806c80b7041c0e8827b03a606cc3e140458972000c002806f022212c425b849b00b601a4022810703b6072c040822903a606940114045808a3dbc01b807080b7000c25c800500de12c425b849b00b601dc0228240802b12e400284b1000612dc24d801500de019c02d807700ea01162a1862b008901de0e581790459016e00184b9096212dc02d4075843e05e412840678972000c002806f022212c425b849b00ce01a42a18075006e1b7c038cdfb034d016e02d825b00d200dc14881ca80df0754101829104dd01b677c81870522005a033c0690a86019a034c191039e0a440fe406782da011431581d104f6113c32587e30172030c47681d2808b044436f88070f5a3be40c380170522074200ac0150089013e7b7862b08f9005625c8005096212dc38180151c66088c1158227068a350c34a828d1b5e36540cc8cc0802b12e40028703096212dc0278d530029013e25c84b7000a1c0c01d804f002b00541a28150809f12c425b80871a8606743348227013a037a022c4b90076001425b82430e0602a43598da302de330a01dc045035a000c25c8005096212dc381804f027e019c331865d1aa602ec01d4067808a000c25c8005096212dc24d8639036a011e02381bb033606bc03381ab0dc2113c2a0862b0e69011625c84b7007d00ee0d581b500ce105c0dd4003896e12e401f82d90005009e1d3839b041100663b58210800712e400180190972045c0b684b1047e0384001849b033604a40de8011889e078a001c4b9096e00fc008865d0cbe12e400284b1096e000c02282271a8602b406f8695051a0bcc0504003896e38cc008865f0005004e00b864b02fd004600984b9000a1c0c0088003896212dc0368002802b1a5414680a0800712dc0014013897212dc01d40118972001425b8e3300d2004479d822b1e720a2c2798032802312dc7198011200e077433181c28023004403484b71c6612e400280130062009c19f8033002a17dc6b8866903ee077c12b8355004b00942d14015896e38cc17081f68027004425c8005069a0b6401984b9096e01a4719800504ce07dc79c82e1053e19a411385a100260ed40128014802301a41c0833b1db20e0425c8117096e02b465f818f0192037c0a9801080d312dc7198667200e089c0ef8077096e38cc3b48eef0972045c1c084b701ba01bc14f80690cca3b64012824c80d30e041308071046a01a40124077897201aa03ac037046618ac0e54067835e00dc0d5405b832200dc11b403195b6015c018405981ea05a202bc13700020cfc058405181d2029c073817d043a026a00ec129030a0072023c685035d00f68018074806300c40238216805f1a1410c4023805e0a440fc400180ce056c00080670ad2152401187fd0326029c04f8041022900760df81ab033606bc0da81bb0382156c29f868b017900060338001009204ec0858113034a05cc03180e7096a060a007c37306f6080a000c00f015a029c02880990002002c1a4804900ae1a5436181191a21003e044805b0032001c01e400180ce016c033856900b2019c053809f001e002c04c8349011200742a480ef0ad2012436184b901ce05cc042807d011a0002007c54906ce0d8403b81928003003c652800102be33f2042c0910d8602141248c9e812328545088a1f02d6284a042c6c302be059c042824919ea00046714085942a284450f8a13141e055405a4067803a014601e8089000d00f600581b6803b356400ccdc5071a002c0e48cbf015a024408085230092081c0a78019215e007404281bf037201fc0d7401d87622b6c033801d00a20b440748663096e035c01e40db845e362a050ccc11b2a050c6d04003814205bc0018d84814332dc09e8cae811f023c654816f1afd023e001813d1961018e050808f1b4e018c0a581ff0a9232fc53f905f1665023e04780a10a2a2ccc0768ace8143023c0ac8549197e0edc031833101f2055434a810d03f6028406d8acf011208642b281b303ae0eec68887611629028603180f90a9232fc0aa829101421ffc40681e6821b023c28a8b6e81f315240ab808f097232fc0868291099603e2086c515153103e628a8ace80eb19bc09a807481b71454047c08f025a036c02d80a700b602bc25c8549197e03e408680e7032a018c0b84195887611120b8cafb0d2a2dbc3448194821b12e422680af0972152465f80e700ea00ac0378135081a1bec0b840f9897203e402d80af2006097c1fc866b0ce203dc2cb40db897204b42a48cbf0dae036c08681fb0d2a03a4057809b01ce065410ec06f088a015407cc5cb01f1036e36b812d03f61a543fe809f09ca12e42a48cbf01ce06542ed82f5204603dc06d419581ce097c10e806f026a05c4206408f809212e404741578a920b3a09cc1950272055c6574195996e06546c2421d843a366c65d81431b11087610e8d8302ae32b210ec1950439097e0ce80e884b3148c292825884b7091401b81fc84b33a8c2774253800e06da05fc0bf044a0812010c6a50d0e0dec01042318a2a086205ac29d016a1a1c1918cca845f32f40a18d9c81c303840fe4225817e097419081ea83e307c40b142239e721974145421d996a04e465d40338066) (ReplayFast.packedGroup 6 0x841074009800a001c70a80c100020124006800b041e08441bd81050ffe0022005c005000e003408b8e150182003c3ff880d0015003e04181ee801b045c0028f8d068637d41b180230951002e00280071c2a3fa405480f1001a065a004c0011ace093a002c0090c42001400481ad0066005c70a872500161ffc40681f2801708f400281b48013005c00480050296044400587ff0fa60912005c003000a1c0c0048001041220346ea86450cde002c102802d0c2a06da005c00301d2005c00481cd000208241d38005029602bc0fe80270442086a004c3b700060004002839b001e1c0c004866f0ce21914312800b01ea004401287ff101a375408d86f680230ddc1cd83c11bde1e3428e80d880170edc0028703000600240038011000619c4073803d01d100261db800b0012004c1df80031fc2001c0d88005000203a40578169067e0072009c009076e001c00281b102e9002e009800980020024140802d0c2a04a2004c009000606cc0054025876e003c1bb86df1cea150400c81b304950066000802e80130edc07a800f06ee0e6c001800100120f0405c878b1b9e04ac6f6821880270edc00380030023004409f80508017040c0744009801e0ddc00380010012002c0b1828104ee192c14881f103a600ec0c5812880171594004800f06ee0e6c002870301ea0f046f7878b0f1a191440688010cda18943ea8541034d002600783770736001c00283af031200242b280f50c1a0f046f783bb0f161914100820b1bae032c11d870306a6014c77b820c8013001c00783770002002432280f503e1002600082130251001e00c8009001e001c0058013004a0a0c05282d904c608840ed40258aca0b6401280b9024608b40528145043d009600180e68027001c00180e701d202bc006825f01aa004a00cc0010422058c004800f000e1dfc408880105b2074c7b780a5042900260048019000209dc00182911fc2074a00cc00700323a24003825300470d14001800102a2043c07580e680331594007800906ee001400b802300660614002829103b60a7404987ff025d005e0018fe0801309140038017001e1504000820904ba1dfc837881103d6200474481110fa5001e003802b0409001e00c8003001e0ddc0208001000a15840148009000e06cc108802500720a4409284cb006a02bc0a28044806b000407280cf01fe00fa012c00300020e3405685cd015602cc8138024800f00a402085610032003c1bb8001000a001c01c80ad0156409c0a480bf01f9001e014800f06ee000401a804501ea001a01ac019000602bc02180bf069a047a014c0490086011a00cc029000600040028019009209f414880af0a9a049403d8047006a034c07140478092079400780bf03da092c0b0807e8033006400780010086011c10882650366134412340478086003c1bb8001010200fe093820e807300040e981d703b500660208561005218940078001008e1ffc40680f5007e0062014c6250082003c00080050c82012401c804700520522023c3771f16011201cc0490006003c1bb8001008a150c36f880b0e2e00e410881b301ea048201cc377015a0e340408039197e03940c780d300f10116000826301020852020c01702ca003c1bb800100b500260e2800f000204a40dc8009036d00fe007803f0366076c04b8262807f003c088808080730004108820f04520862018c1db1ede098a015c5150489009e0068010801f0304002814b0352003c000815d004e07840d987c304de03cc0da402783620302007c0c1000a00040ae814b001e06cc0f08027005600cc0da8003000a03a419f8131012a012a015c003000a0a447f081d4804f00140a5832d03d1003e0608005035200040ae8027000a07a400781a9000600140a5800102ba1c0c0638ea900c234b2013c7c304dd002e0138001801600ac0008031000a06941a680588057000401880a90d66002c06a80f51afa03ec1a640018062000401c800b0006039c06a81c7005500e600180e701a203340448345021205ec02090b920ba00e201dc159044a0cac018820e8023000c00880e7005703a4009804d016d004e0098f470055004609f801103020cf412c8ec900d500560c6814d0266329a008c13f1c66005418b833d00ca0ad40a0817d0022017c01bc5f704a9004600887030a9609ca00ac6ad04a9004600a80370d2a1bec00840379b72005600880050d2a0a5c3814011802200140d88694802704e406d401189ce0ce434a85470af5001e7b78007012e0972003c80b0e2e1ffc6e790311cc60822001c4b9096212dc001819704a1000e24d84b7000612c425c80130182013c0038089002207441588162802312e425b80030022065c0e54011800e022425c80130182126c25b80030962013c7b78f2f006d001e003800b0972004c060849b096e000c258804f00223dbc3ff880d1e420762009c4b9000e12dc7ce803e8023073c0e881d304f60e9c0084007897200142588003008a012400a8047006200ec0378069000e150c08881cd0412004c11c4047893612dc00184b1097203040228049002a011a027c1a100ce076a022c4b900060114044803b01820444027810703b602040e9404f89720114044803b00060304088805b096212dc24d8067006e02040fe825b0a86013a01bc4b9096212dc24d8219006e0852033c24704c6)) (q (ReplayFast.packedGroup 3 0x360108003006e0052005c003001600340fa40218006017a00ac015011d007e062808b01cd00060d18000803b03dc000401980ba000200bc01f0001004e6cf80008023051c000400f9b720002006c5670001002e2bc80008013152400040078a8a0002002c0630003001400380c100023854004800d001e006410a800b0a863dbc36c81d30c4a02b42cd8674801f00140038e15002209440088009000a0304003800d001e04740018f6f1e42205c3a1846d017217340e540118a2a0022007ce1504c600c42a190b1015a099433a819f048d00360048005001a1454123400d8ffe203400480011e4208c2005c0010422) (ReplayFast.packedGroup 2 0xc0038001009202bc06240038006006428580048003003c00580070002005c1a58057018a17c400984b700120034057801c801b007c00d80a300a1002e00380c5096e17c400486150016017c09a82928017001c25b81768013001c0048010800f000c074800d00e6001c0058055015e3ad2003c0070339))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27473 : (runProg 6 (evenMask 217) (s27473,get4 s27473 0) p27473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h63 h64 h68 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z5283,Z967,Z967⟩,⟨Z1788,(R Z6344 u80 80),Z1788,Z1788⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4331,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1191,Z5459,Z1191,Z1191⟩,⟨Z1978,Z6684,Z1978,Z1978⟩,Z2946⟩,⟨⟨Z459,(R (R Z4624 u103 103) u106 106),Z459,Z459⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨(R u44 Z2246 44),Z7393,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4997,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R Z5980 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7735,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4062,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R Z5328 u20 20),Z1030,Z1030⟩,⟨(R u44 Z1826 44),Z6412,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u72 Z276 72),Z4414,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z5497,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R Z6798 u68 68),Z2035,Z2035⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨Z1416,(R Z5710 u106 106),Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7455 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3357⟩,⟨⟨Z748,(R Z5022 u106 106),Z748,Z748⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6064,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2512 113),(R Z7795 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),(R Z5364 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1856,Z6528,Z1856,Z1856⟩,(R u120 Z2776 120)⟩,⟨⟨Z317,Z4494,Z317,Z317⟩,⟨Z1333,Z5545,Z1333,Z1333⟩,⟨(R u45 Z2090 45),(R (R Z6882 u64 64) u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z550,Z4956,Z550,Z550⟩,⟨Z1450,Z5755,Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z7513,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5201 u20 20) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1629 u64 64),Z6152,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2530 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4274 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R (R Z5398 u20 20) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z6596,Z1945,Z1945⟩,(R u120 Z2877 120)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z4560 u103 103),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1359,(R Z5601 u106 106),Z1359,Z1359⟩,⟨(R u44 Z2199 44),(R Z7200 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u44 Z572 44),Z4977,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1488 93),Z5802,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7565 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3531⟩,⟨⟨Z922,Z5245,Z922,Z922⟩,⟨Z1723,Z6256,Z1723,Z1723⟩,(R u49 Z2577 49),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5293 u106 106),Z971,Z971⟩,⟨(R Z1813 u103 103),Z6360,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2628⟩,⟨⟨Z218,Z4346,Z218,Z218⟩,⟨(R Z1196 u88 88),Z5467,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1989,Z6696,Z1989,Z1989⟩,(R u60 Z2962 60)⟩,⟨⟨Z488,(R Z4651 u106 106),Z488,Z488⟩,⟨Z1396,Z5666,Z1396,Z1396⟩,⟨(R u44 Z2251 44),(R Z7408 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5004 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6000 u68 68),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2493 49),Z7745,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1039 u68 68),(R Z5335 u20 20),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,Z2744⟩,⟨⟨(R u72 Z285 72),(R Z4438 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),Z5512,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6840 u68 68),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u63 Z3018 63)⟩,⟨⟨Z535,Z4932,Z535,Z535⟩,⟨(R u60 Z1423 60),(R Z5718 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),(R Z7465 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5029 u103 103) u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z6084,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R Z7816 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4226 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R (R Z5374 u20 20) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6548,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u63 Z2804 63)⟩,⟨⟨(R Z324 u8 8),Z4516,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1347,Z5554,Z1347,Z1347⟩,⟨(R u44 Z2138 44),Z6948,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u60 Z3067 60)⟩,⟨⟨Z556,Z4960,Z556,Z556⟩,⟨Z1460,(R Z5763 u103 103),Z1460,Z1460⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7523,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3471⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5215 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6184,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4284 u20 20) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1149 24),Z5421,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1956,Z6616,Z1956,Z1956⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4567,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1368,(R Z5610 u106 106),Z1368,Z1368⟩,⟨Z2232,Z7245,Z2232,Z2232⟩,Z3206⟩,⟨⟨Z577,Z4982,Z577,Z577⟩,⟨(R u93 Z1493 93),(R Z5823 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z7628,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3547⟩,⟨⟨Z926,Z5258,Z926,Z926⟩,⟨Z1734,Z6280,Z1734,Z1734⟩,(R u49 Z2587 49),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z983,(R Z5314 u20 20),Z983,Z983⟩,⟨Z1818,Z6372,Z1818,Z1818⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z244 u77 77),Z4370,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1203 24),Z5475,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1996,(R Z6712 u64 64),Z1996,Z1996⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨Z499,Z4675,Z499,Z499⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨(R u44 Z2255 44),(R Z7441 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3328⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5010,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z6020 u68 68),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2498 49),(R Z7762 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4102,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R Z5343 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z6448 u64 64),Z1834,Z1834⟩,(R u120 Z2762 120)⟩,⟨⟨(R u72 Z289 72),Z4462,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1309,Z5522,Z1309,Z1309⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z6848 u68 68),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z541,(R (R Z4944 u20 20) u103 103),Z541,Z541⟩,⟨(R u60 Z1432 60),(R Z5727 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R Z7480 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨(R Z776 u77 77),(R Z5036 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1591 93),Z6096,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z7842 u64 64),Z2522,Z2522⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R Z5380 u20 20),Z1127,Z1127⟩,⟨(R u45 Z1886 45),Z6564,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u72 Z331 72),Z4531,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1351,(R Z5567 u106 106),Z1351,Z1351⟩,⟨(R u44 Z2151 44),Z7029,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z561,Z4967,Z561,Z561⟩,⟨(R Z1464 u124 124),Z5774,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2382,Z7541,Z2382,Z2382⟩,Z3495⟩,⟨⟨Z883,Z5226,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4294 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z5437,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z6656,Z1963,Z1963⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u1 Z421 1),Z4571,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1376,(R Z5618 u106 106),Z1376,Z1376⟩,⟨(R Z2237 u108 108),(R Z7304 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z582,Z4986,Z582,Z582⟩,⟨Z1500,(R Z5845 u106 106),Z1500,Z1500⟩,⟨(R u44 Z2453 44),(R Z7632 u64 64),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3564⟩,⟨⟨Z931,(R Z5269 u103 103),Z931,Z931⟩,⟨(R Z1759 u106 106),(R Z6312 u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2591 49),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z5319 u20 20) u103 103),Z988,Z988⟩,⟨Z1822,Z6392,Z1822,Z1822⟩,Z2681⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4384,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z5488 u106 106),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2003,(R (R Z6788 u68 68) u80 80),Z2003,Z2003⟩,(R Z2997 u106 106)⟩,⟨⟨Z513,Z4923,Z513,Z513⟩,⟨Z1411,Z5693,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7445 u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3351⟩,⟨⟨Z724,Z5015,Z724,Z724⟩,⟨(R u29 Z1556 29),Z6040,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z7770,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R Z5353 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1838 44),Z6512,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u120 Z2772 120)⟩,⟨⟨Z300,(R Z4486 u106 106),Z300,Z300⟩,⟨Z1328,(R Z5535 u106 106),Z1328,Z1328⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6857 u68 68),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z545,(R Z4950 u20 20),Z545,Z545⟩,⟨Z1442,Z5738,Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R (R Z7487 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3424⟩,⟨⟨Z796,Z5045,Z796,Z796⟩,⟨(R u24 Z1611 24),Z6120,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2526 49),(R Z7848 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4258 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R Z5385 u20 20),Z1140,Z1140⟩,⟨Z1930,Z6580,Z1930,Z1930⟩,(R u120 Z2869 120)⟩,⟨⟨Z343,Z4547,Z343,Z343⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R u44 Z2191 44),(R Z7106 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z565,(R Z4971 u103 103),Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5794 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),(R Z7545 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3501⟩,⟨⟨(R Z906 u20 20),Z5238,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3774⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4322,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,Z5449,Z1167,Z1167⟩,⟨Z1972,(R Z6672 u64 64),Z1972,Z1972⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z441 65),(R Z4592 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5636 u106 106),Z1382,Z1382⟩,⟨Z2241,Z7323,Z2241,Z2241⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z594,Z4993,Z594,Z594⟩,⟨(R u29 Z1505 29),(R Z5964 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7730,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3574⟩,⟨⟨Z936,Z5275,Z936,Z936⟩,⟨(R Z1763 u106 106),(R Z6332 u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2605 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,(R (R Z5285 u103 103) u106 106),Z968,Z968⟩,⟨Z1789,(R (R Z6345 u64 64) u80 80),Z1789,Z1789⟩,(R u113 Z2616 113)⟩,⟨⟨Z194,Z4334,Z194,Z194⟩,⟨Z1192,Z5464,Z1192,Z1192⟩,⟨Z1983,(R Z6688 u64 64),Z1983,Z1983⟩,(R u60 Z2947 60)⟩,⟨⟨Z475,(R Z4628 u103 103),Z475,Z475⟩,⟨Z1391,Z5663,Z1391,Z1391⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7395,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5000,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5988 u68 68),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2490 49),Z7738,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z5330 u20 20),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u44 Z1827 44),Z6416,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u72 Z277 72),Z4422,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z6809 u68 68),Z2041,Z2041⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z531,(R Z4929 u103 103),Z531,Z531⟩,⟨(R u60 Z1417 60),Z5711,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),(R Z7459 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨Z750,Z5023,Z750,Z750⟩,⟨(R u29 Z1567 29),Z6068,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z7796 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1098 24),(R Z5368 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1865 u108 108),(R Z6532 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2785⟩,⟨⟨Z320,Z4495,Z320,Z320⟩,⟨Z1335,Z5546,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z6883 u64 64) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z551,Z4957,Z551,Z551⟩,⟨Z1451,Z5756,Z1451,Z1451⟩,⟨(R u45 Z2337 45),Z7514,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5203 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z6156,Z1639,Z1639⟩,(R u49 Z2531 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4276 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R (R Z5401 u20 20) u106 106),Z1146,Z1146⟩,⟨Z1946,(R Z6600 u64 64),Z1946,Z1946⟩,(R u120 Z2878 120)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(R Z4563 u106 106),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1360,Z5602,Z1360,Z1360⟩,⟨Z2204,Z7204,Z2204,Z2204⟩,Z3195⟩,⟨⟨Z573,Z4979,Z573,Z573⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),(R Z7566 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3540⟩,⟨⟨Z923,(R Z5250 u103 103),Z923,Z923⟩,⟨Z1729,Z6260,Z1729,Z1729⟩,(R u49 Z2578 49),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R Z5296 u106 106),Z979,Z979⟩,⟨(R Z1814 u103 103),Z6364,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u65 Z221 65),Z4350,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5468,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1990,(R Z6700 u64 64),Z1990,Z1990⟩,Z2965⟩,⟨⟨(R u78 Z491 78),(R Z4655 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1401,Z5667,Z1401,Z1401⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7409 u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3320⟩,⟨⟨(R u78 Z714 78),(R Z5005 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1533 93),(R Z6008 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R Z7747 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5340 u20 20),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1831,Z6436,Z1831,Z1831⟩,Z2754⟩,⟨⟨(R u72 Z286 72),(R Z4442 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1299 93),(R Z5514 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2068 120),(R Z6842 u68 68),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3041⟩,⟨⟨Z536,Z4935,Z536,Z536⟩,⟨Z1425,Z5720,Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R Z7466 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5030 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z6088,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z7835,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4227 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R (R Z5375 u20 20) u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6552,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u63 Z2807 63)⟩,⟨⟨(R Z325 u8 8),Z4518,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1348,Z5557,Z1348,Z1348⟩,⟨Z2145,Z6951,Z2145,Z2145⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z557,Z4961,Z557,Z557⟩,⟨(R Z1461 u124 124),(R Z5768 u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2363 109),Z7528,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6192,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4286 u20 20) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),Z5426,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨Z2233,Z7284,Z2233,Z2233⟩,Z3207⟩,⟨⟨(R u44 Z578 44),(R Z4983 u103 103),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1495 93),(R Z5830 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z7629 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3550⟩,⟨⟨Z927,(R Z5261 u106 106),Z927,Z927⟩,⟨Z1735,Z6288,Z1735,Z1735⟩,(R u49 Z2588 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z5315 u20 20),Z984,Z984⟩,⟨Z1819,Z6380,Z1819,Z1819⟩,(R u120 Z2667 120)⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5476,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z1998,(R Z6759 u68 68),Z1998,Z1998⟩,(R Z2994 u124 124)⟩,⟨⟨(R u78 Z502 78),Z4687,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1408,(R Z5682 u103 103),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7442 u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3333⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5012,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1553,(R Z6024 u68 68),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7763,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z4103,Z35,Z35⟩,⟨(R u93 Z1070 93),(R (R Z5345 u20 20) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),Z6496,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u120 Z2763 120)⟩,⟨⟨(R u78 Z290 78),Z4470,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1315,Z5523,Z1315,Z1315⟩,⟨(R u120 Z2073 120),(R Z6850 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z542,(R (R Z4945 u20 20) u106 106),Z542,Z542⟩,⟨(R Z1434 u20 20),(R Z5732 u106 106),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2325 109),(R Z7481 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3410⟩,⟨⟨Z783,(R Z5037 u106 106),Z783,Z783⟩,⟨(R u93 Z1593 93),(R Z6100 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z7844,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R Z5382 u20 20) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R Z6565 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u72 Z332 72),Z4534,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1352,(R Z5570 u106 106),Z1352,Z1352⟩,⟨Z2156,Z7066,Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z562,Z4968,Z562,Z562⟩,⟨(R Z1465 u124 124),Z5777,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2383 45),Z7542,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3496⟩,⟨⟨Z900,(R Z5228 u106 106),Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6212,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4306 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1157 24),Z5438,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1967,Z6660,Z1967,Z1967⟩,(R u49 Z2895 49)⟩,⟨⟨Z429,Z4572,Z429,Z429⟩,⟨Z1377,Z5620,Z1377,Z1377⟩,⟨(R Z2238 u108 108),(R Z7305 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u44 Z583 44),Z4989,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1501 29),Z5855,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2459 u64 64),Z7692,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3566⟩,⟨⟨Z932,(R Z5270 u106 106),Z932,Z932⟩,⟨(R Z1760 u106 106),(R Z6316 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2602 113),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4054,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R Z5321 u20 20),Z1017,Z1017⟩,⟨(R u44 Z1823 44),Z6396,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z270 u8 8),Z4401,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5489 u106 106),Z1254,Z1254⟩,⟨Z2030,(R (R Z6790 u68 68) u80 80),Z2030,Z2030⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z517,Z4924,Z517,Z517⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7451 u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3352⟩,⟨⟨Z729,Z5016,Z729,Z729⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6048,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),Z7773,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R Z5357 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6516,Z1845,Z1845⟩,(R u120 Z2773 120)⟩,⟨⟨Z314,(R Z4487 u106 106),Z314,Z314⟩,⟨Z1329,Z5537,Z1329,Z1329⟩,⟨Z2083,(R Z6860 u68 68),Z2083,Z2083⟩,(R u60 Z3054 60)⟩,⟨⟨Z546,Z4953,Z546,Z546⟩,⟨Z1444,Z5741,Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R (R Z7488 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5049,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u24 Z1614 24),Z6132,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u49 Z2527 49),Z7849,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z5388 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z6584,Z1936,Z1936⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z352 u103 103),Z4554,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨(R u44 Z2194 44),Z7165,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z567,(R Z4972 u106 106),Z567,Z567⟩,⟨(R u93 Z1484 93),(R Z5796 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z7558,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3505⟩,⟨⟨(R Z907 u20 20),(R Z5239 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6228,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2574,Z3793⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4326,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1174,Z5454,Z1174,Z1174⟩,⟨Z1973,Z6676,Z1973,Z1973⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),(R Z4595 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5641,Z1383,Z1383⟩,⟨(R u44 Z2243 44),Z7330,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4994 u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5968 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7731 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3575⟩,⟨⟨(R Z957 u20 20),(R Z5277 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,(R Z6336 u80 80),Z1765,Z1765⟩,(R u113 Z2612 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5287 u103 103),Z969,Z969⟩,⟨Z1800,(R (R Z6348 u64 64) u80 80),Z1800,Z1800⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z195 1),(R Z4338 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R Z5465 u103 103),Z1193,Z1193⟩,⟨Z1984,Z6692,Z1984,Z1984⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z480 u14 14),(R Z4631 u103 103),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1394,(R Z5664 u103 103),Z1394,Z1394⟩,⟨(R u44 Z2249 44),(R Z7400 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5002,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5992 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),(R Z7740 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1828,Z6420,Z1828,Z1828⟩,Z2734⟩,⟨⟨(R u78 Z282 78),Z4426,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1287 93),Z5510,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6834 u68 68),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z533,(R Z4930 u106 106),Z533,Z533⟩,⟨Z1419,Z5712,Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3366⟩,⟨⟨Z767,Z5024,Z767,Z767⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6072,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z7809,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),(R Z5371 u20 20),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6536,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2787⟩,⟨⟨(R Z321 u8 8),Z4506,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1342,Z5549,Z1342,Z1342⟩,⟨(R u109 Z2122 109),(R Z6943 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z554,(R Z4958 u103 103),Z554,Z554⟩,⟨Z1453,(R (R Z5761 u103 103) u106 106),Z1453,Z1453⟩,⟨(R u109 Z2357 109),Z7517,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6164,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4278 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R Z5403 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,Z6608,Z1948,Z1948⟩,(R u120 Z2880 120)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4564 u106 106),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1362,Z5603,Z1362,Z1362⟩,⟨Z2209,Z7207,Z2209,Z2209⟩,Z3196⟩,⟨⟨(R u44 Z574 44),Z4980,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1490 93),(R (R Z5817 u103 103) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7594,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3545⟩,⟨⟨Z924,(R Z5251 u106 106),Z924,Z924⟩,⟨Z1730,Z6272,Z1730,Z1730⟩,(R u49 Z2579 49),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5305,Z980,Z980⟩,⟨Z1815,Z6368,Z1815,Z1815⟩,(R u120 Z2660 120)⟩,⟨⟨(R u65 Z227 65),Z4351,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5471,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,Z6704,Z1994,Z1994⟩,Z2979⟩,⟨⟨(R u78 Z496 78),(R Z4666 u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1404,Z5670,Z1404,Z1404⟩,⟨(R u44 Z2253 44),(R Z7421 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3325⟩,⟨⟨(R u78 Z715 78),Z5006,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6012 u68 68),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2495 49),Z7760,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4086,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z5341 u20 20),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z1832 44),Z6440,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2755 u56 56)⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4443 u106 106),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1304,Z5515,Z1304,Z1304⟩,⟨(R u72 Z2069 72),(R Z6845 u68 68),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3045⟩,⟨⟨Z537,(R Z4942 u20 20),Z537,Z537⟩,⟨(R u60 Z1426 60),(R (R Z5725 u103 103) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R (R Z7467 u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5031 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z6089,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z7840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5376 u20 20),Z1114,Z1114⟩,⟨(R (R Z1870 u68 68) u108 108),Z6556,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R Z2810 u56 56)⟩,⟨⟨(R u72 Z328 72),Z4519,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1349,(R Z5561 u103 103),Z1349,Z1349⟩,⟨(R u44 Z2147 44),Z6987,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z558,Z4964,Z558,Z558⟩,⟨(R Z1462 u124 124),(R Z5769 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7531,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5217,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6196,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2552 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4288 u20 20) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),Z5433,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1960,Z6624,Z1960,Z1960⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u1 Z408 1),Z4569,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,Z5612,Z1370,Z1370⟩,⟨Z2235,Z7285,Z2235,Z2235⟩,Z3208⟩,⟨⟨Z579,(R Z4984 u106 106),Z579,Z579⟩,⟨(R u93 Z1497 93),(R Z5838 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7630,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3555⟩,⟨⟨Z928,Z5263,Z928,Z928⟩,⟨Z1736,(R Z6292 u64 64),Z1736,Z1736⟩,(R u49 Z2589 49),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,(R Z5316 u20 20),Z985,Z985⟩,⟨(R u44 Z1820 44),Z6384,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u120 Z2673 120)⟩,⟨⟨Z257,Z4378,Z257,Z257⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z5482 u103 103),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z1999,(R Z6766 u68 68),Z1999,Z1999⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R Z509 u106 106),Z4703,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1409,(R Z5687 u106 106),Z1409,Z1409⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7443 u64 64) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3335⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z5013 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6028 u64 64) u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z7767 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z5347 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1836 44),Z6500,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u120 Z2764 120)⟩,⟨⟨(R u78 Z291 78),Z4476,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1321,Z5527,Z1321,Z1321⟩,⟨(R u72 Z2074 72),(R Z6853 u68 68),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z3049 u124 124)⟩,⟨⟨Z543,(R Z4946 u20 20),Z543,Z543⟩,⟨Z1440,(R Z5733 u106 106),Z1440,Z1440⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7484 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3413⟩,⟨⟨Z784,(R Z5040 u106 106),Z784,Z784⟩,⟨(R Z1604 u127 127),(R Z6112 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2524 49),Z7846,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩⟩,⟨⟨⟨Z88,Z4247,Z88,Z88⟩,⟨Z1138,(R (R Z5383 u20 20) u106 106),Z1138,Z1138⟩,⟨(R Z1920 u103 103),(R Z6568 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u72 Z334 72),Z4535,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨Z2161,(R Z7080 u80 80),Z2161,Z2161⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z563,Z4969,Z563,Z563⟩,⟨(R u29 Z1473 29),Z5781,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z7543,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3498⟩,⟨⟨Z901,Z5230,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),Z5441,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6664,Z1969,Z1969⟩,(R Z2916 u61 61)⟩,⟨⟨(R u65 Z434 65),Z4583,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R Z5632 u106 106),Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z7309,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u44 Z584 44),Z4991,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1502 29),(R Z5956 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z7696 u64 64),Z2469,Z2469⟩,Z3568⟩,⟨⟨Z933,Z5271,Z933,Z933⟩,⟨Z1761,(R Z6320 u80 80),Z1761,Z1761⟩,(R u113 Z2603 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z5322 u20 20),Z1019,Z1019⟩,⟨Z1824,(R Z6400 u64 64),Z1824,Z1824⟩,(R u113 Z2708 113)⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4402,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1255 29),(R Z5492 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,(R (R Z6791 u68 68) u80 80),Z2031,Z2031⟩,Z2999⟩,⟨⟨Z518,Z4925,Z518,Z518⟩,⟨Z1413,Z5708,Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3353⟩,⟨⟨Z741,Z5019,Z741,Z741⟩,⟨(R u29 Z1564 29),Z6052,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z7775 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4198,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R Z5358 u20 20),Z1091,Z1091⟩,⟨Z1847,Z6520,Z1847,Z1847⟩,(R u120 Z2774 120)⟩,⟨⟨Z315,Z4492,Z315,Z315⟩,⟨Z1330,(R Z5543 u103 103),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R (R Z6862 u64 64) u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z547,Z4954,Z547,Z547⟩,⟨Z1445,Z5745,Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z7493,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5198 u20 20),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u24 Z1620 24),Z6136,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2528 49),(R Z7850 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4266 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),(R (R Z5392 u20 20) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z6588,Z1937,Z1937⟩,(R u120 Z2872 120)⟩,⟨⟨(R u72 Z383 72),Z4556,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1357,Z5593,Z1357,Z1357⟩,⟨(R u44 Z2197 44),(R Z7169 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u44 Z569 44),Z4973,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),(R Z5797 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7559,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩,⟨⟨Z920,(R Z5240 u106 106),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2575,Z3794⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4327,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1186,(R Z5457 u106 106),Z1186,Z1186⟩,⟨Z1974,Z6680,Z1974,Z1974⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z447 65),Z4603,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,Z5645,Z1384,Z1384⟩,⟨(R u44 Z2244 44),Z7348,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u120 Z3305 120)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4995 u106 106),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5972 u68 68) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),(R Z7732 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3578⟩,⟨⟨(R Z959 u20 20),(R Z5278 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1770,(R Z6340 u80 80),Z1770,Z1770⟩,(R u113 Z2613 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,(R Z5292 u106 106),Z970,Z970⟩,⟨(R Z1812 u103 103),Z6352,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2626⟩,⟨⟨(R u1 Z206 1),(R Z4342 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1195 u88 88),(R Z5466 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,Z6693,Z1987,Z1987⟩,(R u60 Z2959 60)⟩,⟨⟨(R u78 Z486 78),(R Z4643 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,(R Z5665 u106 106),Z1395,Z1395⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7403 u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5003,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5996 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z7742,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z5334 u20 20),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u44 Z1829 44),Z6428,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2742⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4434,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 Z1292 93),Z5511,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6839 u68 68),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z534,Z4931,Z534,Z534⟩,⟨(R u60 Z1420 60),Z5715,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R Z7462 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3368⟩,⟨⟨Z768,Z5027,Z768,Z768⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6080,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z7810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4218,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),(R Z5373 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1867 u68 68),Z6540,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u63 Z2801 63)⟩,⟨⟨(R Z323 u8 8),Z4514,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1344,(R Z5552 u106 106),Z1344,Z1344⟩,⟨(R Z2133 u106 106),(R Z6944 u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z555,(R Z4959 u106 106),Z555,Z555⟩,⟨Z1456,(R Z5762 u103 103),Z1456,Z1456⟩,⟨(R u109 Z2358 109),(R Z7521 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3469⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5213,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),Z6180,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4280 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R Z5410 u20 20),Z1148,Z1148⟩,⟨Z1949,Z6612,Z1949,Z1949⟩,(R u120 Z2883 120)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4566,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1363,Z5606,Z1363,Z1363⟩,⟨Z2229,Z7243,Z2229,Z2229⟩,Z3197⟩,⟨⟨Z576,Z4981,Z576,Z576⟩,⟨(R u93 Z1492 93),(R (R Z5818 u103 103) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z7625,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3546⟩,⟨⟨Z925,Z5253,Z925,Z925⟩,⟨Z1733,Z6276,Z1733,Z1733⟩,(R u49 Z2586 49),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,(R Z5313 u20 20),Z981,Z981⟩,⟨(R Z1817 u103 103),Z6369,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2661 120)⟩,⟨⟨(R u65 Z232 65),Z4362,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R Z5474 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1995,(R Z6708 u64 64),Z1995,Z1995⟩,Z2990⟩,⟨⟨(R u78 Z497 78),(R Z4667 u106 106),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1406,(R Z5672 u103 103),Z1406,Z1406⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z7439 u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3327⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5007,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1535 93),(R Z6016 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z7761,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4095 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z5342 u20 20),Z1042,Z1042⟩,⟨(R u44 Z1833 44),Z6444,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2757 u56 56)⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4451,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R u72 Z2071 72),(R (R Z6847 u64 64) u68 68),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z539,(R Z4943 u20 20),Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5726 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),(R Z7477 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3382⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5034 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z6092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z7841 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1120,(R Z5377 u20 20),Z1120,Z1120⟩,⟨(R u45 Z1873 45),Z6560,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u72 Z329 72),(R Z4527 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1350,(R Z5566 u106 106),Z1350,Z1350⟩,⟨(R u44 Z2150 44),Z7028,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z559,Z4966,Z559,Z559⟩,⟨(R Z1463 u124 124),(R Z5772 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7540,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5225,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4290 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R Z5436 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,(R Z6628 u64 64),Z1962,Z1962⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u1 Z420 1),Z4570,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1374,Z5615,Z1374,Z1374⟩,⟨(R Z2236 u108 108),(R Z7298 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3209⟩,⟨⟨(R u44 Z580 44),Z4985,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5841 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,(R Z7631 u64 64),Z2435,Z2435⟩,Z3563⟩,⟨⟨Z930,Z5268,Z930,Z930⟩,⟨Z1750,(R Z6296 u80 80),Z1750,Z1750⟩,(R u49 Z2590 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,(R Z5317 u20 20),Z986,Z986⟩,⟨Z1821,Z6388,Z1821,Z1821⟩,(R Z2678 u124 124)⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4382,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5483 u103 103),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z2001,(R Z6770 u68 68),Z2001,Z2001⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z512,Z4922,Z512,Z512⟩,⟨Z1410,(R Z5688 u106 106),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7444 u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3339⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5014 u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1555 29),Z6036,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z7768 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z5350 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6504,Z1837,Z1837⟩,(R u120 Z2771 120)⟩,⟨⟨(R u78 Z293 78),(R Z4482 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1322,Z5532,Z1322,Z1322⟩,⟨(R u120 (R u72 Z2075 72) 120),(R (R Z6855 u64 64) u68 68),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z544,(R Z4947 u20 20),Z544,Z544⟩,⟨Z1441,(R Z5736 u106 106),Z1441,Z1441⟩,⟨Z2329,(R Z7486 u80 80),Z2329,Z2329⟩,Z3422⟩,⟨⟨Z787,Z5042,Z787,Z787⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z7847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4254 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R Z5384 u20 20),Z1139,Z1139⟩,⟨Z1924,Z6572,Z1924,Z1924⟩,(R u120 Z2868 120)⟩,⟨⟨Z340,Z4546,Z340,Z340⟩,⟨Z1354,Z5579,Z1354,Z1354⟩,⟨Z2189,Z7087,Z2189,Z2189⟩,Z3158⟩,⟨⟨Z564,Z4970,Z564,Z564⟩,⟨(R u29 Z1477 29),(R (R Z5789 u103 103) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7544,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3500⟩,⟨⟨(R Z904 u20 20),Z5237,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3773⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4318,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1161,Z5444,Z1161,Z1161⟩,⟨Z1971,Z6668,Z1971,Z1971⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5633 u106 106),Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z7312,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u44 Z585 44),Z4992,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1504 29),(R Z5960 u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2475,Z7725,Z2475,Z2475⟩,Z3572⟩,⟨⟨Z934,Z5272,Z934,Z934⟩,⟨(R Z1762 u106 106),(R Z6328 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2604 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1024,(R Z5325 u20 20),Z1024,Z1024⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,(R u113 Z2713 113)⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4403,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1278,Z5494,Z1278,Z1278⟩,⟨Z2032,(R Z6795 u68 68),Z2032,Z2032⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨Z1414,(R Z5709 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R Z7453 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3355⟩,⟨⟨Z747,(R Z5021 u103 103),Z747,Z747⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z7789,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z5363 u20 20),Z1095,Z1095⟩,⟨Z1850,Z6524,Z1850,Z1850⟩,(R u120 Z2775 120)⟩,⟨⟨Z316,Z4493,Z316,Z316⟩,⟨Z1332,(R Z5544 u106 106),Z1332,Z1332⟩,⟨(R u45 Z2089 45),(R Z6876 u68 68),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z548,Z4955,Z548,Z548⟩,⟨Z1447,(R Z5754 u106 106),Z1447,Z1447⟩,⟨(R u45 Z2334 45),Z7512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z5200 u20 20) u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u24 Z1623 24),Z6148,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2529 49),(R Z7852 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4270 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R (R Z5397 u20 20) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6592,Z1943,Z1943⟩,(R u120 Z2874 120)⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R Z4558 u103 103),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R u44 Z2198 44),(R Z7197 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z570,Z4974,Z570,Z570⟩,⟨(R u93 Z1486 93),(R Z5800 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z7564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩,⟨⟨Z921,Z5242,Z921,Z921⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,(R u49 Z2576 49),Z3795⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4330,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1187,Z5458,Z1187,Z1187⟩,⟨Z1976,Z6681,Z1976,Z1976⟩,Z2942⟩,⟨⟨(R Z455 u77 77),Z4615,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1385,Z5653,Z1385,Z1385⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7390,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3306⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4996,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R Z5976 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7733,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3585⟩,⟨⟨(R Z960 u20 20),Z5280,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1787,(R Z6341 u80 80),Z1787,Z1787⟩,(R u113 Z2614 113),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27473 ok27473)
