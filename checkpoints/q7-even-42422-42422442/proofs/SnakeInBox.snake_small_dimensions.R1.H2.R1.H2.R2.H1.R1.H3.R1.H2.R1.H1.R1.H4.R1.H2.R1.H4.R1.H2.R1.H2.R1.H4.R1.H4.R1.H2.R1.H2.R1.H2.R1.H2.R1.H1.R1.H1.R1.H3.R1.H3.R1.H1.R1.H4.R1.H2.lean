import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s23781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783705505100316688) (lf 57349) (lf 57349)) (node (lf 860199) (lf 109956800544840) (lf 860199) (lf 860199)) (node (lf 48933972254741) (lf 8560262118987189125158) (lf 48933972254741) (lf 48933972254741)) (lf 141303352131776)) (node (node (lf 684626317392527492) (lf 900803493995544600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 15838961772) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3211601)) (node (node (lf 79724190736521) (lf 8855446047466539712540) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058221) (lf 78074720927756) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 83568521404440)) (node (node (lf 119309428007063) (lf 963864884029259820) (lf 119309428007063) (lf 119309428007063)) (node (lf 48933166948361) (lf 16510140454) (lf 48933166948361) (lf 48933166948361)) (lf 16175194347) (lf 1008916280780783688))) (node (node (node (lf 1597587) (lf 900799095949033488) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 8855446079352376918102) (lf 3020201997) (lf 3020201997)) (node (lf 135804250415303) (lf 972885277557784644) (lf 135804250415303) (lf 135804250415303)) (lf 3490073)) (node (node (lf 24740957921293) (lf 7379409283991684235292) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573461) (lf 1062940781927301158) (lf 134702322573461) (lf 134702322573461)) (lf 1843421) (lf 3440993)) (node (node (lf 29139004465171) (lf 810734799445983262) (lf 29139004465171) (lf 29139004465171)) (node (lf 140750441922748) (lf 130851414065166) (lf 140750441922748) (lf 140750441922748)) (lf 7449944167) (lf 1080949679992627228)) (node (node (lf 10478020865789331144716) (lf 864786791604420654) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1044953874296258756) (lf 134153572876356) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507192107241) (lf 131948912214083))) (node (node (node (lf 13221601413) (lf 702645109854011416) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 747682759690207244) (lf 7449468943) (lf 7449468943)) (node (lf 48934106603545) (lf 1071986461069115472) (lf 48934106603545) (lf 48934106603545)) (lf 3391797)) (node (node (lf 774704907479523460) (lf 7084333436405832597532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 20804059158) (lf 78074452492296) (lf 20804059158) (lf 20804059158)) (lf 1843297) (lf 3506553)) (node (node (lf 810731505810817156) (lf 1008893184392658974) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681115943859833552900) (lf 9002758786880050085908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7584161865) (lf 94568939356204)) (node (node (lf 105014031999119) (lf 864790089602433076) (lf 105014031999119) (lf 105014031999119)) (node (lf 16040681671) (lf 129756868477016) (lf 16040681671) (lf 16040681671)) (lf 2007157) (lf 8264825971336519286800))) (node (node (node (lf 13355835527) (lf 8855211858086892765208) (lf 13355835527) (lf 13355835527)) (node (lf 532527) (lf 101165002088468) (lf 532527) (lf 532527)) (lf 123709622509721) (lf 3440961)) (node (node (lf 96217938911367) (lf 864776895999770652) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564843) (lf 7969741112153366380552) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 878307490117713936)) (node (node (lf 7895918115861830975622) (lf 7379508371979579588652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14430036103) (lf 91270471270436) (lf 14430036103) (lf 14430036103)) (lf 1941613) (lf 900825483422752832)) (node (node (lf 810742502000967812) (lf 8855446060660679245876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62128917192781) (lf 1107976778804412452) (lf 62128917192781) (lf 62128917192781)) (lf 17248985325) (lf 7379409277394614468624)))) (node (node (node (node (lf 1138821) (lf 7084360451406527102992) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 963880277192114248) (lf 7046733833) (lf 7046733833)) (node (lf 102762089264516544363790356) (lf 107764488208452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 900803498022609030) (lf 83568521478168) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16308920467) (lf 882795697320525860) (lf 16308920467) (lf 16308920467)) (lf 1826971) (lf 3424597)) (node (node (lf 9731948684) (lf 7379472335485979164702) (lf 9731948684) (lf 9731948684)) (node (lf 1548461) (lf 107761535320076) (lf 1548461) (lf 1548461)) (lf 15906709733) (lf 1008913529116033048)) (node (node (lf 119309428007049) (lf 1008900880974118956) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729796874249) (lf 1507408) (lf 57729796874249) (lf 57729796874249)) (lf 16175194287) (lf 5637767235))) (node (node (node (lf 1409359877) (lf 79170474967056) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 738675560167014408) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116164759) (lf 8560262135479863541828) (lf 135804116164759) (lf 135804116164759)) (lf 3473693)) (node (node (lf 86321394720907) (lf 8264852999531353325596) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 107762542051396) (lf 134702591025317) (lf 134702591025317)) (lf 6510338135) (lf 3178861)) (node (node (lf 46732801155093) (lf 7379562407478526738462) (lf 46732801155093) (lf 46732801155093)) (node (lf 581699) (lf 7969741115451901263886) (lf 581699) (lf 581699)) (lf 16040927463) (lf 900806791725080606)) (node (node (lf 85837127663780156267462668) (lf 900815588086579246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1044953874296258696) (lf 118760544075846) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1153054011731837160) (lf 1080987066810892384))) (node (node (node (lf 7231862348606289805445) (lf 7084261376612771282968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 85221547048972) (lf 105015105872015) (lf 105015105872015)) (lf 5973401673) (lf 3359031)) (node (node (lf 87420906365067) (lf 7895990175650529263644) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416614552) (lf 12349145096) (lf 12416614552) (lf 12416614552)) (lf 1585320401457348688) (lf 3416479)) (node (node (lf 2080579607) (lf 1080950779504394270) (lf 2080579607) (lf 2080579607)) (node (lf 1026930679425286276) (lf 891794095449096212) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789388489) (lf 1008900880973979692)) (node (node (lf 999903581552459918) (lf 8855301945472603127860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14966907023) (lf 130857453863016) (lf 14966907023) (lf 14966907023)) (lf 16443547829) (lf 6641530507245635469328))) (node (node (node (lf 7305658333200028598407) (lf 783709903683698712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583834159) (lf 10403102742) (lf 7583834159) (lf 7583834159)) (lf 123159866687640) (lf 3195205)) (node (node (lf 6420178585566483398790) (lf 900805692481929244) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1400987) (lf 972878683709308936) (lf 1400987) (lf 1400987)) (lf 1876131) (lf 89619861962768)) (node (node (lf 963857191810515078) (lf 7379562415175108132908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933166964805) (lf 11006509092) (lf 48933166964805) (lf 48933166964805)) (lf 110016382146554406048989228) (lf 105558753960000)) (node (node (lf 8412526040113556504708) (lf 8265042170506912530496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750363153) (lf 7969876235535350530084) (lf 53331750363153) (lf 53331750363153)) (lf 140753864720572) (lf 8855148803294062952464)))) (node (node (node (node (lf 1138823) (lf 8855247882485865283600) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 8855401035659521736776) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400518164) (lf 118759604551760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178761)) (node (node (lf 9597722763) (lf 1008889885857841176) (lf 9597722763) (lf 9597722763)) (node (lf 11363464594523139899412) (lf 1071946881670430756) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 999920077649821850) (lf 3490135)) (node (node (lf 10134659219) (lf 7084333437505344225310) (lf 10134659219) (lf 10134659219)) (node (lf 12819226783) (lf 16509927436) (lf 12819226783) (lf 12819226783)) (lf 16443613413) (lf 878296495806578716)) (node (node (lf 972878684850651272) (lf 7084360467899201519662) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 110514274869385) (lf 16376070260) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 123151745384515))) (node (node (node (lf 4630683653) (lf 1008885487811330064) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 85221278613512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061571222) (lf 140753998741572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408159)) (node (node (lf 95117487743109) (lf 7084324429206577840156) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759972) (lf 135253084823620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054815) (lf 3342701)) (node (node (lf 99516071190675) (lf 8265006123018195828766) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630403) (lf 8559964871516177481748) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 107212987596830)) (node (node (lf 990878240020267148) (lf 1008901980485681198) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663115) (lf 14496235600) (lf 1663115) (lf 1663115)) (lf 140753663541480) (lf 5829855753602429288464))) (node (node (node (lf 4764852231) (lf 8264852997332330070040) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1098963530625744908) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332287332377) (lf 3522871)) (node (node (lf 96216999387271) (lf 7379508363183486566428) (lf 96216999387271) (lf 96216999387271)) (node (lf 499739) (lf 118756383326216) (lf 499739) (lf 499739)) (lf 141302345474265) (lf 3441023)) (node (node (lf 87421443301523) (lf 7084333445201925619756) (lf 87421443301523) (lf 87421443301523)) (node (lf 12027736550504451858498) (lf 1153049057888632852) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 131957033582792) (lf 107214061273134)) (node (node (lf 1368227) (lf 8855337974269622157364) (lf 1368227) (lf 1368227)) (node (lf 122059348295822) (lf 16510713964) (lf 122059348295822) (lf 122059348295822)) (lf 16577872086) (lf 702640712344371216))) (node (node (node (lf 79791760533807327459983364) (lf 8264952076524132401176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 925741) (lf 11007123492) (lf 925741) (lf 925741)) (lf 761939) (lf 3162439)) (node (node (lf 44531361898509) (lf 85767544733724) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575901) (lf 8560172030501967134728) (lf 4362575901) (lf 4362575901)) (lf 1892515) (lf 107212048072720)) (node (node (lf 48929945329673) (lf 8265006130714777223212) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 134151425392676) (lf 57729796874311) (lf 57729796874311)) (lf 16175177957) (lf 1008913531800387648)) (node (node (lf 126455515504802) (lf 1008911876090331200) (lf 126455515504802) (lf 126455515504802)) (node (lf 12396716473473078722576) (lf 8560262117887677497380) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3129454) (lf 7379472327789397770256)))) (node (node (node (node (lf 1204363) (lf 7896071233846752313360) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 1080987063388209228) (lf 15772016811) (lf 15772016811)) (node (lf 12617996333166656897046) (lf 135254427238488) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3244303)) (node (node (lf 13624270987) (lf 6346391615862070296604) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 891803996086911014) (lf 101716973740197) (lf 101716973740197)) (lf 6510321693) (lf 3490139)) (node (node (lf 14161207443) (lf 7895990176750040891422) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 90169483231246) (lf 141300197744825) (lf 141300197744825)) (lf 16443547813) (lf 107212853313564)) (node (node (lf 1302683) (lf 8264952088618760306734) (lf 1302683) (lf 1302683)) (node (lf 128107668906181) (lf 13153992772) (lf 128107668906181) (lf 128107668906181)) (lf 7584211025) (lf 117653516222531))) (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 140747891343368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777753) (lf 1062977062656868432) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 702640716170477700) (lf 7895981168451274506268) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002857885867424645268) (lf 16510050384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101321375) (lf 3252619)) (node (node (lf 99516071190661) (lf 7896107270340352737310) (lf 99516071190661) (lf 99516071190661)) (node (lf 46734412161093) (lf 107762072190996) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 1080971123556745246)) (node (node (lf 1302559) (lf 1080959575597416494) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 16375513168) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515) (lf 7084234350616960499728))) (node (node (node (lf 11208302727) (lf 7379472332187444281368) (lf 11208302727) (lf 11208302727)) (node (lf 385069) (lf 1044920335231418382) (lf 385069) (lf 385069)) (lf 53332287234073) (lf 3506491)) (node (node (lf 11745239183) (lf 8264952078723155656732) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 828752500516749320) (lf 1548467) (lf 1548467)) (lf 140752589668568) (lf 878288798419763216)) (node (node (lf 118207768879239) (lf 7895990184446622285868) (lf 118207768879239) (lf 118207768879239)) (node (lf 15503794375) (lf 16510009366) (lf 15503794375) (lf 15503794375)) (lf 15906726059) (lf 1080971124630487086)) (node (node (lf 3557138469) (lf 963869282075836468) (lf 3557138469) (lf 3557138469)) (node (lf 1071978770662473870) (lf 16510779508) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 25233883240) (lf 6346391609265000529936))) (node (node (node (lf 84122371432581) (lf 864774696976515096) (lf 84122371432581) (lf 84122371432581)) (node (lf 532497) (lf 13288824902) (lf 532497) (lf 532497)) (lf 680011) (lf 3391821)) (node (node (lf 1140957193) (lf 1008892084881096732) (lf 1140957193) (lf 1140957193)) (node (lf 12953559221) (lf 140746615816200) (lf 12953559221) (lf 12953559221)) (lf 1990819) (lf 1080971122617221136)) (node (node (lf 84122774184073) (lf 7896107278036934131756) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933703852101) (lf 11140726822) (lf 48933703852101) (lf 48933703852101)) (lf 1080994218402152620) (lf 109964249628744)) (node (node (lf 319525) (lf 1080969471202066496) (lf 319525) (lf 319525)) (node (lf 14430134419) (lf 1044936279760633894) (lf 14430134419) (lf 14430134419)) (lf 17248952545) (lf 8855211853688846254096))))) (node (node (node (node (node (lf 90117) (lf 783705505637187600) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 963880277192048712) (lf 7046750217) (lf 7046750217)) (node (lf 64327403610133) (lf 8781623047872106397734) (lf 64327403610133) (lf 64327403610133)) (lf 3195139)) (node (node (lf 7379382255801213173892) (lf 7896107267041817853976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 434227) (lf 15973179502) (lf 434227) (lf 434227)) (lf 1810587) (lf 3244369)) (node (node (lf 79724123619464) (lf 6420241643651337650206) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685058205) (lf 81373255860236) (lf 12685058205) (lf 12685058205)) (lf 7315693605) (lf 107212584943640)) (node (node (lf 101715094446217) (lf 1008900880974053420) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259970569) (lf 17181229094) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799) (lf 1080973869248479299))) (node (node (node (lf 7158066364012550996100) (lf 7896107262643771342864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 698134917183275016) (lf 7315234853) (lf 7315234853)) (node (lf 119311441649815) (lf 1044942872669454404) (lf 119311441649815) (lf 119311441649815)) (lf 3375389)) (node (node (lf 42333143965709) (lf 711654508132024348) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447589) (lf 127555698122856) (lf 103916265447589) (lf 103916265447589)) (lf 15101304989) (lf 3490145)) (node (node (lf 46731190509587) (lf 810734799982854174) (lf 46731190509587) (lf 46731190509587)) (node (lf 140750441922744) (lf 16509943822) (lf 140750441922744) (lf 140750441922744)) (lf 7047274567) (lf 1080971123422527516)) (node (node (lf 10478164980977407000588) (lf 7896071250339426730030) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 972888033719779464) (lf 16510386244) (lf 972888033719779464) (lf 972888033719779464)) (lf 141303419363565) (lf 1008923970718318659))) (node (node (node (lf 11074183301) (lf 8264843990133075312664) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 101165472776204) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348809) (lf 1153049062452035672) (lf 53332287348809) (lf 53332287348809)) (lf 3424565)) (node (node (lf 1171471) (lf 7379481341585722294300) (lf 1171471) (lf 1171471)) (node (lf 106115288703129) (lf 5534689829625983565832) (lf 106115288703129) (lf 106115288703129)) (lf 53332555800657) (lf 3539321)) (node (node (lf 810733704834072708) (lf 1080950779504328734) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907571875973) (lf 7305793440084505690132) (lf 125907571875973) (lf 125907571875973)) (lf 925801) (lf 94563100811308)) (node (node (lf 855771350710796430) (lf 864790090139303988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729743) (lf 16510550104) (lf 13624729743) (lf 13624729743)) (lf 7852433461) (lf 8855121781696298680336))) (node (node (node (lf 11208417415) (lf 7084333434206809341976) (lf 11208417415) (lf 11208417415)) (node (lf 385041) (lf 85222083919892) (lf 385041) (lf 385041)) (lf 119311441666201) (lf 3506497)) (node (node (lf 10671480967) (lf 7896071240443822080028) (lf 10671480967) (lf 10671480967)) (node (lf 1564827) (lf 1107976776925364232) (lf 1564827) (lf 1564827)) (lf 1925349) (lf 900809545336029200)) (node (node (lf 963857191877664914) (lf 810742496027377708) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8486466154191170060422) (lf 12349374500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722466349) (lf 900827140743299136)) (node (node (lf 1026919682631049378) (lf 900825483691229248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53331750395921) (lf 1044936279626416164) (lf 53331750395921) (lf 53331750395921)) (lf 17248985309) (lf 711647911062257680)))) (node (node (node (node (lf 1204357) (lf 810727102864588816) (lf 1204357) (lf 1204357)) (node (lf 860169) (lf 1008916274136907848) (lf 860169) (lf 860169)) (node (lf 102762974726248130400632852) (lf 972885284000301124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 900803498022609028) (lf 1008889885857775640) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1089970077883973778) (lf 891802896575283236) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1728715) (lf 3490133)) (node (node (lf 9731948680) (lf 774706002426953758) (lf 9731948680) (lf 9731948680)) (node (lf 1548445) (lf 9395896332) (lf 1548445) (lf 1548445)) (lf 16443580645) (lf 1080971123154092056)) (node (node (lf 828746454143238280) (lf 1080958476085788716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333745161) (lf 14497022040) (lf 57730333745161) (lf 57730333745161)) (lf 16040943791) (lf 13086916684))) (node (node (node (lf 4630585349) (lf 1008885487811264528) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 747682759421771784) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804116066455) (lf 1153040265016705092) (lf 135804116066455) (lf 135804116066455)) (lf 3490077)) (node (node (lf 95117487743115) (lf 8855148809891132719132) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 1044942876092203076) (lf 134702591025301) (lf 134702591025301)) (lf 794719) (lf 3195245)) (node (node (lf 29139004465157) (lf 864777994974527518) (lf 29139004465157) (lf 29139004465157)) (node (lf 614467) (lf 140749837549582) (lf 614467) (lf 614467)) (lf 16577798375) (lf 900827138461597726)) (node (node (lf 103914386137229) (lf 900815588623450158) (lf 103914386137229) (lf 103914386137229)) (node (lf 1044953874296242312) (lf 127556637229126) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1153054011731837160) (lf 1080987063388209219))) (node (node (node (lf 1543577607) (lf 7379409281792660979736) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 972862741059141644) (lf 131404458746023) (lf 131404458746023)) (lf 5973401625) (lf 3408183)) (node (node (lf 96216999387275) (lf 8264925057125391384604) (lf 96216999387275) (lf 96216999387275)) (node (lf 12886417560) (lf 107761266884616) (lf 12886417560) (lf 12886417560)) (lf 1585320401457315920) (lf 3359103)) (node (node (lf 47830836387863) (lf 8265105202209998159902) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026930679425286276) (lf 8560181044298291658772) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1080992019110461640) (lf 1080958476085649452)) (node (node (lf 8191210140077751713934) (lf 900818886621462580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16040648847) (lf 16510681192) (lf 16040648847) (lf 16040648847)) (lf 134706416615604) (lf 7084252365015470014480))) (node (node (node (lf 1122313) (lf 7895990173451506008088) (lf 1122313) (lf 1122313)) (node (lf 7583686673) (lf 738675561106538518) (lf 7583686673) (lf 7583686673)) (lf 119311374549144) (lf 3227973)) (node (node (lf 1187857) (lf 900805693018800156) (lf 1187857) (lf 1187857)) (node (lf 855787295240175770) (lf 1044936277747367944) (lf 855787295240175770) (lf 855787295240175770)) (lf 1925351) (lf 79169938022416)) (node (node (lf 1253401) (lf 864785691555921964) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 118758262374436) (lf 57729259987013) (lf 57729259987013)) (lf 16175177963) (lf 107215269298240)) (node (node (lf 1368103) (lf 8855337980866691924032) (lf 1368103) (lf 1368103)) (node (lf 62127843385361) (lf 8560172045895129923620) (lf 62127843385361) (lf 62127843385361)) (lf 140753327849660) (lf 6420241635954756255760)))) (node (node (node (node (lf 1204359) (lf 7379562399781945344016) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 123151745450060) (lf 11611234443) (lf 11611234443)) (node (lf 1761367) (lf 127555697705040) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 11476770955) (lf 1080947480969510936) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764785700) (lf 140748495478820) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1810525) (lf 3359067)) (node (node (lf 12013707411) (lf 7379481342685233922078) (lf 12013707411) (lf 12013707411)) (node (lf 105565935485086) (lf 17181016076) (lf 105565935485086) (lf 105565935485086)) (lf 15906676933) (lf 783712101566103580)) (node (node (lf 237595) (lf 7379508373079091216430) (lf 237595) (lf 237595)) (node (lf 128107668906183) (lf 2015416) (lf 128107668906183) (lf 128107668906183)) (lf 7584211053) (lf 123158389325900))) (node (node (node (lf 4630814725) (lf 1080943082922999824) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 972862740790706184) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 1062958370958999622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440927)) (node (node (lf 95118293082253) (lf 7379472334386467536924) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759956) (lf 1044943975603830854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778271) (lf 3162479)) (node (node (lf 99516339626131) (lf 8855301933377975222302) (lf 99516339626131) (lf 99516339626131)) (node (lf 1663171) (lf 90169885884436) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 1008893184392585246)) (node (node (lf 990895282651873428) (lf 1080959575597350958) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928820162629) (lf 15570108496) (lf 59928820162629) (lf 59928820162629)) (lf 140753663525096) (lf 6346364587667236257808))) (node (node (node (lf 4765048839) (lf 8855148807692109463576) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 10403037198) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5973385289) (lf 3359035)) (node (node (lf 9731956871) (lf 810733699934355484) (lf 9731956871) (lf 9731956871)) (node (lf 417835) (lf 127552476479496) (lf 417835) (lf 417835)) (lf 123709958095064) (lf 3506559)) (node (node (lf 118207768879251) (lf 7379481350381815316524) (lf 118207768879251) (lf 118207768879251)) (node (lf 12027664485213765386246) (lf 90170020102166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 131957033566408) (lf 963877534318641198)) (node (node (lf 1400995) (lf 98961684267060) (lf 1400995) (lf 1400995)) (node (lf 130855441318030) (lf 17181802604) (lf 130855441318030) (lf 130855441318030)) (lf 135805928259798) (lf 7895909104260166680592))) (node (node (node (lf 84122371432583) (lf 8855247886883911794712) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362444817) (lf 11141341222) (lf 4362444817) (lf 4362444817)) (lf 778323) (lf 3211591)) (node (node (lf 1140973577) (lf 1008892084881031196) (lf 1140973577) (lf 1140973577)) (node (lf 4094074925) (lf 1153029265873731592) (lf 4094074925) (lf 4094074925)) (lf 1990891) (lf 963877532305375248)) (node (node (lf 1261056275853262868) (lf 8855301941074556616748) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 44535120453641) (lf 16510124068) (lf 44535120453641) (lf 44535120453641)) (lf 132507057823917) (lf 1080969471201927232)) (node (node (lf 1035923583015338118) (lf 1080969471202000960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 1108004266595516452) (lf 5839167571) (lf 5839167571)) (lf 3129438) (lf 774698305845559312)))) (node (node (node (node (lf 1335435) (lf 8265006115321614434320) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1008923970718318676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12617996333166656798742) (lf 140751985377368) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3375385)) (node (node (lf 7453250302387237781643) (lf 6420178592157042720796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 91269867634726) (lf 101716973740181) (lf 101716973740181)) (lf 6241820749) (lf 3318163)) (node (node (lf 14161436819) (lf 8264925058224903012382) (lf 14161436819) (lf 14161436819)) (node (lf 106115624304824) (lf 91268994875406) (lf 106115624304824) (lf 106115624304824)) (lf 15369543845) (lf 85767544659996)) (node (node (lf 1269907) (lf 8855247898978539700270) (lf 1269907) (lf 1269907)) (node (lf 119310502109321) (lf 118760409858116) (lf 119310502109321) (lf 119310502109321)) (lf 7584194665) (lf 117660831105108))) (node (node (node (lf 13221568645) (lf 6420169582758764707864) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 698139315498287116) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 1071984262045827152) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 774698310208405636) (lf 8264916049926136627228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 170427658059798) (lf 1044953871208480856) (lf 170427658059798) (lf 170427658059798)) (lf 1827031) (lf 3408249)) (node (node (lf 99516339626117) (lf 8265042151815214858270) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926090784102505085681668) (lf 9932767252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15503777959) (lf 783720897659125804)) (node (node (lf 10551960965571011592206) (lf 8265105211006091182126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344237589254090412032012) (lf 2015312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243) (lf 7379382255796850196496))) (node (node (node (lf 13355786375) (lf 774702703892070424) (lf 13355786375) (lf 13355786375)) (node (lf 4362461229) (lf 10403086356) (lf 4362461229) (lf 4362461229)) (lf 6510288921) (lf 3522875)) (node (node (lf 96217938911371) (lf 8855247889082935050268) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 7969732104954111623176) (lf 1548459) (lf 1548459)) (lf 140752589652184) (lf 878296495001272336)) (node (node (lf 118208171532435) (lf 8264925065921484406828) (lf 118208171532435) (lf 118208171532435)) (node (lf 13490512007) (lf 140747555340310) (lf 13490512007) (lf 13490512007)) (lf 16040943819) (lf 1008905279020490804)) (node (node (lf 88255274414894044026257412) (lf 1008905279020630068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750395977) (lf 2097398) (lf 53331750395977) (lf 53331750395977)) (lf 25233883224) (lf 6420178585559972954128))) (node (node (node (lf 110510650499205) (lf 8265006119719660945432) (lf 110510650499205) (lf 110510650499205)) (node (lf 925761) (lf 1269840) (lf 925761) (lf 925761)) (lf 12765570287955020955674) (lf 3440973)) (node (node (lf 44531361882121) (lf 1080949679992766492) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559213) (lf 8560262102494514708488) (lf 12953559213) (lf 12953559213)) (lf 8929278100447367282850) (lf 878288798956634136)) (node (node (lf 101715094462613) (lf 8265042159511796252716) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729796874309) (lf 118758396592166) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 109956800512067)) (node (node (lf 2617548809) (lf 8265105220901695832128) (lf 2617548809) (lf 2617548809)) (node (lf 16309182611) (lf 135252279607334) (lf 16309182611) (lf 16309182611)) (lf 17248952513) (lf 6641611572038928285712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264925050528321617936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303113) (lf 1008916274136842312) (lf 303113) (lf 303113)) (node (lf 64327135043605) (lf 1108013062822887462) (lf 64327135043605) (lf 64327135043605)) (lf 3219847)) (node (node (lf 900799099506311300) (lf 8265042148516679974936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 2015387) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3375445)) (node (node (lf 79724123619464) (lf 6641602572536254922782) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548469) (lf 90169349013516) (lf 1548469) (lf 1548469)) (lf 7852564549) (lf 963877532842246168)) (node (node (lf 119307280490633) (lf 1080958476085723180) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333810761) (lf 13154844740) (lf 57730333810761) (lf 57730333810761)) (lf 16175194343) (lf 1080973874818842696))) (node (node (node (lf 1089541) (lf 8265042144118633463824) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 698139315229851656) (lf 7315234829) (lf 7315234829)) (node (lf 135804250415255) (lf 1062957271447371844) (lf 135804250415255) (lf 135804250415255)) (lf 3391773)) (node (node (lf 42334217707533) (lf 711654508668895260) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916265447573) (lf 130854233006190) (lf 103916265447573) (lf 103916265447573)) (lf 1810589) (lf 3514795)) (node (node (lf 29139004497941) (lf 8264952079822667284510) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750441906360) (lf 17181032462) (lf 140750441906360) (lf 140750441906360)) (lf 7449927751) (lf 774706001822973982)) (node (node (lf 10478164998020038606868) (lf 8265006131814288850990) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1044945627757707400) (lf 17181474884) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 141303419363561) (lf 1008923977362178134))) (node (node (node (lf 13221666949) (lf 8855139800492854706200) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 882790748511567884) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288983) (lf 140753998905432) (lf 6510288983) (lf 6510288983)) (lf 3506485)) (node (node (lf 25840603766799) (lf 783712102170083356) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886417588) (lf 90169080578056) (lf 12886417588) (lf 12886417588)) (lf 12986944728738600517712) (lf 3187075)) (node (node (lf 810733705035423876) (lf 963857187447930910) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 125357748953282) (lf 882786896194338836) (lf 125357748953282) (lf 125357748953282)) (lf 860233) (lf 107213927055404)) (node (node (lf 999886538786652302) (lf 7896071253637961613364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16040681615) (lf 17181638744) (lf 16040681615) (lf 16040681615)) (lf 13724904574675183108148) (lf 5829873768000938803216))) (node (node (node (lf 13355901063) (lf 7379481339386699038744) (lf 13355901063) (lf 13355901063)) (node (lf 925743) (lf 972862741596012564) (lf 925743) (lf 925743)) (lf 123709622395033) (lf 3522881)) (node (node (lf 11745222791) (lf 8265006121918684200988) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 882806691161735176) (lf 1466539) (lf 1466539)) (lf 1990885) (lf 900799095143686160)) (node (node (lf 963853893275631750) (lf 810742496564248620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 13429734148749317144652) (lf 105558217089088)) (node (node (lf 1026915284114751620) (lf 900825484228100160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843418129) (lf 135252279590948) (lf 62127843418129) (lf 62127843418129)) (lf 17248919773) (lf 711647911599128592)))) (node (node (node (node (lf 1335429) (lf 810727103401459728) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1080973869248577608) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 1044942878038360132) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3514795)) (node (node (lf 1138699) (lf 1080947480969445400) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1044925283906158628) (lf 1482805) (lf 1482805)) (lf 1728667) (lf 3539285)) (node (node (lf 9731932296) (lf 774706002963824670) (lf 9731932296) (lf 9731932296)) (node (lf 12953575599) (lf 118756651761676) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 711654507528044572)) (node (node (lf 972861642219094152) (lf 8265105209906579554348) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135754527527676485861384) (lf 15570763880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911023) (lf 117653516156995))) (node (node (node (lf 2483134469) (lf 1080943082922934288) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 101165472743432) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571270) (lf 8781695121958818873412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522845)) (node (node (lf 95118293049483) (lf 6420241642551826022428) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 1062957274601717828) (lf 134702322458773) (lf 134702322458773)) (lf 6510338079) (lf 3244397)) (node (node (lf 46732801187861) (lf 864777995511398430) (lf 46732801187861) (lf 46732801187861)) (node (lf 680003) (lf 6124994653782087483412) (lf 680003) (lf 680003)) (lf 15638257863) (lf 107212987531294)) (node (node (lf 121506572181645) (lf 8265042160611307880494) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 16510402630) (lf 1663051) (lf 1663051)) (lf 132507124990184) (lf 1080987068958376032))) (node (node (node (lf 4764803079) (lf 711652309108768792) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 1044920335097200652) (lf 131403384938639) (lf 131403384938639)) (lf 53332287332425) (lf 3424567)) (node (node (lf 9731956875) (lf 8855220867485170778140) (lf 9731956875) (lf 9731956875)) (node (lf 105565532881048) (lf 108860778528776) (lf 105565532881048) (lf 105565532881048)) (lf 1585320401323098192) (lf 3383707)) (node (node (lf 5838675991) (lf 8855446048566051340318) (lf 5838675991) (lf 5838675991)) (node (lf 125357547602052) (lf 1044916484390387732) (lf 125357547602052) (lf 125357547602052)) (lf 131957033582820) (lf 1080971124496269356)) (node (node (lf 303139) (lf 900818887158333492) (lf 303139) (lf 303139)) (node (lf 16040845455) (lf 17181769832) (lf 16040845455) (lf 16040845455)) (lf 135805928259798) (lf 7379400270195359711248))) (node (node (node (lf 1677860873) (lf 8264925054926368129048) (lf 1677860873) (lf 1677860873)) (node (lf 532525) (lf 747682760361295894) (lf 532525) (lf 532525)) (lf 123159866572952) (lf 3293509)) (node (node (lf 9346855575561) (lf 8265042150715703230492) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362575925) (lf 882780299124572168) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 107212048007184)) (node (node (lf 13745439023113) (lf 864785692092792876) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 127554355527716) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 963875879145463872)) (node (node (lf 385063) (lf 105558754033728) (lf 385063) (lf 385063)) (node (lf 62128917192721) (lf 7969885242734605287460) (lf 62128917192721) (lf 62128917192721)) (lf 134156258083004) (lf 6641602564839673528336)))) (node (node (node (node (lf 1335431) (lf 864770298393133072) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 131948912214092) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 1044953873154637912) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 13624254603) (lf 8265105198911463276568) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785684) (lf 101166211096614) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6510321749) (lf 3391835)) (node (node (lf 14161191059) (lf 783713201681711134) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1044912086343876620) (lf 1581121) (lf 1581121)) (lf 15906676901) (lf 878297595318222876)) (node (node (lf 253979) (lf 810743595539005486) (lf 253979) (lf 253979)) (node (lf 119310502125705) (lf 2097336) (lf 119310502125705) (lf 119310502125705)) (lf 62129856913489) (lf 131948912148547))) (node (node (node (lf 9463472261) (lf 8855446040869469945872) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 1044920334828765192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061472918) (lf 1044953867785797712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490079)) (node (node (lf 95118293049477) (lf 774704902915325980) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 127553751547984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101321431) (lf 3482023)) (node (node (lf 86321931657349) (lf 900806791993557022) (lf 86321931657349) (lf 86321931657349)) (node (lf 1728707) (lf 91269397528596) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 1008913529518686238)) (node (node (lf 990895282651873420) (lf 963865983540953134) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535388872717) (lf 15838576720) (lf 44535388872717) (lf 44535388872717)) (lf 16577896691) (lf 6420151563962208682000))) (node (node (node (lf 9597689991) (lf 6420241640352802766872) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 882790748645785614) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 5973385241) (lf 3391803)) (node (node (lf 96217938927759) (lf 810733700471226396) (lf 96217938927759) (lf 96217938927759)) (node (lf 1414163271698956314) (lf 16509894664) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1153045214564942040) (lf 3539327)) (node (node (lf 87421443301511) (lf 783720898263105580) (lf 87421443301511) (lf 87421443301511)) (node (lf 12027736542807803314182) (lf 12349259798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976939) (lf 1008901980485607470)) (node (node (lf 1466531) (lf 1008905279020564532) (lf 1466531) (lf 1466531)) (node (lf 130856783528078) (lf 16510730350) (lf 130856783528078) (lf 130856783528078)) (lf 16577773782) (lf 8264843985735028801552))) (node (node (node (lf 110510650499207) (lf 7379562404179991855128) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583834157) (lf 1507483) (lf 7583834157) (lf 7583834157)) (lf 778315) (lf 3227975)) (node (node (lf 44531361898505) (lf 1080949679992700956) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094074909) (lf 972852292208951304) (lf 4094074909) (lf 4094074909)) (lf 1925315) (lf 1008885487811190800)) (node (node (lf 10330573011789929414664) (lf 900814488574951468) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57730333745223) (lf 17181212708) (lf 57730333745223) (lf 57730333745223)) (lf 16175177901) (lf 109956263641123)) (node (node (lf 126455045701766) (lf 963875879145603136) (lf 126455045701766) (lf 126455045701766)) (node (lf 7718232147) (lf 8781695104366632828964) (lf 7718232147) (lf 7718232147)) (lf 25636487262) (lf 774698306382430224)))) (node (node (node (node (lf 1597579) (lf 8855301925681393827856) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1080981565829988436) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 135255500980328) (lf 119311441748167) (lf 119311441748167)) (lf 3408153)) (node (node (lf 1155085) (lf 6641539521041959993372) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 972868789379727398) (lf 134702591025331) (lf 134702591025331)) (lf 6241820701) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 7084360459103108497438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231151800) (lf 12349194254) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9003074085041038983332) (lf 1008892084880957468)) (node (node (lf 1269899) (lf 7379562416274619760686) (lf 1269899) (lf 1269899)) (node (lf 128106595131529) (lf 127556503011396) (lf 128106595131529) (lf 128106595131529)) (lf 7584194641) (lf 123151745450051))) (node (node (node (lf 10000375941) (lf 7084252369413516525592) (lf 10000375941) (lf 10000375941)) (node (lf 3154436111) (lf 10403020812) (lf 3154436111) (lf 3154436111)) (node (lf 48934106603593) (lf 135255500324944) (lf 48934106603593) (lf 48934106603593)) (lf 3326245)) (node (node (lf 774704907479523466) (lf 8855211860285916020764) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 20804157478) (lf 1071984265065775208) (lf 20804157478) (lf 20804157478)) (lf 14967038111) (lf 3424633)) (node (node (lf 702645114753925252) (lf 8855337962174994251806) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 97926681079912863791333380) (lf 134150351650836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266164902) (lf 878297596391964716)) (node (node (lf 1288081172555055126) (lf 8855446057362144362542) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 100344827939109294114947084) (lf 2097232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16309182643) (lf 684626313297985552))) (node (node (node (lf 10134610055) (lf 774702704428941336) (lf 10134610055) (lf 10134610055)) (node (lf 3154485265) (lf 738675560972320788) (lf 3154485265) (lf 3154485265)) (lf 5973286937) (lf 3375425)) (node (node (lf 10671480971) (lf 7379562406379015110684) (lf 10671480971) (lf 10671480971)) (node (lf 1548443) (lf 1107975677413720072) (lf 1548443) (lf 1548443)) (lf 843877) (lf 783705504496336912)) (node (node (lf 118208171532423) (lf 8855220876281263800364) (lf 118208171532423) (lf 118208171532423)) (node (lf 118210990497927) (lf 1108004265655992342) (lf 118210990497927) (lf 118210990497927)) (lf 16040943787) (lf 1008913530995081268)) (node (node (lf 99517413499013) (lf 1080962874132299828) (lf 99517413499013) (lf 99517413499013)) (node (lf 62127843418185) (lf 828753601907441700) (lf 62127843418185) (lf 62127843418185)) (lf 25233784920) (lf 6641539514444890226704))) (node (node (node (lf 110511187370117) (lf 8855301930079440338968) (lf 110511187370117) (lf 110511187370117)) (node (lf 925713) (lf 14496784472) (lf 925713) (lf 925713)) (lf 1827037) (lf 3457357)) (node (node (lf 5435957261) (lf 8265105201110486532124) (lf 5435957261) (lf 5435957261)) (node (lf 12953559197) (lf 1153040260990173192) (lf 12953559197) (lf 12953559197)) (lf 7852597349) (lf 878296495538143256)) (node (node (lf 101715094462601) (lf 8855337969871575646252) (lf 101715094462601) (lf 101715094462601)) (node (lf 44535120437257) (lf 127554489745446) (lf 44535120437257) (lf 44535120437257)) (lf 7584210991) (lf 109964249694280)) (node (node (lf 7046750245) (lf 8855401031261475225664) (lf 7046750245) (lf 7046750245)) (node (lf 1089988771729391762) (lf 140749837746214) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248821441) (lf 7084333429808762830864))))) (node (node (node (node (node (lf 1106053) (lf 8855220860888101011472) (lf 1106053) (lf 1106053)) (node (lf 860197) (lf 1080973869248512072) (lf 860197) (lf 860197)) (node (lf 102762974726248130400632900) (lf 891820490707484740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227907)) (node (node (lf 900803497552822404) (lf 8855337958876459368472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308936883) (lf 747687708499165220) (lf 16308936883) (lf 16308936883)) (lf 1827019) (lf 3391829)) (node (node (lf 79724123619464) (lf 7084324430306089467934) (lf 79724123619464) (lf 79724123619464)) (node (lf 12684992669) (lf 12349177868) (lf 12684992669) (lf 12684992669)) (lf 6778560549) (lf 1008889885857701912)) (node (node (lf 119309428007061) (lf 963864884029325356) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933703852041) (lf 13289062470) (lf 48933703852041) (lf 48933703852041)) (lf 132507192058031) (lf 10939433036))) (node (node (node (lf 872488965) (lf 8855337954478412857360) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 10402988040) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804116164807) (lf 140750642348100) (lf 135804116164807) (lf 135804116164807)) (lf 3440925)) (node (node (lf 42334217805837) (lf 7895918118056491204636) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 891820488761327684) (lf 101716973625493) (lf 101716973625493)) (lf 1826911) (lf 3539297)) (node (node (lf 46731190542357) (lf 8855247890182446678046) (lf 46731190542357) (lf 46731190542357)) (node (lf 565315) (lf 747675608838094862) (lf 565315) (lf 565315)) (lf 6912794663) (lf 878297595452440606)) (node (node (lf 10478164998020038606860) (lf 8855301942174068244526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8560262138234951729288) (lf 13288210502) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347177) (lf 1080981571400237142))) (node (node (node (lf 13221798021) (lf 6346391613663047041048) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 891797947766325260) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348761) (lf 8781713156148537688168) (lf 53332287348761) (lf 53332287348761)) (lf 3522869)) (node (node (lf 9961448974183116652550) (lf 783712102706954268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105565532881048) (lf 91268592222216) (lf 105565532881048) (lf 105565532881048)) (lf 1585320401457348696) (lf 3219847)) (node (node (lf 1237015) (lf 1008893184392724510) (lf 1237015) (lf 1237015)) (node (lf 109964384813188) (lf 8560172037099036901396) (lf 109964384813188) (lf 109964384813188)) (lf 132506789404873) (lf 94563637493795)) (node (node (lf 999903581552459926) (lf 8265006135112823734324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16040845511) (lf 129757942218856) (lf 16040845511) (lf 16040845511)) (lf 16443662517) (lf 6346382602065745772560))) (node (node (node (lf 13356032135) (lf 783709903146827800) (lf 13356032135) (lf 13356032135)) (node (lf 4362461201) (lf 1044920335634071572) (lf 4362461201) (lf 4362461201)) (lf 123159866687688) (lf 3547567)) (node (node (lf 11745353871) (lf 8855301932278463594524) (lf 11745353871) (lf 11745353871)) (node (lf 1466523) (lf 891813890416492552) (lf 1466523) (lf 1466523)) (lf 1876163) (lf 900827137522073616)) (node (node (lf 963857191877664902) (lf 8264952087519248678956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 44535120453701) (lf 108862657576996) (lf 44535120453701) (lf 44535120453701)) (lf 13429734148749317144620) (lf 107215269232704)) (node (node (lf 1026919682161262724) (lf 7896107289032050409536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192777) (lf 7305793448880598712356) (lf 62128917192777) (lf 62128917192777)) (lf 140753864851644) (lf 8264852992934283558928)))) (node (node (node (node (lf 1597573) (lf 8264952072126085890064) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 8265105225299742343240) (lf 3154485291) (lf 3154485291)) (node (lf 102762974726246480931749908) (lf 1044943977549987910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567)) (node (node (lf 1006739467) (lf 963853888913047576) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1062939682415673380) (lf 64324987297813) (lf 64324987297813)) (lf 1663131) (lf 3424599)) (node (node (lf 1543675923) (lf 8264916051025648255006) (lf 1543675923) (lf 1543675923)) (node (lf 12953575583) (lf 129751768203276) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 878288799225069596)) (node (node (lf 972878684850667656) (lf 8855446056262632734764) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128106595147973) (lf 15973417070) (lf 128106595147973) (lf 128106595147973)) (lf 1080995317913796782) (lf 117660831105100))) (node (node (node (lf 4630618117) (lf 963849490866536464) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 882790748243132424) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8191327264458147414166) (lf 1153049061109858372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359007)) (node (node (lf 86321394720901) (lf 6641602571436743295004) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936804533563976614036) (lf 1071964473856475204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778327) (lf 3309933)) (node (node (lf 86321931657363) (lf 7896071241543333707806) (lf 86321931657363) (lf 86321931657363)) (node (lf 1614019) (lf 7969669061156398088212) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 86867056287774)) (node (node (lf 846763051944411276) (lf 95663149383726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925323) (lf 17181491270) (lf 1925323) (lf 1925323)) (lf 140753663541484) (lf 5756068777307456864272))) (node (node (node (lf 1543626759) (lf 711652309645639704) (lf 1543626759) (lf 1543626759)) (node (lf 855780147877691534) (lf 1062934733606715404) (lf 855780147877691534) (lf 855780147877691534)) (lf 6510288981) (lf 3506487)) (node (node (lf 87420906365063) (lf 7084360458003596869660) (lf 87420906365063) (lf 87420906365063)) (node (lf 499763) (lf 9127460872) (lf 499763) (lf 499763)) (lf 141302345490649) (lf 3408255)) (node (node (lf 5838725143) (lf 6641611587432091074604) (lf 5838725143) (lf 5838725143)) (node (lf 1630279) (lf 140747421122580) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 900815587818102830)) (node (node (lf 1351843) (lf 8265042163909842763828) (lf 1351843) (lf 1351843)) (node (lf 130856783528134) (lf 130857722298476) (lf 130856783528134) (lf 130856783528134)) (lf 16577872102) (lf 702640711807500304))) (node (node (node (lf 40133852274697) (lf 8855220865286147522584) (lf 40133852274697) (lf 40133852274697)) (node (lf 368657) (lf 1044920335768289302) (lf 368657) (lf 368657)) (lf 778333) (lf 3342661)) (node (node (lf 1140973581) (lf 8855337961075482624028) (lf 1140973581) (lf 1140973581)) (node (lf 4362575917) (lf 7969876220142187741192) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 89619862028304)) (node (node (lf 48929945346069) (lf 7896071249239915102252) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852103) (lf 129753378816036) (lf 48933703852103) (lf 48933703852103)) (lf 15906726061) (lf 1008911876090257472)) (node (node (lf 95668720124038) (lf 963875879145537600) (lf 95668720124038) (lf 95668720124038)) (node (lf 12396716465226405969936) (lf 8560181053094384680996) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 25636487262) (lf 7084324422609508073488)))) (node (node (node (node (lf 1597575) (lf 864770298930003984) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 1008923970718318668) (lf 11745452171) (lf 11745452171)) (node (lf 12617996333166656897094) (lf 1098997068683182168) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3211535)) (node (node (lf 11476787339) (lf 8855446045267516456984) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764670996) (lf 882796796832153638) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 6510321741) (lf 3440987)) (node (node (lf 12013723795) (lf 783713202218582046) (lf 12013723795) (lf 12013723795)) (node (lf 21475369020) (lf 140746884251660) (lf 21475369020) (lf 21475369020)) (lf 16443547845) (lf 85767007789084)) (node (node (lf 1286299) (lf 810743596075876398) (lf 1286299) (lf 1286299)) (node (lf 128106595147913) (lf 108864805060676) (lf 128106595147913) (lf 128106595147913)) (lf 7584211049) (lf 131954482479180))) (node (node (node (lf 10000343173) (lf 5829873772398985314328) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1071941932593037320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 140751984590928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522847)) (node (node (lf 6346382602072256233604) (lf 774704903452196892) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 129752774836304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843423) (lf 3195253)) (node (node (lf 99516339658901) (lf 900806792530427934) (lf 99516339658901) (lf 99516339658901)) (node (lf 1613893) (lf 12349243412) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 1080950779504255006)) (node (node (lf 8117414155484147122316) (lf 1008901980485746734) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928820162573) (lf 15972810832) (lf 59928820162573) (lf 59928820162573)) (lf 16443662547) (lf 6641512492847125954576))) (node (node (node (lf 10134560903) (lf 7084324427007554584600) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 85221681266702) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510288969) (lf 3440955)) (node (node (lf 10671497359) (lf 7896017197248293535772) (lf 10671497359) (lf 10671497359)) (node (lf 1564861) (lf 17180983304) (lf 1564861) (lf 1564861)) (lf 140752589668572) (lf 711647910458277904)) (node (node (lf 118208171548823) (lf 783720898799976492) (lf 118208171548823) (lf 118208171548823)) (node (lf 14430052551) (lf 107762206408726) (lf 14430052551) (lf 14430052551)) (lf 16040960235) (lf 1008913530592428078)) (node (node (lf 1351717) (lf 1080962874132234292) (lf 1351717) (lf 1351717)) (node (lf 130856783495310) (lf 17181818990) (lf 130856783495310) (lf 130856783495310)) (lf 7852597337) (lf 8855139796094808195088))) (node (node (node (lf 110511187370119) (lf 864774696439644184) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583670289) (lf 13154607172) (lf 7583670289) (lf 7583670289)) (lf 778267) (lf 3490121)) (node (node (lf 5435957263) (lf 963856087936303132) (lf 5435957263) (lf 5435957263)) (node (lf 4094009373) (lf 1044909887320621064) (lf 4094009373) (lf 4094009373)) (lf 1990851) (lf 1008913528579162128)) (node (node (lf 1261056275853246472) (lf 900814489111822380) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 57729259986953) (lf 12349390886) (lf 57729259986953) (lf 57729259986953)) (lf 15906676909) (lf 109956263641155)) (node (node (lf 1035923583015338118) (lf 1008911876090396736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16309215443) (lf 1108013062688669732) (lf 16309215443) (lf 16309215443)) (lf 25636487262) (lf 8264916043329066860560)))) (node (node (node (node (lf 1335443) (lf 900799095412162576) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 1080987063388209236) (lf 3020251173) (lf 3020251173)) (node (lf 122610110881991) (lf 135255903633518) (lf 122610110881991) (lf 122610110881991)) (lf 3424537)) (node (node (lf 24740957888523) (lf 7084261378811794538524) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322573477) (lf 1044926383417786406) (lf 134702322573477) (lf 134702322573477)) (lf 6241755165) (lf 3408225)) (node (node (lf 1220629) (lf 7379508364282998194206) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 9530114062) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1892455) (lf 1008913529384468508)) (node (node (lf 1286173) (lf 864786791067549742) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 129755526299716) (lf 128107668906121) (lf 128107668906121)) (lf 7584161873) (lf 123158389325908))) (node (node (node (lf 11074117765) (lf 7379400274593406222360) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 738675560435449868) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 140753058463824) (lf 5973401685) (lf 5973401685)) (lf 3375413)) (node (node (lf 774704907278172292) (lf 6641611578635998052380) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 20804157462) (lf 76974940848136) (lf 20804157462) (lf 20804157462)) (lf 1826975) (lf 3449251)) (node (node (lf 810733705035423890) (lf 86867056361502) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 97926681115941660810297348) (lf 16509992980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 900827139401121836)) (node (node (lf 1288081172555055118) (lf 7379562419573154644020) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 100344827939107644646129676) (lf 127557845188696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1108019665060905138) (lf 684626313834856464))) (node (node (node (lf 11208351879) (lf 8264916047727113371672) (lf 11208351879) (lf 11208351879)) (node (lf 7583686701) (lf 747682760227078164) (lf 7583686701) (lf 7583686701)) (lf 123709622509769) (lf 3408193)) (node (node (lf 11745222795) (lf 864776895462899740) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 828753600028393480) (lf 1564851) (lf 1564851)) (lf 843811) (lf 878297594512916496)) (node (node (lf 711652314142883974) (lf 7084360466799689891884) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15503909063) (lf 1153049058022850582) (lf 15503909063) (lf 15503909063)) (lf 1071986469458493610) (lf 1080962874132160564)) (node (node (lf 125906229502117) (lf 8855401024664405458996) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388905489) (lf 7969741127546529169444) (lf 44535388905489) (lf 44535388905489)) (lf 206715971502168) (lf 7084261372214724771856))) (node (node (node (lf 110511187435657) (lf 900803493458673688) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583834129) (lf 15570526312) (lf 7583834129) (lf 7583834129)) (lf 1810643) (lf 3178833)) (node (node (lf 5435957257) (lf 8855401011470265925660) (lf 5435957257) (lf 5435957257)) (node (lf 1581245) (lf 1153049057083326472) (lf 1581245) (lf 1581245)) (lf 7047258181) (lf 83567984533528)) (node (node (lf 119307280507017) (lf 94563637755948) (lf 119307280507017) (lf 119307280507017)) (node (lf 57730333745221) (lf 130853024677926) (lf 57730333745221) (lf 57730333745221)) (lf 13503521126143666995246) (lf 963880284506996808)) (node (node (lf 319497) (lf 8855446067257749012544) (lf 319497) (lf 319497)) (node (lf 64327403610181) (lf 1062940778772955174) (lf 64327403610181) (lf 64327403610181)) (lf 141303419248833) (lf 7379481334988652527632))))))
set_option maxRecDepth 524288 in
private def p23781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c23d46598d3211ea32bc69508f50b5632c82d48cab195c16a46078caa0b52002c607000934ee0288d3a9adf128c67a42b983120ae268fc3311a3d07de0e881f68a4f014c2934605865e181263ec30d18f932c61978cb0996f0cbc65b4c4d832e313208ec19b0239086e0e9821a83e307440f841af832e06ba0d8c197036106de0cb81b683d3073c0f441e7839e079a0f1c1cf03c507960e781e483df07440f74347865e0d1a1b1c33106c50a2e0ea828a87fb0cd41fe41e1839e07820e2c1990389072e0cc81ca838706640e146ab8a6e1aaa6b6c0631a5135ae0338c9c8d370cbc34d41f3804613bc0f9423982a2008a119c23305b608e26b4c48107a9359e2c485ac9acb11f46b1c48107a10a9628982a48c5718ac16a86a50cb1358602c81f583a214d40fa4d5f80b232aa65ec4ab1979357624584369ab7074429c81f09957074465546878d921a1a6acccc9092204641fe433f864e0cfa680c0631a011a5e06f80228d1f105c23d868f0d7e1a5a6abc5b50a2e34c26aac22b05d535460c18d508d8f0f2424846ab86620194215836287af1b1c35543d387a6121c1eb4d41844a14041dc8d409aa706146a8c037010d194e366865305a934be2968d2e9a9f14242ab85a10af1137626e835486a70ca41a94d4d830a00dc0414c9583a232526a5c50b1a93169466c4ca38a56328a1a5c32f0695351e1aa8d45818e186433a4d438a561532699c48b090e10b21a4c52f073a34ca152c32f00820d2214dc2a505360baa6a0c5550ad134fe2dd85ce9a7b0fe42184d2f8a1a34ba69dc52506a934e601e80b89a6f12846654d358a5a0e3c699c50d0a9d34c615585ca9a5f0e3c2a54d2d813a0432695c0d90215338631286308cd333843344d298a5e32d2693cc970ce534962988c7f19b713cc2c74435864e14141ff833e87230cc41c88cda886710cc24284349a4711b41ab846898c30cbc6304d2180ae021a68fc53700b60d8a68ec0350202175268dc50b0a9d186635c86189a33002c003815e85730e7c04442b585720b6415a4d17832a12ac2f98c570379345625d8357085932560338c9482cf12dc26b416382ce004c0b14d1395922e341048b629a23073c01f81e09a1f12842fc84d681330f5c1e7809901d102de04880b683930b7416b84b90391343606e802283ef0c440fb4d0b89c23426271858e9a0f02944794d0582220502681c09101d1175604880ba8ba3174427685d498eb066463a8490995f0cbc6574d0183a214e40fb4ca1861a328226dc47d09020f3a1a6c32f0699136626d847d09b1196e36a82d50cce196a67fc2bf19fb1b44326c6bf0c9933ee19784e5069933e61978517069933de1188239042602e264fc311193d06d60cb81b499eb12e42694cf3812202e2678c19d032e02e235bc6730d8e1ada677c1d30426008a676c30d063533ae069810a99d3005427d45278a4e0d561948354868b0cbc1a24ce783a214d427d4ce5896e0f42671c055198d338636386128d8b335433f46718ce21b1430846cb8d961b343424cdf8422093a344c6bf0d113376197839b19b700ec1a54cd98a52153231dc1cd0c76076a66bc69f098d1af617883168c17182c35e433d864e0cf21a8c32906a13356362867099a7334c5be81f916d9334e103820116c1334602a805b07a1333e0e8853509f6005c0fa4ccd864e13fc1bd833c999712dc2694cc98b6e1242663c211012e03a2662ccc501fa03bc58f4cc5960203dc58540c1822204f205ec0bd00120302661c195029206f2660c6a30d4a198a0e3c199038d32fe24a844d09890c9620c8c910c6505162f485eb0b6a144427d413f827e002c0a24323839e00e428c82a903cd022e19282d70645022604580070111181602283468c0700143028602885310a42484cbd899232ee2fa8cb998aa1a7230fc6bf0c3d32de2868344996b07440fa4cb3865e073c02380229963144c1a24caf8a260d32359c6c50d651a6e28d8047069119b634d866c8c731b1c31c4ca38b6a174a31ec401110118de08982ea8c13182431e409b833a026a307c6370992183c353462f994618ba656c57b04a932ae29c81f4995307440fb4ca7822e057a626c4a318993296073825499471b3434e4ca18422095264fc4bf0332039c0e44c9d83a214ec0fb4c9b85fa0c8264cc2ff06411ab635c86ac8c8f183c3234c978d8e19a264ac53b03e9324e312869e8d231a943484c918c161a3a327c6910d4a193a644c197191118ee336869b0c75323e17d8c78991b190c35f8626991312946444c8b84fe09a43ff4c89861606d2643c6cb0d9a18fa642c21104a1320e295854a990313842e74553971a175c5c545518aa213842a94c7f8a62173a63ec2fb0635314e1618c5298f7074c0ea82ea98f3084411a4c6598ca209c139897c98ef197c312c6c90c4931d608c81c698e7197c320c6c90c8131c61998335092131be141829498db10fc1f9840a98d70fcc20c4c698532319e108830105d5319613a827f0fe1318e18181370365318628b834a8ccb183c3324c5f8222008a62ec1990391316e32e8c598d9a18ba62bc6d30c6b1a9431a4c558d9a1b2a629c2f9063531461808230989f1b2c366865c989b0c1c0da460d8c1a18aa266c4f309c60c2c25281b30bda04dc2e541b3832e06ca265c4cd08de132a625c55f05d21242624c3af079d) (q (ReplayFast.packedGroup 6 0x392e2308e269c9305640c74e478be636c46e74e458946318a721c30b0365381e2508e069c83313c2f94e3f87f2047271ec5c31c5d38ee17f85ea9c73017c0f74e378942059a71acc9507a538ce2be8e31896617d2717c2f303b20a5a716c3b1013538ae09b81ae9c530c346294d918a2236442bc4cdb89da336a713c4a31995196e141865b0be5220622788809c4b087c1484e238b76364a710c4a10bfa059a70fc5db1b6217ca656c0c31959387603181ee9c3714540f14e198c9a195270bc4a302cd38562be85f09c2714c42c74e11892a113c2624e0f861617aa706c0d102150a4e169821f0525382e2c480d907a938260a383f3087e1062703c5f902cd381632386c29beb0ec46fa456d8ae615b427d4e0380f20432700c4af0be537fe34884189bfb31546fdc4ab0be5377618380b3035e04bc09a807319de3772365c3f3087e102c36585f29bc70c246f14df7816237da6fcc57d0be937de05580229beb033404d468d8c8e1a326f9c4b30be537c62a185dc9bdf128c62681b3007a02b409780229bdb07ac15e41bb8962053c0dd82bf1bd719343194de38942378a6f4c53503e1379e25181b29bcb17cc6d885d89bbf0c1c6ef462d8c5a1a326f1c5f91b8137862fc84d89bbf128c6cf4ddd816606bc11a822f026a37626edc22f1bb314540f34dd78bc208c26eac2fb1b5d374e67e82bc9ba302cc6444dcf8b86176a6e6c35f09f5372e0f682bc9b930a0c0f682bd0c9a1b442f94dc788fe332a6e2c4611995370e230836102b210ca6e0c5750bd536fe17f8dae9b4f0c446d34dbd8be6315c0df4dbb9992172a6dcc125034936de15b8db585ca08c26d9c5db1b63182c3684daf861a0c826d6c2830ca5368e6d183ba9b570bcc24d80a71b5304b40d44da781aa2e426d2c0d504a9368e33e86288d231a443694da18a32078a6cfc0b30369367602181e09b37128c0da4d998a1e365e01c81e497cf0e5c5f34d95807a050c0cb81ad0921317e02e8c5e881f1a142074d9382260a2a19fc405067d093602f824c9b2313cc2e54d8f807e07926c1c0431b05363625e8c5c8b7316e41454d8b80c632d26c4c0430a320ab40f34d8780820d1a6c2c51b008e0d322aec55d0435138e27984e30b95107e20f841d092131860228c608d8f0f0c3634d838a1e0a9c0f34d818a16152a355c5070d5535fe08881c69afb14b41c78d1a9af714b46acc3930a9d19c6292804d004e03ec1aa867100e1351628c81e69a830c0463c4d3b8a1e0e5c693c52d0a9d33360a9811c9947015c0be808697e701646944b718a1e07921c8c50d07212db62948d5890470bec18d82e104691afe28d81e48d0312ec216467f898218022acc0311045093612686be812708ac2ac809287df00bc1da83ee89bb131c32b869e87df0fbc340867f192e335426e4b6780a234ec1208d4496cb121424583d496a7122424783d09633349c69d46a5869e0f4a049c0930435141635283b51105000e0018d5f16e510d6187832080072c645b08b6901ee2d4c282836516da0e7c1ce8b6516d60144293823d0cea186406380030ce6325c21a8b6696db08045b64b538a0a2d4c66945a18a5214242d0854c905f1114227882e96cf2dcc6518b7096a70e5c5b34939999a220e5f983ee9047100419d46b58a12153218fc30d063d1a960178d408a0b208c35286b516a6220c35c8938867f141419f48839106053c6bd4939829a052449c4d7b8d72212a002c005018d35e62c483d29aef121c26b4d738a56153a411cd73104535d62c48ca89ae706245b14d7185fa06ca599c30f0385208e35286b5104635c45b1818316ce2d4c5b5841507a614a45048d1b1666100c5b84d7199a6208c02c81f507a5347e142811c9047347c5b946b596d2208c35a4d598b4a152a411c823006a0d1a67dcbe304022f72411cb0516d22fac35a8b65076a2da44118109103d1ad635a8b6706ce2d9235ac05b0d6a2d941bd8b6c800b18640024bf38d0619aa5f7c4b903892fae01d834697cf016c35a4be59516124235cc4bf03891aae1da833c89bb137419e46a597ca1ae402b86ab0d6a356401a86a516d11ae602b86ab0d6a356401d800b16d21ae40bf81648d571aac5f2c0571ab2002c0b246ab8d562da46ac800b007600d45f386a582fe01e43528823963203c458246a590461a94412882108762daa355cd590016015c0b286ab02fa2f925f3c05717d62f9c355816502fe2fca5f3ccfb17de0dec5f34beb870a0de45f54d5980ae35626b1c44508b6220a299c53306c51b16291859f06aa1b141f84d59810e05f45b14bf58b3e16645fa4d41876a333267dc37106ce2faa1a5c51306952fb6242848b07a12fa60548022972312e462e46cd894606c2364c5a50aa11afe29a8ca88d731ae45f6836717d11ae61bc836f17cd1ad629683628d4b332c25b8d628d4731c46ac46998a72173a34ac00b19f5154e2a98b908ccf164c6a041db895e17ba0d2c193034906fe0ca81be839b07340ed41a78326069a0d4c193035106860c981a08347064c0d1433b864e0cea1a0c327068106f60ca81bc837706540dd46518cce1942316c6670c59196635286588d271a94351468b8d4a1a2a33bc6a50ced188635286208cfb1ad433e46438d7e190a32bc6c90cad181e36486068cf31b2433c447b8d9a11ea324c6cd0c911a0e35c868288f7) (ReplayFast.packedGroup 6 0x93454b409f8336065c0ce8199149a28d455a8ab3004e1ac41b98329009a28b43348221151a073c65983a5155623a43ba8779013e008c0218a670246184c038816b02da28ea091cc970c06048c19d4669949a28d455a8ab30d6228b40268373004e066c0cb819d040a2a340e78cb3074a2aac47489750ef2008c02181dd14ce272c092812d00e219a419d4a2d833606741da8aab196608145464a23992a288a515c4b31b7928966b98430944729045158a311446290c147850905d2066c171819d156e28b46598d831af628bc5128a33076a10042d08251146e08fc4d74a41851e290c284819b033a1ac40ff8ab714822a6c54a8cb31b0635ec54b8a5f153a0ed4200810d1051290e3a08a3503fe2a7a51dcd1914dd28a6297854c900f201c45987ef04be2072459c25b04d21fe2403c7eb100e09d43fe4883811e351a3a0c20b144d1ace2478489079d19c604780ef16cd19be2ab8ce68ccf066c0cb813c82c3066c0cc842302c118ee0ee822e8c13123c24485698a5214b41e7450386ca15a431d833c880b03f41da87f2866f1fc445980a312e90a3e540874105ba0ba411a8337080a0a3c11285030c1200ec333807b0cde2aa474080fd0fe519be11283b90fe6098c13e89550b122612333c037051e089433383b912ea25fc3378a6506f2298a337c40114f9199e01d8a768c130b7417482350e820cdc202828f044a0b74174823514620edc07e86668a070b7417482350e820cdc2028a27051e00ec53b80370072089428083b906822974531859d130a07e452f85351ae90d0601c834100f60e7c3f98aad01de03f41268a568683140c4ba8039032e22d40128aad049a19c442d8125024e0d0433786090a8a0734546467180f233143f94503807200dc28185291a35140e0cb88b505ba0b9c15b850312c50a3e511803b007200dc5278a3f040e2934294828f1d0219c41cf8d1a8ce328ec5228a4b080225fa147ca3b147e291416e82e7051d15fe441833c880b28f420280f9044a01ac16e82e9046a15fc333c10d0fe515fe1db820b1569101610284048ad3065c45a8503825a25fa202c405066e140c2b4850b1a922a4a2b4c2dd090617b2281c2dd05d208d4241850f0a06078c2f6450383fe2a52202c3370a5232d219bc741001a003c16e82e9046a123c24482e309060b9c2468c4b0a06094419b8205041615fc2028a91157a15a4552457f85ce123451f8a4d148615a6287852f195615a2202c483091e1d04244848d18960ba4171850304a20cdc102820b080a095416e823501f23a0411280d90fe515a627d81e30b7d1016006800f05ce12340238045147e2a3452e852f0a1a32ac33384fb0b7e346c6be8365151619c45b4433785d20b8c281825109061224247848d18961d04006800f05ce10142b483371452081c51a852f0a1a32ac27d85bf1afa0f3a2b4c4051446089416e82e9046a0b8c2818255145e0ee406c8a6b0fe510163a0803b05d20b8c2818251150610146af8ab0880b0ba417185030e8200e4527803b04a208ec2c98e810ad10a3e52882b7080a0a3c4b245698a0215542b486a90d6615fc28f8cb494d7288c07e8a30945329ac023803b145129ae517803915111ac607f80f91491199e0cd819902d605b40af8a6a8a07199c53885030cce2adc1028207195214bc51a46af895a395a281ca3d0e820b7417482350cce2a0c527803b0b26140c54483b912aa261411f8e7b150d140e01d820703f2140c1dc8aab0cda2a5a281c1f90a0600dc2c98555004a065c4aa88b50ad2261413186b10fe6182403c8e7b039a216c0928a5e8ccf199c541466d8a5e32a2333c19d033632cc3a08039004a0b7417482350cce288c0ff8a41195214bc1058a4c8ccf164c1128a8f077214043338955130a1abc11f866d067a39ec515837d153539ee654852f0b592a3e51781ff152e32a4297820b155507ce0e881f2949f2a3c73d8a4e951f08841128a8e9cfb0cc41e84aa183360674741474195420b7417482351cfa1d0452081f9040228fc5b88a4c8e83066c0ce82250e823a041db8cb3153607e45b44e8383ca073c27380228e83066c0ce87410e8a008a740ce81076e0ecc5224e8194920ee45544e7f955a0e7455bcab703f208145154ab7950e07fc5144aad955a081c1008a86955b2a340fc8a9e95430b7417482351cfa066c0ce8aa1155a008c0e781f9151d2ab616e82e9046a293c1978aad1cfe2adc5474e7f89ce079273ec19b033a074401184e71cfa293c73f81e5151d39fe1978aad156f08843a283b5156d39f673e832f04461d1473f8a450766292273fc32f1cfd39f6273832f1cfa08943a28e7f87720edc5544e7d83ca28fa73dc223147d078e15481e29cf3029c0d34e77900611343ff4d7986ae039c6bc455b8ab6124273acc89007a390a739c15b02ba008a738c4ab0326126432b4e6f88da10ca736c5710ad613ea735c5c70b9213ea734c4ab1ccf37ec65c84c69ccb13b427085ca9cc73224252830b036600f41a68cf90ae217b2730c4bd02ae071272fc4bd02ae071a72ec4991ca9396e24c8e551cb3324c2644e57837e18be31784c69abb12ec6ae83d89a2f051c68b4e5585ee02840d34e5381a60d841e94e51861617a2727c3f30882102a707c4a51c1d390e2528e4284af1294631425384ae0b841294e2b860638aa726ccc907f9))) (q (ReplayFast.packedGroup 6 0x2a9e0988022954b0a1c2df47ad85620acc02181e48c43188433147a98f521eb427d4aa3875e157a550c2110602321412a8d4104620744048805f0eea077465a8c6709de2a7e1428022953b0c046338c7b050e13ea54dc48b079d2a4e1288a9304a92a66133827312b52a5e0a381eb05812a5602f8caa9527017c65a4a91836a06cc01e85d4951f098c4d24a8d850e0baa545c0c5037d2a2611b82b6950f0bac63d821509f51d06199874094e70c045394a8380b207ba540c2110602009c634822e94eb07741194a73846229c614c82ea94df199418b4a6d842a157a535c6bf03ca00e41d5423785ca08da533c5810b0a13ea532c3030365298e25d83d494bf0c040ef8a5d842208c252cc5830b0e13ea51dca3b1bb90fbe1b383ee89bf0e0426f452381ee148a149c2f30525295e28b834492eb12a44ba48b384ce22ca362c04d0d891aae17a8db8805b00b43554a5588ae358a526c2f71499043e298810e82c301940b041e38a32078a19fc031067d29061838d9e8b7312fc52041e98a2a07a2150c2a10b7119a628b86688d7f011c35f4a53894a3942528c30f1cbd293e24b83e10991293624f8e789497127c18b8c771cf10a9634d82a5045d29260da8e750175291e24e8e54948b12cc521cc550be51ebe24f87ae94830c4407381ca947f12ac2634a3d860e37ba51dc0b31c5528e634e84c6864b0c940de4a378962052c0de4a3581ae0412519c4ad099232f434e857b18b2328406181be946317ec64c4a2f897e289606b8c5c944732e42f94975887631aa49cc3011b6a0ac2441c8dd0146278a3dbc60f037d1ebe05181a68d63113c4f241e9807e08b40f441f783ee071a2dcc1130b7119a6022834c8ccf015c088817902c918f621085d0833b01540ce461794ee29f41b48a788c0733c404f4569802e33a226fc1710c790e5e1cb87b7024e1f221cbc12d02521eba1a0c51305cf01041a6410f8aae168c2c740279502000e001866706820e5c0b7809f00ce000c333839702de027c1a0805f0cce123c24483d90aae000c173848d068214d42b48d8b041608145598a5914de2a34194804d01e614540b7809f149a005c0038027011e339c0f382a70552299c2df816d021e356c11d80c70c2e186430186750c2a137c362807115560d9434d456984162a8a001c48f091215a4358866902de027c28480030a9e36141ad83a28d63142424784890b42153c1c983ce82df00fc0b7466980062adc29786b10cd228e2358c003156e08142978a930cd3142435846678006289a1cbca71041229fa19dc179010105be28a822d03c9000e53a816f000632ac5424003800605f40c48489091a0cec2818509072e28945f3433b8676140a0cec101013d05be02a805900b6140c244848f02dd000e24784890006199c02a805900b6015c53682010339199e001819b0332057c534419d94de05be2d083d88007000c0038035013d000e49c89751106051c244848d010e020404f8101033a2ab41cb839f085e199c0b781f900050676247819b091206740e8866892eb220c49c80871462074473f4939891e12246684883891e122428a81e5045a334404f416f891a12240a3842f153a2a6454b8a5f082a10040b7888e8eeb0ba416e8197033a02e405e803f04611b161b683548d6712cc0df460998b60c5a291c3710d89140e53f820114e50d060ff820b153d0b8e2598df318ae330a147c09f147a03bc07c8a5300aa289a091c5970f09027e304809f19562ae204fc09f0c12074451883410d66048c1b8837b154d048e35983410c120b8c29a8ca9047628f407e857b013e074451881eb051e2a9c091852300a2220a147c19d033618240e8828f00460b8c1268a3d01fa0ed408486ec851f0d042cf828f0c12027c0e88a3105c6168451e80fd0a0a140a359c3410c12027c0e8819b033a0cc40118039040e29c2281c03912710d061478609013e074451882e30b42093451e82e903360b740ce8aab076a00bc5a98331004600e401b822f151a299c11085070a060d044ba8379157519a673e802285c7288c04f860903a2066c0ce82e3156a1acc19880230072081c5b442e3813e18240e8848f033612240ce82e300721dd2171c09f0c12288c33481d114620ba416e82e3045e1acc64e8255145e24e406c840492732aac1038a888eeb008c3a0c331079d19a610e87410cd21dd23a0c039154119a60e88a310e8219a41bd8a4d04422a32334c1d114621d040cd819d0cd228d41988023004a28bc07e8221076a2a345fa8938945f28fc1038a4c9447123c04f8609051e1224284852f14460f3a3baca4904422da23a0c77514891ac62d3854c8c13027c14786b10e821acc55685090c12288e1cb854e8e8328bc3588741144628ca51ac48f0912120c2468a4704422f92519c48f0912120c24683cb17ca081c5594a3183360674197803b004528be17482dd0d6208bc147848f09122ab46a783d4945b207c3e680a70fe1288e14782dd05d21ac41178d4e8e830b7417486b1045e1d04147477584422a223a0c34f091e12241e78d4f15591ac653d819d0336073c04f803900461ac451e819d0336073c01c8023196629dc1da83670ef229cc1008a7f14ea0e7c6c18a7d14b610043c546b1866229e2334c34f0d65027e3a08a23013e0cec1474123955e048c52a433b891e12242d083ce8247) (q (ReplayFast.packedGroup 6 0x8343268ded049d3a862e188f8952f16e454b8ea09e1b32340d04f0b825a3c262e182949b9f10fc6e74f078506090a782c5b51cca173a781c30f14613c062e189b68cab190c32a4ec78c560682123cec70c4d025e123809685ab33fc700421f843e0b5277fc5150072079a77ec50f04653be617a849d025a069277ac20d04693b7631281a49bd7053c25882bf1bd606f274bcc8d0529351611a82311a0f00fc6a24a47807e00f4157406d9d2e327c6838ef5148e390c08f806d1dba3be41398ed69df324c44fb8ef91df7362c22a8ec89df324c40a4887a948f341c0368ed704e6291a77bca450cb9291e5238ef59d2e01b47678ef3861a28c2683c2571a0e09e4523c931148e2392683c2c300da095c6834a47896601b44b885f3148e27da778c16903193bbe25f8c709ddb001c09e4eeb8022001c05d4ee9896606f2773c54706b20e92772cee508ba11545054ee59122114c4424d0781d602f46838b0698b70c5c62d8d8a9dc70be46764ee1951a13ea76fc3571afb12ec6be4ea181ce3a8276ec87b04e6217a76dc14d0292252a76cc57b0186094a71ace3504a5194632886c29c5b29bc2fa4217842e38b215dcdeb05753b5e42f82e3121d162e2c5858d09f53b5634c82529da7333c031824e9da300f401f82b49d9f09bc13e898e999f333c12a4eb589020ec45244e9780da3ad2683cd071176028c4c1455d9d2e294a04bc0970ab9286e22a8a1a9a0f028468344178d22105a766c3f90921339e25f8c7119cd3b2e76089309d9318cc763c61f02e537361ea83d3075e3732762c9f713f611062578e0108820fcc75fc14d1bfd363e75f8d8f055d3afe157851905652a6654c8ebf13493b0e08f8e428f5b0ac428a87ac9d8303145154ebf84ce09744b84ebd8da618d451b4ebb861e317275ccdf3123510661f9843f029e1062523ca470c1a1b4a75bcac916ee080c5c64eb584c609bc4ad4eb38aea1802758c4730d0e102a74bc2ab1c85346668c865c9a930fcc192c4b10649161e24e858699a7340c0038cf2951f09e4669429d894a390c15585ec80db01b414e8a8f0595351e09389f6951f01b413c8a8f0aea334a547c06d04f20a74547821104ae0c040758d471a8208c46a481dd08fa1204679858904a639fe64a83d89ae7055435c4d47842218046a34aa1893a0bc42c3c127034915ce02a8059049d0a7603682790ee20a742c380eb19a615d45508d410eea15ca669c27d13fd333e2c68cb5049d161e14e82df0622161c13c806d01d621ec6b989308b0f0a7418882df00da0c0413c825713ee24c4472849d0b0e0acc4f8811f0146068c633ca450c45161e2e38b930b9e14ac29c8b8d04022dda14fc2e5053e08c214ec06d04a309e4547406d8b0e0a7418682111d5e15bc2bb85611baa17ec0138c6704520a1c0368cd9199e334a036c587053a0c341088eaf0ac2009c5408dd50bf60b0c0758251194239fc02f8e931d2e01b413e88969d5f0c04539823109060aa42f64d559a32188a14eceaf1d490a6618084a514a6383c155829d1aaa06da114c301053208a2757ca310b0e0b8418c8d470aea3a92756c34d1b0a01041174d478602351c2f3458798fa161a73fc2110a5e39fc5494eab860207746de4e7f860233642d081df0461161e18085871cfd3aa618085c90aee179a73fce7f03e237a42978ea50bf615d42d54e798a5639e42e74ea78146068a752c26304fa26f26b9c06d02922d546b98ac89d4702b404d4ea18b12094a74fc2d30d713a761ac83d29d3715b4551caa309f539fe73f80f7171139fe5158e7e97eb12cc5fa8e309d332b3c0798b1e9d2f2b4c633820705322b12114c22905d53a56180813b016a06ba749c03501013a466638d0304693a3e1ab8e8d89760f3a745c2e5045d3a2656080ff163d3a1e01a8082953712ec54d4e858d9e3802740c0551d020202741c055010a3a0600480e89cff37bc48d4e7d87fa124273dc4b11c02053c5fa4e7989ca1532728c6490c4537be0f68b769ae70c0402b8d73010132ce25f81c7196631726b9c1dd1ae5377632682c09b7b00d41174d1998aa385254ec211049e3214061857b1a321aca2c3c30f0635160e02c8cb48ae715cc2c185871539315e62b8df8994b15ec1088311194936e62be8abd1a33315c7184a5f842234622b9c57314bd34661888d1898d711046354db582920afa6cfc147038d35d66f48d749b1712cc6614d5d9ab637a46b581ef1c72018c6ae4d7d97da10ba6bdcd5b1ad607bc03184329aeb35ac71c83d29ae700dc1574d6385ca0ada6a7c4770be5352610883050aea17b46a3c2a9046134662c48ca49a1b0bc417788ba99e30bc43d78ce98c4a197c18b4ce785a63172668c6011729090e3248c550ca6090c2f8455f891e157a11bc301046e0aba659c15105a5086610c8aa295372a6c2174cad88c632ae1ab83a2993b178c6388e6a993331c40a24c7785e21eba537ca6f0da931a61ab83d2989705641ae843297eb315c0de4be783aa2a7a5f2ce31195a1aca5b3c1570b712af62598a8a957715ec2d6423982aa08e255cc05501090b4e0718d0c84870b4c12182bc8d2f039434b40e183360a1463340db81c2036a55bc1dd02720ad255acb1d1c722dda559c48714d92ac60ee8cf2955f04cc09d8022955b182451b4aab9ce6071a554c895029e214206dc0db0045) (ReplayFast.packedGroup 6 0x6ec24c84ab098e1a7434f8be50c4a14e20ddc7c503761f4a726c02509b6169c2a38e4d043234d2726c4db001212fc6248d35801a003c53ec30514d739ac2f6481989b604ec53247ad85c2071a012c5fb10320094726835707920f0c1828a6b0b5a15842ba85710bca178401381e514fa1eb41a682b7030e0eaa535c5a7072634d40308cf3013e0c141988a6b01f220bc2028d411d2129ae67980e701ba29ac1538bf094d708e40e08c7a903300941ab8061001604e440c82c318a6062c18781689033009409c8e4d06ae0f241e180c3060a39f42d685610aea15c42f285e1004e02f453e82b714d610e47ad80e701f220647b1c499092a1f4273ec0250272002c1ab835900c20cc42d38393032206340b480e703823d6c73bc00d03ba3abc10a8e6b15bd29f61428e76804b0f241e1835706ca130469180f515a22ec407f8025005632ba2bfc571069900ae69a857f00562e6a012cad1176203fc1828a7d06ca002c012857f0b5a0eac2f285e1008a011c73b82b68aff16442d38d3517822e6c1d985010afd39de1438e7c9c9b095c2608d231c992f9e1818be705660ac40e78aae9c9b393473b8caf8b5a32bc1d54e7786ae0f241e185a706063404252813314c939362608d2302760c0c72685ad07560d040d74e4d80160c0c1ab83c90786169c680c1970fb2129472685ec8fb3065c25284908a7339dc3ec41f78a7234040fb4e778f8a29343f14b0d817a2b445d88b0d177e03e41c48a2c948f291c05f4db788ae279a55ac2cb159207fc55a4d978a2a365a666c285199903ce07980f7159d1f6e265869d18b2030c3ed84ad037d0026004800701d12fc61198f5a97c70f8c4f14a8786022a1a5efc191031e04c40b44bdd88ae11142278a08954f00f45534b6b9a4604341a083a4963f18945264adf860236da56dc1150d8d2b6601b8aa7010d2b0614282b6957f00dc15b42e7821a0b9c1d143ef96f607e45b5405397622e6c5bd8ba9161a014c1f74ab99ec63dda447c6af1ec903ee358827904c239da076c0fb01e203b458540f588b6223a076c0ed159d03c607880f5157d29c602d8039010903ee58f8b0101f62b02317c4ad0c5e06f2447c445111d1afe01c8ab885470a8c53842a7831a0a9c0c742098d7e3d541d541fd95b62b640fe820915bd2b6656c820317b92b6e5f18bf903f62baa544ca8915b607f41048ae095b72b6c1018bde95132fc457d81fb180124461808041008a2a22481c903122103e67c18b0b01f22b3a7c1c0fd01fe2afa7c0c445089e27d26b1ccf7046608c401e8d62884f109c3634f7f82ae118c217440597822c345d88b9b044a10127b9c6af1ee53df6400825b0fe53dee7af825b1ced3d7e22b87f09eb73d7c7ad4a9f98f62a7c1754b7f848208f45bf482f905e0d5c410c44f08ae2082488c907122209743ef4f5b9eb6254413787fc9807090411e8c029ebf09e47af4f798a920d32427c45b089e213a3edc7db04f23de23edc7db04c21f7a7bcc26312213d967b28f779222096448349039eee240c13387d89eef096c13987da8f6f12b43db4f75889e1f927b9c26d0fb1254e357890704de1f7a43cc45b10f121564a9845910a9182630481be9ee30fa41f189a88d63115c3584f6f889e1fd27b6c44f127d206640c8f6f12de3db44834f6f8d5e09e43ec481984da09bc40c87df1edb12c472b4f6b816604327b4cb7b03fe2b427b3c47f023921e622788789ecb1abc7b1c26104da240a7b0c48b07b1223e227888e9ebf098413687ea9ebb14fc2d64f5b84c609643f74f4381ae3982780c4f709ce172a684cd0913c23c044b38dd504ca2662780cd0904e22782684cf431a1228947ad8dd504ca246c25985431e0237927adcf431a12289417f8daf04e2243c4ad8f59896637227a1cd09144a253425982ff1b5e37244de4dbf9cca163a684cdbf1a110aee0a482ba9a133a9441a8265100928de66c85291a11006e2e1801a8297112c0a58ec9146d3b6e2e18946944b12fc1878a249b3b127c35542bb8576362a688c2831e8532666888d9d035d15a60cb84a51931005600a856909f52aa676d8aa89eaf02d409a81ae9eab00e404045698ad200740744f5387960e8208bc1170b760a2a6d4c2f5093a36a2767c193032a22a26d8cdb10bb92aae25e8aaa9d4b2a3c7678dd51d493d4617a8dec9e9f018c6534f4d836e36241174f21824a3c827a5c1d916e9386e64f890e9b43368470d85e69e9313cc2bc4d4f85da0a52121cc551a9e090a7a3c36100d13c1e62a8d4f1e0d35ce1698d730045393e0948e4e9e8b362c319864d1b693d0e10782f30c0d3d0617189249b6b0a0c6da4f3f81860f4a75ecebd1c010066004801902813cf67218e7502813cee17e84349e730c241754f378a2e172a77ac09d1de9006e17a801a9e6b15045d9401b9d2e3be200ac01b002a03a232ac12505ea064c32a8290991b32343554f338b7a0fe41454f318aea35142f34f2f85e235a677b83168b7f11f46b443fb87f616fa796cdd31be52f9662c8c5517c93cae0738ca09e530afc0a385b89e4f321c1484f2585da0c5a791c35707513c8609488f89e3f33a43554e97825a3a5a78ec13f024e2cda78dc03501713c660a682d49e2f0c3c78ac2fb06413c4e32e8f1198aa3802787c12713b52c0e0968b029bdb0a0c0ca84b31be628ac32d86d10186)))) (q (q (ReplayFast.packedGroup 6 0x73c6598adf08fa1d0455341198216035c06980d917be38e428585e3055606347b4816902321b1c1738bdc9547002c01e8ef0952316b42ba80b7111e3e041308f8104da113c4ab482f826233322afc257016e14e621c8e68804b37f434e401f8a72157c00f8025098216042c285a50b46348c2368d65074a32cc69a8cf88dc70314357455f8a72007c01284c11a460f4a29cc01f0872009412b80f309e73d8c734440589760f621eac4c108d90f1e29c83010b4e08242df81cf066214b41ea8a7d05d2157a14ec31305d5007e1e385850b12009400f8209053a03cc0f888210de10f1e01283d3003f00941e3801f0b1235ac079882f0de10a8e11382a2803f0f1c29c801e878f0cc401285a50b4e14b42df83c71a3632ca1eac5a50b7e14b42d3833107aa2acc53e43c7803e0c042d381cf004a16942df854915c213cc53e429d875208262d283d2805712ec217401f8bf6007c012840504120a740c8813701e616240158f7b1619007e20285810b0a16242d1802b07520f1c1e0801e880b009414e82090056064409b840507a603cc4178b0c880b064409c8cae805700942d283d30a5a082414e818f00ca0cc42d38191026e04c409c80f300560d8c53183b115d202f401186e3080900ae1b2882f15a200ac5d84a89890a3d821d5c4ad0c46189462c869f037e03dc264428783aa0a1a104c02504122ca41d585a5053a2a42104c3ab0b1216941d48d6b04110eae1d5802501ea0f4c417835f06ae03b405e83030b7e06d41e98eb51dd61ba6531836287570a745c5428785ca0a1c55140f381e63a2214ec02515ce0eac6b285fb0b12168c1828cb3053a0aa47c743ab95ce16242d283ab058637a410486e9177e08045bd46e98dd220ba104c35706b6082407a8a8887572b9c1e083c70b0216142c485a50b460c1400f829d017a2c3407c882e803f0d5c1d5801f017a36145f84ae7804a0f4c0128ae7058638d464a8f5f06ae03d47b44ae7804a2b9a594cf831d323e2a573ce351eb52ac623e8cb283bf39ac18081cf12720acc0ef8ab095cb2b941b58ae6868f30341b68c0e808f011c1a34ae189f6085474d47db847e2ca21eac575060214b41ea81cf09020ebc3ed46f18de22bec1008ae099670c142f64a239446132263dc3b107a12ac61438a668fb70c143ed401f860a29ac00f8d008fb732742f6405387722c2a012c5fb004a014c3e9c5a5049a3ada0e7c1cf1f0d014e7c88301004a0f342c08585079616242d285a30186164414e8cf7074a02dc02987db19a603e40618f8d1f161f4a029c30109820a7437082e101c6071c029818108d91b861808231156208d2029c19906020a747578c7b193a358c0ee822701f2014c65986e104c21b7a6b1c3011ac5014e1138cb501f2014a67bc32f060236141188cf705c2011473b4f93894a17b27c8c5fb004a16247ad4a6b8fb2129419a8a6a80a73e2c0294f8f817a2fc27c5c45708b61eea610c38318413d7e7b486e908ae3d7c12c87fe94970bdc52546e78dda0f6c3734e57866a13dc27785cf085900962fd802497832abc0d947d39cae2ec207dce4d180100963e98575004a030c5e08257016e03ec7c58f8d0fb710e472b87da9f170c0406f82111f1635027c6c3011d22002402e82a719ed03ee2608bc104ae1f4c2ba8301004a037407d84671cbe0b8411a8f8b846200fc05c40fb804a039c71c80fb1ed13e2618081dd156e0a7c1574d3985e2069a5e0c7d3098215d4012846d17823e242d684c108da34e45d880df01f53e262ba8301094a390c2f682ad0462084407d8bb09f0f074c1184f8585e233a40d34d39898211b465b8acf17622e6441084df01f234e459d4bc1898211b42d68cb71f062b4407f8bc09f0739344104f65892e12544f646ef892e12544d746e38dc611343774e579cae3d925e0cb9b15a22f041be83b3103d3d967b283db0d5e1f827bdcf7b0d6133361fc8ccc9eef099c4aa4f739ee622c413388ac9ee709cc12e88c09ecb1abc3f14eef88ae23a273ec4571185395e1f483e30d5e24d24a9c497092a20a23e9c7d30bf6009412b80b7017a03e44a986b104da3dba4a9c0c31eb6039c7b989529c9b0fa41f1844f14012ba634d83450c0a145c15a4a9195d2082c60a47d395221f4c260802508da02f407c882117152a4618184a51521300625584c896e312547344a879efa2052488c3e307d22156500845110fd1f4e2fd82ca8de307fc1058c008dd3098c13788548bab322473a85d484331a2c33141bb9cd202de24c8497092a23c2023c0471221009605b81bb004a15d42d683010aea136c2f685c70b92151c14f821919e60c0411a8d4105c20ba410a8a871dde005210cc30109b617b414f85c70b9213040cb834d0746299463182ad08d208c425d82e104310a7e180829e8aff125c29ec4950f1508663a08a86816f06ec01284db016e0e94182857f0bda17241a640b7837614f401285a70a8e15242fd80b701f2136c1a683a308722dc406183050bda1f4c5f882190dd239ac36c86f10dda12ac24d8e568dd31ba440cc4971cd11f4e0738bf08a7b0c0c0dd802509b617540da41bb8376393429cc5750b5906ee0128819001a001c0078e4d074a010402280470bf606ec15a85e10b5906ee18283a90872030c2d680f90bc20adc14082df05ca0a1c1658e6d08c6174429e81ef01ce) (q (ReplayFast.packedGroup 6 0x67c010800f028605943ab815f0eba0134277801719523c042e981ed168118562fd85751c75174e2e1879e82cb0594186815f146234221f8c57514b90596273800f02be079c27a84ef002e13dc65a85cf0bf61ea42a68543180a07e45fb415f833e008400783f10ba604f40af875703da13bc00b8cb5009a2cd20afc021002e0c340af80d503861d040b2415f89de005c65a879f0e12115402680210e6a057c0a48b2d165e08040ff846d16620e7c56145d3802e13bc7148ca90eae0b0c27b81ed0b9e2fea1f8c28d0ded013602685d3094a047c02687090f3e04a41f845d395561c7a1f8ca650eb90dde57283770706301a026c7931566174c3c08b2901d605ac198832f170a2e1c5648031009a01c430a868317120fc42c88cd096531e04198832f16f51e0627784e700fe1e042a785451719174e594818909de139c198832f0ba62f7c3c045d389de005c65a8b29031213dc23185d317cf2e040ff8ad497bf153c5eec545173a2eac1b68ad29743170c5ec4b7b95922e141b68b8696d70bb4789831695f70a0c6f54ae383da2fea3c9c793165213bc2738017001e13dc2fd8ef30eae32a459e808b03ce173c0c481ed17c2081457147938f262ace7618afa8f271e4c761871f09ee139c27784f50f522ca421c811f0f3e04b43ae82c31c521d5c2c7857d16d6118c03f8ab30f4a062c6fc83f3028e37fa5b5c4f709ce13bc27a87a9065e1e042a583390a8230b259ec2c301152ca608f879f16521d740968e430e3d2ca61ba878104ae295457d4b0d897a3dfa57dc71f0dee04b43cf419180fe0642577c197094a31c2574cc9309952b463bc83e10f092ad61f686ec95571e7c0938708952310ec2634a7987c6132253bccb909892956198832f1555180e00b800f0c051d061878d8c8e230c3466f46178e22028c3a242ad855a08ca267c31118b90dbe25b874086d30cc4197836f06d2185c53c836715690da61b48333066a0dd426784d109210dd61988ae906e90da61b78331175e2b441b48ab517890dbe5488331065e2e945cb8a7706de29545cd4ae986ca007e277801e95cf0cc41978ae7172e0dc45ce4ae786ce0dec5d54ad186620cbc5d28367175d2ae627784e70a952ad653d8a5517792ace259870b0e692aae03f83a29547028c6d14a91865e2e62535c4ef09ee173252ac4d1099e31c2385c331066612fc3854a478c4e1a24204470b81ae0f4237bc6f700da1d721dbc3b7173d111e1f083e30f4e1be4223807f0e15223e222845b0f1e1c141f1807f0de51b6636c83e30e5913ae27084eb0af11f6602c8d50882b0bf46d7402f8a0200ba1bac375177e2ec41b88ba888072eb420a8b588803100459c83ff16791006201840117410dd63ec8bb306ea2e9a3ecc38506de2eaa19ec189010d0cee02b833a805f00bc19e43d787ae159219ec3b906790d5617e81ae80030d9c1d9850106aa000419e4247824e091c2c347d3889e125451f47878afa32f2154c2a91a0d073602a8082806700cc0e646f1895a1ba626486cb997237ca336c66d104e0f6c416466d87d20f8c503455f8956288a2a9c3e707da207a291c0131dd9147622d84ca89d30c3c55544b1829218ba221c2831e31106617f85fd06410ff626583fb99820c5a1e4c4a9088a131a1e3c2f503490ba602f866c85cf1ba41e942dd89621062144c49f1d4d085e028852283bf142c51440df81be085a0e8c28907f5046617480270ac20b7411a4097895e1b2a00fc4e70a9d00362fd81190596007c0068f6b012e168c00f800d0232043405881d1002e004c09e81de83a3025c2d285850b1232a475b41cf81ae042a04bc01f001a17ec1e380d90232030c55a400d803e073c2d185a50b0a1604182800d02160f141e68a6b03a23ada006c1cf0b4616042c285a5003e2a440668097001a0432143c4ab1976131a0e7c01f039e0b9c198810d0216034c06683c307920c1414384a51cea390c3ec8bc11cc62f9c22181330b6e0ff427485e11956153c2d64287850e178476880be850f0cc42d6852d060a02fc5238ed10b920a1a173c1cf0232007c17385a70bc2154a173c5ad09b632cc2858305021a0f4c06680d301ae0b9c28e8a650886153a28ec0bf148e003c1438ca70a5e2a6c52a8f68888713bc2788aae844f2bbc1bd8afa839f073c00f81190982169c5b5846c839f007c54880d901ae030c21c8119098216b42fd8d2309b611b42348cb30a8e152425d85c70e82312427d888f092e12543c34119803e04642d185a50b1216142c0851d0fa60b0c6f483050abe073c08580d701a603341e583cd06260ea475782e9193a089c72b84430de1089e0868aa7044e2b7a0efc305039e16042c281de801b0c1452380bf05be003228ec11915220f3400f80cd01ae16042c285890b461f4c1618187021a390c18983050a3a073c75782e505d2089c64e82b68a3b168c2c483130b0216142d28097017e0036182800f001a010469a803f1cd6120c28e8ee08fa72a443e981189523042c00f444388861dfc21d877c8f371dfc73d872a8887110c226879a8bc7113c4524119803e042c069810d060a046425d882f0e82157c2ba81cf1bed157e2fd801f0216036406b80c3157212b40df86350da637ea08cc5fb0abe007c08682570216024406b80d90626034c0618bdf1522169c55180bf1d5e0ba41138119060a) (ReplayFast.packedGroup 6 0xdf41b38acc802b0dbc026400f801e0dbc02680170abd003e00a800f06de01342498499092e290438c4017802e003c00a81e506de013407483310666136c1e783d30976030c52081f30e721c8c3d386b30932316434e83c883e70dbc02683e1002a0cc407483d301b2030c19983cf094e005c0f286fb0ea2315c3594017944a00561b7804d002e1bb424b801503e6079437c800f01d212ac264869d18aa37e479586de803f1a742654017803e1a0c00ac0e9001e005c1228014803f007c1b7871f0099007e1b7804d003e1c0c1b78e6900990ee60748331066612fc1e74263895637e200fc017003d005627784f509ee139c00a83b8802f003c07484ef002e0c341088a92802f13bc00b8ca8803f007c13184ef09ee29442e6426381d2003c122801f09de13d427b84e7002a03a41988333080a1732122c30d1909007e0f2836f009a03a427a84ef09ce13dc131830d061e005400f8b8117aa2c8c12280f70de21c9a131c1e5001e03a4642826304fa1d621f7c44f1cd10ee6074833107a50cd62558a78865f116c73442e794ee37ea0f2c00f01d215d40f2412385ee161a010ccfb040e07e45fc401f89323d8c38a87231b721c3a00ec0d904a5003e1b7804d001e007400f83150dce14f42778017066603a417380c306620f3c25d870b08ce1cac3bf84450d5d007e2238ad0803b003c00f84f509ce007419a8578803b007400780e906620cbc6198c41184a30e41b5833502450076010800f01d215841dc875d00390ee62fd85a880431584074802103cb17ec2d74021801e2ae200ec73f0ef2158c3c2400f89ce003c010801d03ca2da200ec331065e17d41f7802101d2003c00e86030c2e308c61d82230e9a1d142be83b90e7a2c541e980d90175185e30183ef0446166c3a64603865e13d427383ef0af200842fa8c3906620e945e88d5f04022ffa2fac3ef09ce13bc2a643ef8bf617d419a8021001e0dbc02686f7003a02fc1f78a55001e139c0f28b69003a02fc58b8c370442116c37e45f58bf61bdc007802109ce07945b4800f003a02fc58b82210c2e1b6a010c36f009a03a41988333079e12fc2fa80210dee1bea010c33101d20f4c26d85f503e6030c1998e8f004210e41b7804d062a180c29e86ae8c070dbc30145f5866203a41e980c306660f3c25f802108720dbc026800f003a02fc38f85f50d5e1bee39683e10e7117d60f98021066a0fbe1cf810c83e70cc407483d306660f3c25f836f009a13d427784e709ee07ca19ac0e90bf616c2010c32f06620e8c1d08d9906de013407484f509de139c19984f7079e0f4c25f802103e71dc47798014804303a4199833107a63a3c1b7804d0042005c007801d01b207cc19a83ee86df03a41b743cd830a06ca074c0e9009a0f342fc80e91c6e0132074c57f01d217d236cc5fb177917d62558793099114f638f86f70e6903a6074870b0af617d436c877906ea10e429e82868db317d4255857b0662125c1ed872b1c620a1c36984390c6a1a4c0df81bd0186051c6be83c90efd17d6074857b0bea1cb424b82870872295422d86fa8beb03a4255857b06620ccc71886d30c6a06fc06183d109760cd42bf8286866b10e452a870481d312ac1e6857b0662005c199801d0db21bb424b85890bea1b4c349833501d20f4425d83c90de50cd62bd84ab0db21bb42fa86d30d26125c51f86e70662005c007832f066a10e41d18081161a223a36cc3cd07c616243a886d904ce1d9a36cc3cd0dee15ec25583e3079a16243a885f50da618d436786250dce0cc4007832f003a1c7c05c87191cba0a1c55e874505fe17ec21c86d90aea08cc20583a3061e0c8c18e46e78dce0f8c1f487788f2715ec65d44cf81aa133a3c7c09d02111e2e1da83b3161d1c26013859b14fd014e5cc8053176917be06186b2891301fc085444787ce0f6c3cb43cd89de17bc25d84f7079a17345ed43cd89ea13bc2f784b70912163c1e68447021618046b08710888f17bc25b844708fa12ec2448603079a003c00e80bf0211180e27a84e7061637442bc85ed0e1211a2244c4ef09ea163c2f7847d096e0134244802109ee00743b887930616390c5248211177a18041868c7d05d60a6c14545ef89de13d42c7833106660f4457780d90c0631c4250879300990a260938288888f15ec27a84ef0b1e1e6c64f8d37009a0cc4199832f095617bc36986350d261e2c24b84c709921dc41d180d9088e12ec1e8478b9a6e01342558331066a1cb40de814700561e3c3c58495152117be69b804d095617ba3cdcc9f1a6e01341ba8331066a1cac2558e310da618d40de814700561e6a3c9c7710af61c7c65e47718ee21be41f187968f030bf418d477187c22ad23aecae706620cbc5cc8ba706d62eca336c2f5048d154e33683e10aa5119e23383748eaf2c7c34f470388b6113c3814735892e1d9a38fc499092e1c62384cc631e011c1622d84450e091bde2fd8a5309ce13dc7218d3101151a0e25f8aee8c5b12742e9c5c318d90596252830b02ca383a205c3090aea179a1bbc3091b810d1e67481a482cb15d4524415f9df218b4205414386ee0d1c575404d809a1c7c0a18a6b02be095c3cf875d1e022e820afc04d0e3e2bbc25f870902861e9475e87348287013438f84bb15dd01360a1877105e20c5c0a1877105e2013432f8625034a12743cf414382be))) (q (q (ReplayFast.packedGroup 6 0xb45e58029174600041bd8bba8003019c56a802d17960e3c0008bd100622e0402c804b17aa2a140b785150072365c58881e7196a14ec5c98bad045219c454182491645012e0168bcb0416080456a8d61170100060168bcb041608041038ad517022dcc5c9832317b2012c0168bcb1ac22f540008bad072a0e42000cbbb005a2f2c01480011745012e0258ad500cf00b4174404b805a2f2c1c7804b00622e0402c802900720cf45c98bc30646328c3ec8403080210cc504404b806232545c04031805a08045e5402d805a2e040fc803100962b540148ba30a1e00e469d8bad00ce2f0c1cf8349167e2e4c0c48323010e153c5ec80550a520cfc5918b1917a9019e0338349167d019e5dd804b15aa34ec5d68031005a2e040148ba30a4e19cc64b855907660ed45e8816f162100c61b2803116e6143c0338d271759019e01483d6809700b42904031805a0d3a017c0671a5100b65f98bbb005e00b45c9402f977603fc56a402d97e62b546b68b59009600a45d1837d073a0e6459f803100e2184c64b833f17b2077c0168b11055205c2016c029174600b40178b7317a215d40f1439d97e62b541cc8b3f02da35b45ac43998a5e0e642c18ad4873308145b983499b062e4a014c4ff15aa00a45e5839d06922e02014c029073219a45ec4399873213fc56a839b072113fe1028d8516e50e766c281f983f22dca1ccc60500510e462eb8bc2869f07e45c0402987222dcc28d834f19ba00a45e5834f17860e445b98b930646175c5ec434f869e2b521c8c029040e2f2a1c7c20716e50d3e01482e984162f2a014c029175a0e4456a838f02e308145b9402997760ba459180510a1a2cfc07b84ff0a52153c1a78365073a0e6456a8bc3005207fc0b88b8100e2184466a83531ada100a27fc6a505d30ba402a805f17cd0cf619e8b92871f0e3c34d42e985d22dcc27f8ad51a5214860ff8b8089ff0e7434d42e983f22e0417484ff040a2b5401d808489ff0e7427f42e981b20ba227fc20515a90f5e5d18367177500061d985550b2a148427f856500020f5c33945658aaa19ac35685648e470c2c7c9462d838a070c23e872a890f066c2fa8118883712bc20d43c1890e0f0229ec49d0a79141e096862c867700dc19d41d383a61c8a019c50700652b0e0cc8ce695730c1c7a646e789761b9a55ac1391f11011e65880468e170c0c38547058dbe1c1214cc19705312ace1fd84c68447088c18b47978f2e1aca548cb7f15212abe24f8f8495570a0c6a74aa79bfa197254fc4ad0ea60fb43074a93893e0f8c63b84ab1cb10fc618483f095232c6c11f8b208783122c1e0842c94ff0bd43d7473586ae1cd253ec45f199529e6096876a94ef128426b4a6b83020b2a52ec2f1093e0692112c49d068d088e32e8c5918aa2972110c221161e08941118b0494cf112c2ed479b829e1e6a52cc2f114b129763598ed91c6129662568499062e3e1432e809d18b206fc061810694ab11bc521460d88a21c6210fc60d043d11de25281b083ab31543248653057a11dc0ea462b8c5636aa520c14705a928f617a8f1e947715f45c741d5847e17da0e9c19703a6075418582ea844308941108b6e911f0a0c15f47a980ba01946b2425584aa19bc12747a7992a09123d2c06d10491e7e00880070171106618784188f3710fc6a44479877611e42044797848238c23c9c0d70d711e1618880d503851dfe2298339093610423becd7d07a61de60a3857b17e91dc624d8339077d1dae2e180968ecf113c38c476389521c623aece010eb3313c35e4753895a2a2a3a8c35700550ee6108824f18f20ee4117474d88aa091a1a3c2f1068d18860bb8621062d1d1676481bc8e7f0c142f4473d86ae0f422c3c2f119d2161a0afc49d025a057a39cc07d00ee008a39acbed1a291cc6048803d001d1cb662e872b85ae06d2393c05502023532391c4a109720c2c0d98d9b1cea2e440e38091001d1c7e29885eb0aae051238cc495098d1c560208341069a1c3e28b85ec801f003c62f44e9801e13a2385c00f17811c160078ae08e07003c53e46fd801e2a7a37dc00f154d1be60078ad88def003c55746f3801e35ca11cc00f04711bb60078e9e8b17003c2c546e7801e373236fc00f14cd1a5e007869685a7003c16940db801e036a337c00f0cdd1b6e0078a3c8adb003c2b64683801e296233dc00f1ce5185e0078e6c8c07003c73545f5801e37da2e6c00f147515fe0078cee828b003c0a244fb801e13ea011c00f004505e601b805702f2020a2bcc11518ea0b5c0d943ab85e212641d581a68a7b049c0d144f785ca0b6c15744f5801e02bc5f444ef96aa2b240b68b3689cf0d0479b85ec8773003c28a866e86eb029c581436f86de2b4c0ff8b7c86df082c1008ac681d3293477c893e809b0b3c18b400f86de013400780e908720dd4227877c81d303a41b7804d07722dc4398433185da0ff2074c4e71455003e074833107a6030c515800f06de01342778333888a39a2007c33101d20f4c1998e8f001e09e413086f301b21d4a277c36f009a12541dc873089cf03a41988f3e802b1a2433d400f801e1dac00a804d08cf12541f74369892a10ec51f8f110d39005600a800f1a6e11941b48762802b005438180250afe28fa223c499147e330435e4405893239a21e4c3111b4907ce3578241050d079625e84ce802f) (ReplayFast.packedGroup 6 0x139c39986db14a21e8a0d5c2d7009e06ac3ce84550e0e14dc399871d1c86095c08f875b0b861124193832d09ce103a29bc2d7009e1c740d5879d08aa10fc38387a31c86055c09a812f069d139e0ca863c865312f410581ca85af0b5c0d5844f0e350b5e0d5832905ad0eee2788432865306ac1dd84490356139c16883270652390c6448e75025e14dc7308091004601845cb45378956156429b44e783560c2c25283270652322412b83570dae14dc58683f709ce2e5a36bc4ab0ab1153629583418d821532168c2d114ae0d0423b46c18a161424391467186c200aa16bc45b05ad14de227872e89bb01fc08643bb888a113c3cc41b18362398409a812f01910b5e22787008363055c72f8e6103620b7c16b80cf03663d9c274434b81920712168c04518c20d2c39141ab8dba06ac25582d11d860eea168c6dd0ce206ac16884ab0a6e1da426e86eb0e5d13760d5844909b90b460d584ab08920b421ddc327065a0eea29bc327065a390c08f83bb0f3106ae36e8671035511ee25e86e6835b193436041ab809e1e8c02781ab0e6606b43b785370e0e12cc23d83171e4a0bbc3ad874900da1bd40598477023e1a560a4874488f7013c0d5873309660654196832b0cba112423d4537809e1e740d6876f064e390c12b811f04321d6a0d6c04f064e0bf40d68707094a390c64485370e2a2e6a29bc327030e1c545c241ad9c86013c0d58733023e1e74193832d035a112420441ad89661a1462c8cc28357013c0d586eb0edd06ae6448e43062a0c9c19481ab17162ea45cd8bc5009e00f425e8601000214dc6ab842b0b9e1c8c0e286950aea03242ea41ab835606b438a832706521b5a1a0c3410e45086617685c304320c5a375c4bd0e820c3c6448e4309f2071a373c4a501ae0714372c72d1cea02a410544dd865a0cac0ca84ad09b91b7e1fc815b0266347a36ec04f0e3a1b740278e690e391b7624a871a8cd3390c64480a90c5b39d43564449809e11243ce849b0f21144e064862c8893125422440c9819e032401143bb892a0eec20442d1865a0cac2638ab30d3a0b4423d4449892e1e2221ec30b094a1c5423b80450cd20d342898722882f07b416043bb8d0e335a027ce370bfa11241dd804f0d060cb419487610eda10f420b46db865a0cac257847a88930eec3cc868308921dea360c6d11be51a3e1968329065612bc3474677896a29da31ec32d06561b6a1ddce210c7900561dd80150811135e2fe84d68c7b12d425084d70c7a013c34187610bf21dcc1ee87648c7b19dc19480010c7a2e9a33bc4b5080d103625a840c89ab19dc360440d894217f426a404f881a1b7c02784490f1a12d436e8406881b013c372840d1bbe09fc375440d809e1b9413a87428433086420646e5809e1e542fc8e168dbb10e402784610db91b7e341804f0eed1b7637f87890d2e1c5a309c20b17dd11262248670880f1284269404f880e013c2508cf4880f101c36f86130dba1e8236fc6dd0c261a0c2298782880f013c3098683064e0cb419586dd0f421cdc24d8195096611ec3118685080e170436f87211df229343af874b008e2e6a36fc32709360cb4195819508f61a1476184088dbb013c6f046db896611ea027c04f08c219ea027c68308d60c9c194804f0daf2e5c2108000809f1a0c1a284e509c2013a309c6d7093634dc36d861305c61c0236dc43908c219c43cc46d78c2612cc2acc1950ab21aae3678df28c271aac30986d7193e09a438946d78d56074c18886d704d209d439d46d78d56074c1888ddf04d209fc36e46ad825e0e3a355c6ab04fe1b5a310c1290c411aae309870d1bbe09d439246138c261a0c35683dd0e521b946d386aa8d5b1ab434187290b220c9c1948b99174e34bc79a46ad8c261ab464f82690db91ab63418da70b220c9c1948b99174e34bc5d985410d5709a43a746a58cba3c9234dc4a114f9169674785a507511a0e3418d368c270f94309415f8b86057a34bc327065a12740938a4715411a0e22f867b8ba20002338c32d0652105e70084af082d0d0e1ab802b153635f41fb83f90b4a3d4c19e834305a519ae1ab8b0c8caf19f41df46178972128c26b4613864e0cac63b849f154518462eb8603818628aa2fac6350da617ca2ebc3570ef916561a08ba4881b1034238841081b7036c0e5458b8b82177a2bccc5918aa1e5a2b6c3350ad3324c53f45658d563944447455986560cb432b4071894217b2033c06700e114ee09784e88a43065c2bc8490866b125c19a451b83fe08145f044ff8f4a273a0dac307036913ee1f68e5a890f040474940ff81fe121a27cc0ff0e6113d607f873889e303fc38f44e981fe13d2007c0ff001d119607f84e8880703fc385440181fe1c121ebc0ff0e050ede07f86fa873b03fc37c439981fe1bda1c8c0ff0ad10e3e07f86f2847303fc11c434f81fe1bb21a4c0ff0b150cfe07f86e6867b03fc36f432381fe2b0a174c0ff0d2d0b4e07f82d281b703fc06d424981fe15b2114c0ff0d05082e07f867a840f03fc30b420181fe180a0fcc0ff0be9078e07f86da828b03fc0a241df81fe13ea011c0ff004506c60d781b105ae11f40e341718966387a07fc4f109f2013a047c4b91a1d01c63c58b0880cf014c3c583b6809f173c000404b88ca332a018c7591bf500b61888f38805338042258db0800b013c04780048003)) (q (ReplayFast.packedGroup 6 0x2dc07d8c0107c61f4c47845ef889e2aca077c49901dd123e24c849511c10cd64f288dd1df226fa016c21100590cc622b8812858b0b1407d80b70cd60cc419a83570bde12ac73384bb08721cec7ba87570ef21c4a19ac769066303ec33582c506620d5c2f7833506ae02dc25d82870af63a3c04c84db07a6122c247805d0e550cd607d83310cd60cd22f7c3090aea16241f88c7907a600fe01f8cf2866b10e405b8357095617cc36986350d260cd42f7877c8eb310e41ab884f0c061df2198c0fb0cd60c241628575016e12ec19886b10e62132c34e869f18b218943bd87590ede227c55e88c08eb3247455e8990866303ec18482c50aea12ec3ac876d06621dee2c483f118f200fc67980b904a60ec473f433189961a7c312833104ce265463b88be8eb303ec3358e4d0eb119ae16280fb0cd61da41ab877b02ae118c586834308fe0dda3bdc13f072e1dde1638b368ed303ec4108769102e205440487cb10260f6c5748ef88ed3208405b8a3f0d4e19947928a3f0d4e199435e87c88cd70b143bb837708fe1dec33587688ef70b1c5ca4777858a03ec3b487770ef61e0c23182c717120f8c4f688df003627023c1c34302ae1d523bdc43910f2055c1a14777816e39a421c834302ae0b1c5c484ab07c617cc36a8665062e1af417688d28ed31da435887310ee70094265476f94fe0f1c09689ec8ed30b1452f80fb016e1da4734476d87c60fa422388e88ed302dc72684570956132434f862504ce26a473e8a7f13251ab623186ac8a4b0f8c033435386ae12ec1a1820b01ba31ea1a8c3530a4e0d440288b830a4a2c941268bd68ecb154c5de47618ffe1e1c413475b88c61d6a3afc19b1d990b1633f82c517291d6e2a9867f17791d6605b8759089a12ac264869d0d3e1894522893f125a31dc45247598956132434e8a451142247c2b689348b6f16dc21b4397872e1f443df812510191d5e21c86ad10411d561638b8a808708d411980430afd1d4e2a98bb08e9f2fb421b474b8c0a361c0d744e182b2054c270474984ce09fc43746ad86ae1ab23a2c44f134113b61f683e313e513861c78c88836f0a2c2768cb481f710f407d84c10e0e1d1421c88210e7606dc09a8f75104210e41ab871b07ee172c36083a0836f12942e381b7000e312c1ae807709c2173a3a2c0fb0e87254c73441b7860e04dc41781b689c31384295834d074d1cee227845b0f7d1ce622789b8816b02b405a473785a60fe4363802a81b70c4406d4733889a132a05ac0b504151cc61f48be28137120404d472f97da1ca2395c6c70e5314e401547258d8e10da19ac3351eda28fa390c3f71a291c5e1f187b68df71a9c3328f248d0b056437d41b7836e0e3e0568684836b15d463c40fb871e1c5c3908e69060e10e407d8a4508fe1a740da81b3180224441ab85d709f21c4a390c495092e0b8c444471f9a4610da07dc4390e3629141ab869d01f51c767b28e688e37345c015471784ae0e3c38d8717092a125c36b89d28e2f0e3c2ac87168e3715647b287179c86322409780ad004605641b085390e2728ac0618d7c8e170c1c23f83f9036a06cc05a8140871f1c2c1c7884f082239a2386c497065d1c2e1c78537097a065c26084a51e7a0fe40ad81c50d8e10dc782870794a63acc3914663889e24b2208c495092e24fa1c7c38f0822095c4908923092e0fba208c4111e4a198c34987d3066a24fa208c4ab125a24ac24a844f0b861d9c1f18e430d3e047c3438411067224a42318bb08e0b113c3e847039c5231f418685590422065c7218c891e7204bc0bd81871c4602b4011870186c210ca37fc3db197d1bee0a980228df30d741d146f78b8636cc6fd46f588c6008c27a8e488d5b02640ac8a9a8a6f1b7c74a834f05a60574105857f0a6d0e3e2ac8e5f05be39840ab80dd071e1ab471f451d99fe37ea27bcdfb1972147215ac4f71bae0ad2150c2a11b261c8c2728f488abb157416446f38026001c0a040f581ea286c44a4323897e35fc19146ed8b8e080419e8ee71d3a0d6468e8055079e11dc1d883988bbf114c2e185de83a70c440e9421988a60ce410c46dd8c4a1b6e32f8f248daf3bdc79246979a52094a347c45b088d1a1605a80228cb31b2c19a449d892e1bc209ace43026a12746444657889e261a2b7c5770ade077a31ec5c30252353a00dc2830035183e6ee86d08b530bd40d34559860e3d5a1aac44f1439019e256860f0ea5013e09a80b506a90016027800480a7019c029453787623a8a1d5c57b1c5903be1d580ef01fa1eda273cc871be5127605686ac8893129430a440f8aba022a204c30f097e175462e432d9df2189434f87668657102c2ba8ea90b8e0cf420085470b510c9e3ab8a4e8357127c6338d38809f013c25581ab065a0cac73886cf0be50b5e32b8628809f06ac02782d70ede0c9c383879d08aa1a5a193c04f05ae1dbc19384b3095e1ccc3d18f4316ce1bd41338754864f013c16b876f03561d642f942d7809e1e7402781ab064e0cb424e82d70e0e049c20786f500da1d6c77c86270d121022207c1ab009e0b5c3838127093a0c9c196840f0d0a102622a8408881f013c2738a250e650b5e0d5849d009e064c16b873314a21e8c21f868e85af013c0d5849d05ae188c77c875b058638a43aa8193065a0cac25986590da6022c71985fb0f550b5e02781ab0326) (ReplayFast.packedGroup 6 0x1d0a0c4c4970171054e2be8286822f14c4162405786ae2d4c02b410f8d82152a02bc357097631a42b38bed0589002601980571baa002207bcaf916b605b45a740f38aea102c1548c50801300cc02b80f300122f5c17d8321061e12ec6ae8b83047e1bbc2af86ad1ee103ce02b803305f60c841878d5d170603cc74081ff15ad03ce59280f7177902062d885af07a614241ab835f0a9d01762d5843280231a1407d40098022015c01982fb00ba2944004808100aa338c6818153054e2cf40f340818066004402e8a5100120f2c0408463022e0ea47bc8caa810300cc02b801100ba294417d80810a5216842a7810f0a1e08c466982e119350206008824d06dd0176008805700660bec02e8055010210d4004405d80ae00cc045805701e60b2419580110796015c0198a3700ba342c1d28439069a002479d81ba81e7015c019808b00ae004414784c101e606242c2824909760f141fb8491092614045de4189859216141e585b30a9e346c272810f0a1e2b7c63f84f91cdd054e6638554822f118c02e40f380ae1d92008c11700ae00cc07982fb011605f40c48edf0021045e08b80f3198a1e7c25d8f1b006a0ec439e8082822f045c2248032822f015c08b85290b1e155c707411799b6342c02b81171c1e08b4337855d0041045e66d8d0b00ae00cc17d8a53094a2ae4170831d0532172a02bc03300ae0a3c08b820501cb039417d84bb1c52084418682371e721c0c01f85e509220f141228a95036e054c392420599421c4429a858301e500fe10882fb007d045e0198057051e045c1ab8c9f18fa0c341088f39040a122c1fb8f3314e615dc1a48e8c840b12ec15b80e5194e10dc2dd8c7f040a0912147c027051e07ee2b08774822f015c0198ef30066015c64f8c7d061a084417d84c10aa629ec08b8a7305360fc415281fa822f0bec186821105d611b408b42b789763284388858d1e9e34fc21b4205994e1a6421b41178976081411b85bb022e173c1af842e83f713042a9846d09bd043e2848efc81330b9408e857e80bb0ea41d1850d19b1015e01985fb00ae07ec019805d056e01541ab84bb05f6294403e846319c6340c7488099045e376408782c318a610cc16f833b0bc20aca15bc05700ba015401982fb090e02047aa8009006e08cc117831b05ca178415b405d80ae38e401981fb018603b41b7805d08720f341f183ed142a250c24a86ae879b1bac0dd405d81f232ac232805d0a1a350a076cacf03fe2de202bc0330bf600cc0fd83570ab6118c07682a300ae3a4c66242a386ae15ca076c2fb01da0d5c5f68b53097616520fdc0330bf6154c01985fb0aa212ec1e6863903f619cc1b741fb806617ec1e6863905f613040cc830f14a203e418d8b890a2e0a8c6ae804108da07ea18dc30f14a20b2418d46739ad6093402f80988cd7139464045978b2e2eda1e6c03305f603cc008c089198a00d4042801100ae016c6b28d7d079a3c6a31cce8314a2022231bc439050d18666828e428b570fdc2e745958ace0f4c38a82c50a520e922b9c4bb07a62fb469284368acf0d5c6b2455b89760f4c1e88d33075e384a2aacd03045d147e21280008a2f12ec0e3815b05a511963a080f9012211940208caa8a2b0fe42bf82368a032444734403f991e00fc11844df8ea62e6459d84df159d13d610882fb1bb6323a246c48d046d13ce1e587a687e308442b98085007236f21eac3511872165c62043518b26166c61d419b833618da162c55b0b1d07ee655855316f22b3c0fd8b68855f0d842bf405d9a06017438042a7846a145411742058976081417542379e660baa102cf33085a10c41b08ca681f7118c3a840df8506049414a408d87160dfc57640338066037c07d80b7011a00cc5de83e302df0fbc4f640df902e113c07d84f2818f113c4fc40b987c21e1a046c03301f602dc04683ef102d023607d808d006602dc05c84630e62157a05cc67f011a00cc3c686b10e622ec2046c0fb006621e40dd4051874200ec1d44033806603ec1628237055e16242ba82111a821b842d5879f0d2d00ce1628237055e084411d866b06020a3407d84130eca0d941ab8baf06a219cc33a86390c320234028803302de1e0c06f882f08c613d434282a6806708745ba822f00661652046c1dd1d562dd41028ad680a30c0411882350dc2077405c8b25011a014406342af846e0b1407d867f060206d41f881dd19e6162471a42378eb6164428b80fb0cd63d8c162821d046e0abc2318047174a15d4754840b06ee2f4c2e3847f0a02100419e851f06be2f5c5d785550ace1aa466a86c515ae05fc39442af846e0b143ad832b07aa145a11bc2c50a2e1d6c07d866b1ec60c0400685750f12118c0bf8189030a0abc11b8e830e5d08de1b08236855f397c73082df0d7e0aba3c4c575001a10e47b184c108da0e7c55d82868eb7145c3ad867f0f051c160be8ad68a2f1c145e280fb0cd6145a382c7050f121e2c3c6c2c5105e03ec25d800d06ae01f427a80770aea15fc1d886e107a11e2e07d866b104213ca3c4c67f178a19ac227880304d220ca3c1c2cb17291c1607d866b1ec61cec734451780621c12023c3450a2e011a11bc08514e200d411b477b86ae2a6a3bcc4730ecd19ae018866a8edf2a9c18b476d841638fa3b4c44f111119ae012866a8eaf099c466472b87da0f8c47a466b81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c36982a30c6a1a4c1e64173855a007c512817310ce0b8c48a4173803e289415683e9092a222420884930bf602dc6b88bbd023e15e430d84c3029205ca1f4ca25065e39a43ac845710fd0f3625681bf037a131c061814707990f4658f86aa879b10e476f42ad855a0d4440c439998061f6a1bacd0b16d90ab6156875910310ade2fd84a51ae239d41ba42ad855a0f8c00f8a250e762062156c2ad0db2007a156c2b70006206422d82ac87231f5c52687f8856f007c512835704060f8440c84390ab6030c22d82b686a3116c22b888085f70f841f187c2855b0ab42278868855b113c449825f10b909161c88840836f091407581b6854f16741a840df85ea037a0dac43b0ec5014651284088087104c33d403f861206d2019c0030cf5007e17d8051007e0f4400f84c1054e0e6425d846d079a0ab40218032855b12b415686ef07e10ab61fe87d304b625fa021c30b098215d40598707055a11dc11986f30086146408883f90b9616d4218439987d20e62216c3090aea17b21f4c4ad08b602dc34784c707fa2312153c051007e21fc22b83211cd1007e00f82fb00a200fc21682a708f611941f48f7c88cb207c13389a8885b10b422d81ba885b21fc1f484570f7a11ec223884087a3007c17d8051007e0a8c22d83d105ce39a21e8c3e704d226a2151c87f07ce223201fc2fb00a20f4401f82a3085a0f34256823d092a1bbc1d0865d1e4a096c4e982ad12fd0f3620884ab079a0bbc176890b055a2482216c399016e08f21ccc68f11450a8e01f83d100a20bec1cc82a3142a09a44d74399922a250c20881078afa0e6201fc03f08f602dc08343d180a20f44426832104790a8e24a844f05450f4617d805110ce0f44001825b10b50f4623d81070932210215bca2b10a5015e63480570a621cd2028c70d00a10a1e2c38a0c80a3125c00f83db00a222047344051892e014411e884f1cd108f63ac817c820f0d5c25d80d718d20f44397857b0762082c143807b08720e8c020810680a3007c1f183db05f601443dd847b006220fa028c2b7092e007c1f182fb095601443da80d708f631a441d857b05e238b2028c0510006096c3d9405186ae035c2b38c690e5e15ec2c0858502ba01441b7802b058e08f459542b7803e0f841f187c310de0bec23d8aa7056d100e00187f287fb15e434e43f192aa0bbc1e6c45b15650e4625e80d70f26159c372437586ae12ec1858a531c1e0dd473284e3040e34141c885b6878312ec3a742fb85f621dc22d871c86eb383c2b58571094a0ddc52984bb087a1bb217dc01f05f60f6c24b83748743316462a81bf018631a42bd85f686eb0dd4197887486eb0cbc424887902fb1abc14380c302f90bee17d8877133e116c1ba8003102a09744b5437588f6101446f4353901204fc1ba42fb803e0bec1ed83e30e1a0d4a1ccc45b050d0dbe18282010bd10d4e24b87b910ea035c23d856718d220f42bd805106ee215c19dca4d1bfa188a028c63700a10bee00f82fb067612ac1b7899f125627cc1a98e3286df007c17d833b07c20b8c499433b89da0cec4cf89f30956098c1a9c6d30d2618344f6433b897a0f6c1f0849713d6207406b835700ae31a41e885310a720f0218ecf6509610a8e31786af028e030c15142fb90ee0f8443e42e7892e125450a401f803e1bbc2af42ad898200cc05987070aea0ab211bc499092e231200fc2e7046e157c208845b0af2007a156c2ad08ed0b9e19d855e849b1d9c444423785f6093418e8003046e1fac3da82ef05cd0c7625e86e7063a116c223881911890c7641d84990abd0bee17d831c8677125c190c49511110c7600182370abe125c543431b892e092217dc0d7097a1b9c27b82fb0406210217dc499197a15ec11f824107a635ac593429b841e0a6a126c24d046e080c40a424d897a1b9c12682fb049a0c0e22d8404849b093443b8857092e12ac264869f0c4a293441e847b046e1ee217dc30311bd093617d82a70606237c24c824c8607125c12642fb840621da173c45b07f90b161778316847b08f45fe42b78d7a09a442242a79ba200ca152c84f098904ee084810d01a6021a04dc4bd0dbe026c05780a90192082c0e2409b897a1b7c09d85130416032404d429b85ee064c141862a85331c7c218428f9ca6100a09dc303027606ba028c35701ae0d4c1048050849b116c124c4ab05cd08de101823709ee21da11bc003046d091612289a704ee2542122c26b04ba25ca11bc27304ce2554101c4970abd026e62e82e101361cb20dbc27f116609cc4ae40f3873211da072c4bb1b7500fe0018f5a805735ac654858507a5000e01980f300063752004c30d042219c401584f3199d000e0db80f300661c0c004803f00060392004c03314a200247b180091cd210e441085d71ee907ee01381fb023103ee19082e11e6103ce101803301f60bec78a808b05c208dc2ba80f3046908de10180fb0066081678a82e105f63cc2101c0330bf603ea0bec57b18d103ee0048953006606dc07d8d5d00122e0c528817d06ae118c1028bc5179a3dd410187130e0a2e520bec8211cd103ee6ae817d040a00cc0db846306ae03ec0108d85074103ee17d8319058603ea0bec0090aa2254c2a987610a8a2eca07dc50306de01dc03e817d0a2a03ea102c1b708c60d5c25d8a37040a39e4216420589163a3a0dbc0090e76) (q (ReplayFast.packedGroup 6 0x262426bc5c3155511de2528c6308b7383c6c88a528863084c6fa437588c63b7a14cc971014e2392129c4a109ad09061ab84db14f908a63c980d70f5216fc2998d6483f70f742a083d306ea30f2026c4b3145617cc06186d10daa094c326866503d6013415e41ab860a17a42f585c90b8e08a410385b10a5e094a01fc03f1c0e06aa01fc03f035607ec78188510bf6102c2ba8241055621c2120c5fb081617044488615092611fc22488430aea0a3477c812d0c46189c62c86890b663ba4732850b028e31b420088950b6a0a620fdc1ab007e3bcc0fd8851007e3c0c0d541fb90be21b401f888b035617ec448879b112a12cc0a08843149a188c62c8c550d6609042fb403f83f621ec0d5888b007e1f04036887108623c9432e864905063ca2218c1ab111600fc3e0806d10e20fc643d86d710a100fe21881fb10f60fc401f8843013a2aba218c87b10be0bbc0fd823b08620c5c32e8c5508b510c643d885f05de35a4428440994de17ca0fdc86d04c221ea0d5c1ab081211dc21884e510da07ec2768c9f10a113b618682111e720a0454e81eb1e5913960d584770f8209ac44b4431835610c2241c30d1bd911de2048a2503561024445889710a2139442183d110be13b41868211153a13c4241870908ee28a2278cf39000216ec34c44ed912e099443644e583563744218c85f04e2225a204c1ab08122a3c3e04409835621ec44b8409086237444218c9f10da346435e44318356225c13a885e881306ac2048851112e21ec13a885f112e2ef443d8dd110860bc425985991c59102630081ab9c4206ac204887d10c222342188a4b108910c62048861086221bc12d887c8863102443e81d310a6291432e8430881309ec1388856835710240d5886f04c221f2232c0d7021106ae20481ab10ee09a443341ab881206ac6ef846489bf117c65544cb9a5a069a204c40909961f0c13c887c8997102413d827d0f7110266d38ddf0812369c6ef81ab10ee2104797884c8813214c77b840883571a0c0d54433885e10cc1fb8c7f1da9130e2cc8bc8890f0a7c6a24477861215dc28585ec835706ac23b83dd0a822ecc243852b000112c66118c3507022bda243c3090a9636042bb8070835706ac25884870a8215445d941ab9b4e0364084809d035615441ee8f34835721d441f81ab109512c61ee83e50f75121e43a827f0f7511de43a826910c9119623288630e921ed2232c26904d61ee222dc1e51c0222546d3886a88b31164469812911e11166092812713a50b9e18782e687fb14fc2d383fc88a33afc700414d829a31aa191c1d9160906de0db8806864327e42e18e4e85b70b9416d82b286071fbc52687ca85cf129473a83231c850a9606a8ed30f09091673a8618847b007c33d40d181a6114200fc20301a20a9443b801f0006216c13987bc803f007c152820306420a9410180d110ee39a46fd855f08ae215436a8665047a1af4122401f803e080c06882a510ee0b9c1f8831d10b50b9e152820301a221dc0188840854b0a94181800305cd0fb617782ed12c50c0e00f81e506050b9e10182e705c6242c18ec2ef0edd0b9e00f8c9f01a2080c49580d108b60c72151c3e713c5093617782f1116900be06c858907a6359c017825281a30b9c10180d1111a12ac15180030f7a216c1f68e5b10821bac4268a4504990a8e173820301a2007c0f28889092a08f400f82e704060794378884c847b080c426823d05450b9e00f8c9f05cd0dbe4168e5513090b9e18180d104060b9c4a187e308b60fb43b942e781a20c0c22d82e706de0fb42a9895304790b9e1b7855305ce08f21b7c6cb09950c0e00f8203095603641818e4308b6047c1b78719021601ac0bb861b148a24fa1b7c01f0606390c08f845b06dd0c0e10182e30606228a126c69d0956080c12642b785e60a0c0948f08854b327c00f4203803e327c3868203054a212415b80030f6209cc42342b784061c3400f8459109e0adc18d42a581a2080c386885304060a9222cc853054b0f842558497004a0a9215bc3db056e212a228c075021510c61628860881321f435e884485f71024524420384061c3421882fb093910ee3af8f3c853312ec14c44318d9612b424b801f0992293c26383db0872221c06c85d684071c34218849704060f6c1f1823d0f7510c62568497148a007c34e84c70b120cbc1a844118bc22ee2204c09514c50346779801e8197032c068802287fb162c39143f1816600fa1f4c035010d0f361f0824886df1a8430f817700d634aa197c0d918d1020606c8589010109560708eaf0ac215dc0138a81151a07e40688254856f03642c48c6881cb12ec0728cc909220dbc19e835f15110aa62fd82ff081615d411a82a904610ab61ab81bf037a030c0a383d30ace13c41e042ab9d52171c19e85ae82fb0f6c1f187f08283294c25284bb056e35c40458e7508da0aac0a08d051e0a34f2083c2e11461007e00f86ef055a007c1978866803f007c0be80b70dd6041c0be89531d8210420bec2ad020e000c19787bd003e1da442d817d10821b8c028884c82fb12ac72a81739486188a083c1070dde0ab400f8a25020e2454433817313521164258417382fa11444d74107803e28940838411020e12541568889020e05cc173857d02922fd2083c01f144a05cc15683cd1286041c42643cd82e60ab4197888d04c6) (ReplayFast.packedGroup 6 0x6ac0158a97022100ae17783170cba31542f881e50cbe1894091823b0af6025c0ca80d718d2394c5318b6507a616fc476802b075e0d7c1eb845d040e080455284210731079617783170cba197c62a86251c02285c52688fc835715e404b414181e6143c01f40f381e624c44f8855b012e095c1e888e481e7025c079816b04ae01344798f2f128103ce01f80f305de0c5c171865f11522c7c4a040f3807e096c2528097032a050407980d9035503ce0ca82ef012e0c5c32e865f0cc2315433c860b1c020eac4a0894b0be217cc4a3857b08ea129c22a83fd1c160cbc7298d67076224ec2b080f3013a1dc20a0c2e31235044629489b0803b162400e40978222025c4b38141131206542fd82ff1b5e256c781890f096607b414182bd0c9a1b442fb857b0c9619042818501131a22ec72984a51ae214ec6444141812e04440b58971009a260a04bc1950282025c78185fb05fe36bc1f88ecf03ca07c44d889b70527029c111c28309ed07c61418d110c96372a0f2c8a91eb2232a04bc141012e271c46c81e513323cbc11141e584b6271a04bc14105e607c404b89f711ca170c096819305060a5426b863f13f607944d2820f0ca5025e08881f10282096c149816b009a284c04b84f116ce285a149c1110526232a0f8c2f3028209b44fb893111ca170c096828309ce0a520eac6dd1df10506088819506160b747218c890a7601cc0a085fb1b5e294c7328f0503e207541f8c259133107560ec851b15b905060a0826d138d050608881d5012e050408841d58a6204420a0c2f31912390c054816b0476083c2b8862d0b0605444984097934a025c4d8411183aa06541f8803f1e06243c0a4896713121154088866d117504460ca83f1007e07544c484551e0617ec2528d7114a63cf47828111028107560ca83f103aa00fc78184cf11b224944ed82f70a9d133e01f84150246188c3138c590c86362c76d80de882b3d1445441d5807e17ec78184a51ae210545298f051cea047c2e08d0503aa154c4ed41d585e60a0c14a863f0c9207546da891a83ab083c0ea40f581ea133a2a9c45502830504267c46915522d721f8c3f1099e25c442f88bb12ce142e792865d14aa28f2267c3f1099e271c43888d90b0e276a267c4cf07e2239414189f709ee0a644f844db893e1592267c3f1058e136c09f8f2114c20a0c26786da89b7210c00d8890899f0bcc3208e250c0d120e09f8f21166d0fc61f8885f12ce133c24181e508862632267c3f112ce25c426d895a8907259c4b886d7121d0fc624183f1138e21c41d5892487e3120c1f8855505e60c5c32f86411e8a0adc4a3448388f619ea0d6c8e50532127c0d441958aa6142c4ff8195035a38a416189bd03da19ec6ae8b76835b154c28589ff112e06b44de82e3129a133c0f284a71442112c22883f3143d06b62c78897029206b420b41958aa6278428589ff032a263c179867b14a225342598dc9090626f20cac55313c2225c4c782f30a1627fc2c689bd041e06542c7ca25129916362218a2103ca3d144a641958506065470c8db48b1713dc4db44eb89d61ad22c1c9410ae30654259865a8aa7142c2b88553144a25c22a9c553144a15c22a9c571193e154a2bcc09b0cf515ce528867a8ae309c428589710ae215e471482c30ae515e61388967121e150c2598de50b8626222b9c54312b62e3451b8a3a8aa7142c2a9421b8436024c266457184e23b5a2aec01b128d156e171803e8aaf3d144cc412382462934509455585c624c22a9c25f1349153e0a4874c8a0f112c07a44d78a0e1a3428043ab85de316a167caad059e37aa1d1c8bb0b0e262216ec30b193106c61ff804d02a23cbc0d842ab88c60e8a0d8c03f1ba223640d88103115106c62ba81b10556102a0d8cdd111f237cc3688c910c160b7447e8575036217042e485c70bb20cf47ae41b19ba223e42168481036223b422985450bb906c603f846306ae16920a8c03f009a374436b83ab093e135c7a184d7036201e40a844d785da246c4a38f070c7e135a0d8c1cf03610eae13088ca8497098448d41b1929629e44a3404d836200fc026826d12ce095c68683ab1c35088e64f8924809b09b41418531117601344878b670f0a29044c6404d85da3d44026824b04450a4e141829311522d9c3c28a4111f90a4e1768195096637cc32d86cf0c823a841494531894a0c2c0d98c890a7601cc70641b1807e098404bc95b0a52129418581b304ae26dc08f89990936170c55580970c7e26ec62a81b11d7114a652588ca89b7129418581b3023e0a0c17682430c7e136a081c15101ae02c403c8102854b084415241af81a6040a059c0b3060e06bc09785590b9a040c218851581a6008a1ffc50b0a2a146464f83ff126108be1088c79045e3bfc08143ff8966084418489ff0c02150c6f98de50da2170430585e70bba15dc4fb8ead07fe30bc6a18c308a33269413289fe8a2b25c413889fe8a1709ec28b85151ba209ec4808c9f0a16253228bc2611379055606c848882a328bc3c982e102a2055411c81f91be9145613d826d131d116e300845a8a2707e4081450f9e8619ea285c2f1075712cc1d5804c801f003c0c74503829e0b7432784168a030bd478544f785ea36a42e18e96854b0c4415244f380e6008a278cdcf1c0a135a276c0d31e8d135e09684d689cb04c409c802289b7))) (q (ReplayFast.packedGroup 6 0x130431786af098e051c061869f0c4a007c4f98375149a27e44f589730672011c3008ba48173036c07a848f03de113c05c89ec83df036c247815283cb0f841514191809a036c0c8826908ce25220d5c44f04b624320c8c04d01b603d4499848f0cc6054a09cc257003d036e06d8467132d003e09c80cd001d0606231819081b708f402681ab01b606040408445089e26d4256825703ca113c22b8439058620bc4d5819102720d5c37a80cd0ef9079639c844f0066231c40184fb12ad036e0f280da835708f402681ab03ca07bc3a241f18742188a0f7c44f04ae3cbc46341e5889e245a0d5c23d0303095c11b8e6881b72dc448b409b829e0c92026c0db035608f40f781e5144a040c04d88c109323d0c4d18445049217440f88dfb0d9e18944a882f7060a267c05383db035226745178793009a047c03f82df001a363c0c08c4483e337ec36986930956269c4d08e1107c2267a0f7c1ab01b608f40f78573132107be2b9803309561ff44cf83e312a2396c12b88c083cb28944c841dd8b7a0a2a0e5c44f1385070e0ab88ce835b105c32885dc835706b40d541b1888a36da0d6c793028e12ac2f986d10c9a105a0d5c23d0ae600cc7ad4169889e23820abc4450809013651782e10f2628d46fa804c81c312a40708dfa81b7036c287823c81f7111422788f681c31b446488e090f25026e6318e2b015e02a404d40db81b603843fd82730066253a070c0db01c208f412b8f6307de200a070c0db0066038407ac2570479038618a8f7304e62a4c4aa40db84ce036c12d80330fd9036e133823d00660c540db82571ec639a433d8439060a055c410875106ae1dec1a1847f07750356700869112e9025e17e8c9880eb023403a40078016001c0b4408d812e0234258409786f20e141c38af080eb089c57a4063976a2f1c1bd8b9e805f01ec03a8022803b0074184809703560664017821107920354188802d151a0ee412780e1016207e429a80630ade036c2438ab0805f06ac512802e805700ac34881da8193199c3c9402f803a06ac6e88097005e05ac18480f5035a15d42058377053e11fc23e81af059606c407d80c905c208d4055820b023a0d2a064c1991e720324109820a8193047406481ca8363362406087ad046106be0588a7481eb00740d580970c0215d40d785c70b9203d207dc16b0ba211a407d8c18835f00bc00e81ab1ba205ac04b8601035e0b2c2ba8309127207740d882b305be0b941428235019202ac19482611d8906c604b801d005e05ac3008dd1035e0b2c2ba893903ba04f400981ef1bdd06be4d288cb0b0e26da0d5c097003a0c240d581af04223b8c1868254835f06ac00e802f020e0b8c48d8265129906ae017801d1ba206ac171802e835b146413d8516835724c44548587128d025e04b8a25005e3d04017801d012e374420a81ab061a0a0c2ae82bb03d62a720d5c097005e06ac5128f408357007404b8dd1005e289420a81ab0aae246a0d5c2f51e0e3d143118d9d128103ee0b5850681eb035c200833d0b5a026629683d2812f00bc04b816b058e05ac09f8483166e3c3c46c402f803a03d4184803f005e17ec04080fa805f007407a8575005e0262091c073019f118c37c4099803a00fc09180cf134a27dc04c80b1134a040c0a689310a0627ea04cc01d01ea27dc2ba8309046608d404c81dd1262140c4fd882f022304442bf41959aca0f4c21685810b0a08020a8c575105e07e406983611ca635942c0858507ad033e00e803f032a040c1254099846608d40ee82e1042608e40e381c3090a033c27280988247007407a8575005e007401f812302060542091c01d1ba20654091801d007e37440ca88e5138e27dc09685c305ea27c407a85750466075c14b86450d161dfc26e89e8832b06c413089b082a324c44a08151124903d61ff803f01ea022c1618d0881eb0ffc01f80f50586007462982df061e38a40988823156a05342e88bd10ba206544a689bd1442140c50f41958a8630742c98a37183d0536417814d00e607e20a6c0ab105e1a146ae84ed03f104c618485e1156e0ac4159822d026205062188023022301cc0d740f5803a0ffc07a8211061a03643888ccf00b2042a07ac3ff144a03d404e8141003a374413288cb13320a0c2c540f5803a0c2408883ff144a03d40a0c94d137a3d644f040f5807e00746e884dd04ca232c4cc89ad0506150407a89b6820f17ec04581070551048e04e88e513ee088c4e3411181b208ba07ac50101e738142ef409b847211fc23e81c7038a0b7c06780c9076e047204bcdd10039013603c8238803b025c0ca801d009a026c78185fb1312243c20788bb024e052477d409b803a01344b882e3121e06ac1d1404d803a260c04b8195007e02040268970810317ec59e402b895e053200ec195012e00ac2fd8b3d007e0074781809b0246188c62c8d8b010206540158f0304b2246a00ec097032a00ac78185fb167a00fc20788a902923ba4319864d058207ac00e84b31dd218d436985f70c661934160823f1195026e0b18aa908d217445ae844b01e900ae015809701e605044f88ec50136239417b81111a8e06b2088c0970136239424f82990c4618a43138c550cfa182c2f985f108ea15ec06b8c6914c616fc1e989e9075e0d7c22e83d70bba15841de837b077d00ae079814105de0c5c32e8649032a) (q (ReplayFast.packedGroup 6 0x1f2c45880bd11be0f8c0528b0a81df014403381bd027203bc139890b0ada241209cc1bd093204440b984ad00ce080c3f686fb098e10e43f981390cf5080e0888173037a019c36b833b101505ce0de811102e506f602881bd03e209cc32c88b483e309cc44c41bd82221f3c02887c5037a0f6c3e6867b08c6175a0dec4ad1ec61ba20b9c05100ce05363ee80e10fc90446033814d02be05cc470896d18ce04420b9c44f02e506d64df83a1138905ce0a6848f1cd1057e028806703e105360af814d1e5e02dc0da820300ce05cc45741b5816e06d40de88f102e6111447b86fb095a13241ed85d711d506f625681b50df61d9a0dac4ad00ce23540da8147037a316411741b580ce235446984ad044e1bfc0da88d106ea235a117c69d0ecd089e17783fa84471bec5274213888a27620a6c051035605340288213121a292c49f421381c2014403381ad889e248a0d5c0510bc6014403381ab1139057e0288067087202dc0af8213035a12b4263869f0c4a0802109c15f087202dc0288223113d0806088896d1df2257a088ca4d022227b409689c082bf02dc21c8201095a131c35386651e4a057a100c43900a205320f8c89f035b2474070892c835703d40bec2ed09562aca0afc43900a20534256817d0932057a0bec4ad00ce23543658718800b054c0024173895a05f20afc4c70d3e18940af41698f1e16a20afc78f1a7103562b484c880bb0a0c28e405181aa057c2ea8e6119120c2c2528a49012a390c0978e750332019c26084bf00a20d3c351805d1b2a116c52985a316c9057e33480d481c33be4312869f089e1de40af40d581aa05a433d8a51193e038425581ab12da05cc72e41ab84e6099c4ab40e1993e19ec52880d501c2200c3fa825b102d05a606a80e10fa222dc64f825d118d03560b484ab065a03520b4c1ab0cf629440b48b708357327c02684ab1c823c920bec2ed156503860d58c9f01c228947a1804d02fa261c4da825b13e905f60c98b6b02f906ae64f804d01c206ac7a188f68357380436a86651e4a06b2070cc9f009a038477c86250cbe06ac792804c81c3289464f8f4301c2238c464825b117105f664f89a102fa3a120d6ca2511c106ae512806701c206ac64f8f4313de25bc14d89a2835701345b389c482fb34444b6414f829e06b207dc60f1c01035664f804c8137053c06a4067851a019c001804d013605f411e825706d2229204dc28d00ce05f4001823d04ae104c07d833308e2026a0bec499051a019c1998002827312b426485d702f9019e11e8257193e04e403380f5032239a2033c13900ce06ac10141ef888a195a0d5cf2f0272019c11e8e290301019e2028139116e1254033413983de04e40f88c9f047a06ac18e889e83e304e464f81ef01ea07c417b876e83e308f40d586631cd104e664f81ef040207c413a81388403327c0f7823d040207c60f78c9f029907be0f781f1063a08f40d5848f046907c679781ef045e08f40d584991cd21ac419989f5095a27b40f88a4c83570c1416181aa83df07bc109822704ea23ea109cf2f03df084c11b81ef11c108de24a8213047a38a411ac1691cd1084e117823d042612b411e83271c5227b2117c44f0809089e24a844f05de12b45594223895a1b2c26342139c5227e2002cee9000a1aca101c44f116d05062278140840338a433141ef9c5208f20d7cc95196a14bc1d441ab8bf60c7a0d2c3031029062e22789ec8303113c4b6414d81ea39a209bcedd0d3d04c601c8abe82230bdc24c81a480bb12943518722803f0174217400f84220c0431d40038cf60444007801f0005019e1f788b6803f0204101400381b6007c088800f04060b0c17c80670006314c04582df05c204c40d7814d0469019e10182570586125c0338189026e060452683ef1315060625684970c46189462c869f037a3004263814707b610e40c7807f089e283209bc1ef1cd1019e24b85250312319c1c8401f801e036c026849703120fbc4a4400f8222007c040800e80af0fbc478400f8222007c03382c3026e02dc73482c30872081c0c0807f001e015a0b7c44f02a3115c506414188ae25da09bc82f026e38ac05480af09d21a14039818a80cf007c0a080db04ae02dc0018067105a097c2014067895a2a2c0338a9f0c621cac312836e8283044406d804d0282007a03cc07909e5050604084ab1286098c36986930ece24fa09cc44f1291044633d814102a2036c00f8047027220bc182816f022200ca0b7c4970a4a05bc1008305095a06ac22b844f04b625da100c49703e505be0f9825b1edd04e60a0815101b6011c09c816f016e08040f98207889e115c5004201860a12b400f81ab80fe00342fa82ac82df099c12d840282a3050402381391eca007c0b781ab00660544358807f032b003419541518d5e030c2ba81af060220bc0a88195055e08d20d5ce69089e23841e8896c82df3d940b74141809a036c0238201003e081c4178213035615d40d781510281084e00f8207060a20bc10981118aea05440d781110469084e09c825b088e2262103c00312050806026892b0cc620620c8c44f121903d624c84951149011e06d80f50322011c10088ff06aa12640f9420181b603d4023826911c63e0424c815313f9011e06d8261008d07be22788fa818f126405cc49511f5011e0c880f50172239c0638499095a) (ReplayFast.packedGroup 6 0x92422788d48173001401280579ba228940794025804a02cc0024025804a015c44f88e7016e237a02bc025000a0a9446088e70312237a012c057019622ac01280b905da04e447d40cb80ae00947a18b6b11fd015e01286d7004a015c00282690206226a02bc005054a228c2558222804b03d4012800f91b623d424b800f0666000a007c497000a003c73d88ff105e032c47d85391cf623fc522869d02be175c477402581ea12b402b8025149d02de1f0849c80af02dc02b40f5800a001c45580f3914603d4074c3e10abd033e26e80d103f102fe21f8e46815f0b942434097895e1142046c439011901f61a88ee4801f02c4007402d833200b2034c0db1331000e146800280cf046c0ee4065815610c202fc1990e6d017625d872480a312cc2fa404d86120ad200ac1030009001e152804c800b0054003805108ce243400287f5095a019c4b2807d0bf625fc24b852507c613244ab869f061a189464d8a7f116d00560038467000a014448684ad0d9606444bf4005800e0144233890d095a019c4b2807d000a3bcc6e48956800b001c233898b00fa019c00288b712fe044400a831a800b001c0288467121a001421c81410c2207ba002c00700a2119c486806712ca0bd424c80eb095a1d1c06784c7024204ac34f8625034e12b424c84c70d3a316400240419e0a000200ac43900ca0502003c26f00fa119c00380151de609644014015800e119c1388832800f01f403380150872017400380f300d201fc24480af0426025c02f804080d3005403e805d01e61114074806702a2001c21c82dd1c863224779853b1af601cc020c1d9158a07fc5b0400780fa017400a843900a2019c17f85fb1b42001c2278f4b02a1001e03f8489021a024405f803d00820634655800680bb005421c807d00ce017409b806580fe0bf40cb8e431cea322421e8477025e02a4274806502f60c6415082eb0436032c1ad83a700d214bc1a040659c8604bc64484e9087a01fc0c78065074e0d042758e650e4504de00a816f00fa017403382dd1c8639d4644812f09d21544039813702f610e412f844f088a03a40be8457135505f6065817389760d84219415188ae273209bc2fd087233b40c78e1d03f9048e49a8189122503c64e580db0312274202ec0f300ba03c400a8123026e01fc1798499148a188c265413782a212b41938206824703cc13888fa80bb03c400a805101e6115c49b807f05e610e402e818d023e0a0c6fd81d91e4d01760a3805c81e7113c00a40f1802a0144033844f11aa248c4ee84ad064e274a057c07f08c612240868091015e1a140c6853b02460d741a685490751017e02f81ae819f12b409b84c6818f2f9451c401580fa00542fd808b02e606ea00ac67b00ce031c7218c89023e0274067801501e2125c13886f7037a2832078c271142a03cc503401581e227744eb801513a103c607889d3139612541f38248818f031c6fd86d10c1637c2063c0c71cd105ce7218187178903c624b83cc8137235404d88d680fb03c403e896b092e0604734407d80fa03c40288f6502e6198c256818b089e069440b417381e21c7203ec17300fa03c47c080cf0d6105ce0d880f11eca01f402880671c86322408f809d02fa033c0b984ad098e1a7c32081ab13ca06f61ed82488357005471e89be82fb01f47218c890a7606c40788f6500a2019c0be84c70d3e1a1c0688e43023e06ac4df89e70ba627920d8c07d01e20144033892b138227b425682f30b861d9c34f8e430c82047c63740f38b8615140798e2e835705f424b81b107b6131434e8c551c86322408f809d002a38044fa417d895212b44974173925a005449440f182fa03c40b984ad063a125c0d586fb0992131c1f18f6e8357125c0788173095a0c7403387ed034b0f8c511417d82e60c740be4191892e293c26483e30ff103c603e8173095a0c740be849701e20bb40c880cf02822aca0c8c2ed095a07bc55940f1863a05cc256802501e105f603383ed12fe125409c4173863a014448584970322019c0be890482bf0f6c399414d88ae0f6c3b940cf9c86322429d8073087a033a00ac49707b60ce4226814d0d3e131423a84730029053633c868708f104e625685ee81df12a42228ab281d3113c22b8a0881ab12ec33d407d81d2035403e80c3027212b403380ef040104e606a815e81df188c62c81be81d3014406a889f095a01f406181bf18b21a743b388e081ab01f406180ef01aa12b40df8c590cba1af206ac0ef00a2019c06a890501d2035402880671e4a2412074c65f0c4a3be448640d581aa03bc028806704e6053206ac07d01aa03a2088c98b07c225fa06ac4ad018606fc62c865d01b203547928c590d3a12b4078c0670ece2592074c0ef00fa014406c811101d2014407840e980a203bc03e80d9022203a4792411180ce241412d80da81d3197c31280e881e3038448640ef80fa030c02880ef01e212b40df8c590cba0b143e388b5092e1c5a078c1f10f8903be03e80c3035612b40df8c590cba019c06c80d51e4a22ba06ac25b1e4a036a03ec05100ce04440778139093201f448387ef12d6257c25683e301a901f6028811101de04e405e806702e612b40d280a11cb62c0439883e301e2270403e81e1064506962568499034a189434f84c708720cc42eb867a82e7019c48e87df0ada24aa09cc0ef0222)))) (q (q (ReplayFast.packedGroup 6 0x69e0018ea4834b000c12841958006085a0c8c00310bd063e0018804831b000c4ad418b8006246a0c4c0031069060e001881a8303000c415417d8006282a0bdc003142505ce001894682e3000c4c6416f8006283a0b4c00314410596001893a82bf000c4544159800624920abc00312610556001894c82a7000c3f34151800627a20a7c00313fd05360018966828b000c4ea41418006203a09cc003138d04de00189e0825f000c44b412b80062212091c0030fed0486001890e8237000c4c14111800625c2087c003131d041e001898881eb000c45d40f380062392078c00311d903be00188f281d3000c46c40e580061f52070c0030f81036e00188ca819f000c4de40cb80062692063c0031431030e0018900817f000c50f40b98006281205bc003104902ce00189ce815b000c4bd40ab993e099c4cd409b81360b8c439409b8086277c00189e1012712846e240918cd6320a046cb45169a0dac5a440778122040478d40758946318c027406d88aa1a52033c3c3083d01462518a64803b000c00e404f8cf6392c02780090cf6065c2528c890d8201440338a531cca138c03f810e80cf19ec02786c100a22db40048c89061612942ea82fa80a3013c360830b094a19ec231805114a63994271807480a319ec231804f0d8218042d38547099a1c8c0ef83f70b6a3452027ce4300ee060c0c3805105a2002433d85d51cc2013c033806c809f015c027407f82ca175404a80e480ef01446448e75001201dc775808480ef002416e8d1280eb051439085ca80a319ec2318e4300ee002416e807500a22d8a03bc1831e4501d613c800304da1fda036c003139e1b5c49d404f800627dc498804f13d1019e03a808d00ce12c41be8c2880cf0e2461040578006271c2e189f680a3000c4b881d9138d013e2298170801b0034023c0031531007e001897104de206a006c00310361fdc12d880480130034027867b060e007c108830d091a13d405686850012003400f8c7d030e390a020c4610819007e00f8001001a013c33d8307032e11247218c890a9a3c146bd866b1c461c8c52981e701260bac18c8020803f0034224867b08c615440008e431912061c020872303d2356c010400d803e078c2ac8013001a0ba4006801f0cf611840f1815902e5003633d801f03c6056418384a3036631342308197026a370c33883f7001a3c140498070803f007c001804704220c1c54787070aea3512023c051003e390c0978c89071e047c21e867b026a000c02b8047124a25044a382191275015e1b080770555014600189a5003e04d4765401f8006203c4188e43025e32241c7867b09c204d425d83610fce1c1c73284b3003e10e4723404784ce1b5c0344033800601b2018c0031061005600189f68023000c547400f895e02fa006cd930539002e2fd800581020812001c23d000a000c0194007841e36b2001c01502aa005400186030911000e0028003002a003c0068065019e002c00885d101b6001c1328927058635d4571400d802a00c4256800d0932122426e80c3013a06fc67085a88063015c0028003002a12ac0328a25019e002c0088dc91231000e0078015001a126400284c10c0200c402380db00ae000c02889c90396054a028c4ad04d201444ef83090559011e00780310dae003407089a113f206244f64031801e001401880db00ce015c0234067800e249c134891c806300340708005001e040c48b894904d20624495400f800a041c00784ad001a0054002807f06ca067c018819500ce270c3b381c3036a1a72033c00d001e005403f8a5880af055c0064031801e003400a800500fe12640708a59066627d4231835719561c6c1d4850d07ee151c200400f800a041c002801500fe00c40038195035a003a018c005002a00340708103125a0014081800d01c20bd42ba807f09323e14077809d046636146568944802b003400280570136005415280311c521544186821109320ccc05987091e72019c05b8a3301562a741f08439192a1c6c50140b781d224d2059c93d1ea22742018c0570136001400a82a5001a00c405984991e5e079437840158136015c0068499016e00541998003024612640788dfb0d9e28ac31280c302d100565128014816f015c006849902de39a2018c00d006227aa055c4ab0932031a02bc057015502ce01889288157001408380158136005400684990666000c05580b301b607cc2278150816702ac0708f2f13c902ae24c83330006247c07089368137115c007c405001b001405980b7000a003c03f810d016202ac06780110206122406180b9019603cc07a800d013503d60028195119d03ce44e889f001b003459e40cb801e02dc03f80050206015c08680b10156033c00884ab01962bec6e488c88197372444d40b9800a02e45158195113902e625582ed0c12229c05f88a4816f02dc007805711d2125c199800311a212ac6e488c2816f053477784ab000a003c08188a300ae23142a28dc9029e000c46940578b12036471a402580ca1452007c005004a374402b80431bf6000447f86d10da62944326863511561acc00780c305060af40f58711119a3494548405780ae032c05c80b701e9032e0798057800a0094186805701962a740f58dfb0506374a07ac005095a37446e488c481e7099406d401187f20042065c0051c523744469849707c2) (q (ReplayFast.packedGroup 6 0x36006830f030e001c00180d7038209040228089059613ba022c007001a01f401e8045006e09040e080d7061e0c4425e83cf091610dc335809080fb003416f80cb010601f2065c007097a0f641d88612810700341878311030e001c25e80d701c60704169824107f2020c21b81f701961b7c1638b7703fe2b22065c4bd001a070416983f9086e001c33580e306220904302818701ae020c1878cf30123381c6418bdd01f2017c645881280fb03743b682d280af026c0928090805b01a4516401b868a32c4387400d800e12f40df81c6800f064400382e7002200346bc81a4801b061c03e846d000e10f4252819105ce0044006801b005a1c8c21685a7058e305c0ae805704e602b2016c18700fa11b4006802d1e0a3062016c00d030e001c17382c68037061c03e846d000e0b9c00682c71835001e00d800701dd006e003800d028a006c0bd4007800e00b40658191001a327c06d810f04d6063206dc19305ee29343118277019e083c6d6809a819700b400380c301ea327c12f80da80d3028c05280f4805b001c016806901ce032c0088190819706440c38003097a0c3c6cf80cb09b6036a065c28301960bd453f82430c45032e0618e1519fa223a034c007032212f475d8010805b001c0c8800d019601a42dc80e7194200b40a3857b050233fc2f84069813609ac03440cb801a03a40c88cf10271001e0c8800d000e032c52f8069037a099c09c41bd8612070a065c00d01d206440a68a4d0c46192454b814d04ba01a2003c1bd0396076c64f819105ea1ebc31181931e06032c003811083b706440c3800303960bd43d786230146064c1848575035e36b40eb820d0461072e0de8f0301e5070e2fd8434837b064464f8cf104ce036a0c8c00d030e00740a080e10322039401884550b8606f436185da837b191c06f4191803a0b9c0c1818701c200340a08191028e0a0c15f864b0c8218f40184191803a0b9c0c1800d02820bb42dc818f1e0e1a92006c01d006600341878c9f031e28c4132805e801b327c0de811f0066060c0c88537001906f601980310306061c07085871c8603920dbc257009d061e0db8461030d06de0c384bd080d064607282250061061e7a18b6714a2061a00ac13901e6006c00a4187834a060c130818e82bb05746048c0b070a30320aec15d18220dec60a415d86fe0de4609415b80ca035c517879305c2056c0ae820b1d56144a0b6cb5f15fe05b45a8416182c2061a08bc46b010e0d847298b5317da045c1e041898ba215444f589a70a8a07b46024175808628420b8c4811aed050e2308133808623fa063c2e30005024e04989f31c42031a049c093000604cc02f80c7020623d4171894303a6099c4d94133818e04cc4a1810311ea377c4c282ef0126316c00141038126040c0014133826610e40498003028623d41788793028e091c50a4143818e369c4d98ddf04b62612099c0930006031c71388f50207161c50a4093818e024c33d40b59c8a000a036c06d059e112c0de89488123026c09488fa80db01b422088fb00be369c6ef89b904b6262a036c441017d017e0c4806d0fd2017c20c881c80bf01b43f4867b03120c540b887c302061f5c0e98c8900be02d40db405f8312128433d806d0fd205c43e181030fae390c6448e75062a12e40e28a7d00be0b4c21e88270e4e148409983f907860b1c21b8091028505c6049818880db0b8c3e1818900da0416020867a80db01b440e81050fae0754419410585c61f0c036828d009d040e2c3883281f711542598e4680db06242598103103a03ec41987d70cf601043e1812700d9040e07d8f2f0fad03ee0c4809b1c8a0b8c3e1409789421cfa015c14d0322110c0b84029803a00a413481c2805300745128793028e070c2be810310ea00a44f2847b11ba049c0ae815b01ae3854368861f04be25a425081f91996041421c806b02e900a64f381dd0056076c21c86d11922182c221809708360fd4533802901f613f429386b70b89040e00e8a250386040c0e541dd8452332a0ecc2690397097c4b441c3944a06ee6d381bb038626844da8e010daa199435e8275118e377c4ab41c38f2606fe28f8d368377143c00181bb0086070c0e58793028e035c6d38591094238dc53e8ccb037e109421188c503f6230a0e5c1bb008611ec0e1cda7038623246ef827512b1070e6d3850f0b0e21aa0dfc2f10e9906ee3c98da7094238dc665899f1b4e143c4318455037a268c06b81ba837b0fcc04b41bb8b22117c212842303f6267207ac1bf1132327c45681bd037622c407a85f904d222f20ddc1bf037622620dfc8b7037e03d41718093107106fe3cd88b8837b38dc07a41bb883203d20dacc9f024106be0928f0d035d061e52d8a2702da29a203fc2fd094a17ec2f5856b0bd214440c38197191201fc33d4187894a00746b88de1030e0b220d8c1b1031e3bcc0c48271024600241648c7c836305040d88123041e0bcc173857102a506c60a082e702a600247a280e0835f0a0c0928290835b2fb42998b64826f0a9c1ea85990b3e311a055c2d91d15026e09b809b124e00fc20c89c8807f026c493803f10e6010c4ef80ab1e862042055c09b0156249a01fc03f0086277a01fc9dd08aa0c540b582c713ba04dc3aa845f13a200fc46d82d1170a0ce44eb403f82d6067c78e4003800600fa0d5c00309fd) (ReplayFast.packedGroup 6 0x378c0168561004e00fc0018031023e024c115809d1c42377c1848ccb006610e4099849f0346189c30f804300d605da021c10b01b20094189819a807f012c6658185021615440128adb001500ce06481ce8063047c016801d096e377c0448dc5027e030409e875f075a00746f18093013a377c018801d1c42022453e8001067223ec55789f8806300740448dc50006378c0498561013a377c018815b16ae0524455402d805a15dc1a64031893e0b5c0d1402d8612007467c8070805700bc26f4009803a0022014c01d000900565658373172d002e1d28bdd000100260198004800f0ce40004005800e005425280050012318c2c880e1001600543008a530062170422a8e1e801712cc0614009800a0054252800705ce318c0a980e11be61b44305803108aa37c2003c0430282005402780e1017e054c07d8030800319ec004800102a2002c2fc89eb005224a44f2802b1026001c03e8883030e327c43a899d1aaa14f2014c009000239ec01489e6805719ec0758001001205440158929011e0202015c009000200a60dc815100aa118400080091a6e0542005c001001219dc0a840099c4200ac003c00b0002001c4f58e070011002e003800900160b9c2518069014e221a005c009094617fc0b340098016001e0038009051a00740d54009800e02cc05c80290002054417381650ac602b40048f45025500a600380b90b22007402380b707ca05f42e184111769001e0008e170bfa001c4ce826b1026377c0ec400789460c2c0d9811f1c2e00042fe89e303a624a44f2849b000e39144df80cb0ed6279a003ce170bfa00040e9805480030234000806d007e24f2000c029000e0c5401680750cf600040068e75191212e40cc84a10baa02ec5f78095085100b60148007012202f401680a10bf22c4a050c02918c90246003807d011a00a46f1882719e2040a046c029007e024403e82f10d7a102432e865f08de3154312808d1f0a38542f887e1005a32943ff4091800e12842c881970122074c33d80011a4a0114213842b17dd0246014803f04fe1f8201fc029000e0c541718f2f0142000a014c0a91e5e00fc014809104d2244a048c03f005224d40548091155d02a601f8275000e01f405480b51bbe128c42c8ccb000e0c5423080c48153001c03e8ddf007e00a405482e3121102a613a803f807e01b67038006807f03ac00384a101b6221c0368a1101ba01f46ef8c8912fa02a41778a0d062e197462a847b127a03ec718803f0af60a3a06ec0db050e221a036c75d00d9036e00384a11b8a05d2003c01d0356036c5b5800681b700740d58315016e00cc06d804f02563c9432e8c591b16059206dc07d003a06ac792865f0c4a3be40be4007800e05ba067c5db1c3e1aec2378eb0819711847138c67066903164b4896116d625e2051ce210039028603a807c811b03ac0cf8c771a7202e40168de304fe028c081408b88d6134a040c9eb0052204a03fc08d00fe2d2c1b38b4680ff0dc41bd8b42805b00b419b407d81e201f42fc88ef0bfa09ec46e407d9c6e03c2006c197096e128429b807d08761c2c36383c5001901a66e2867a80ab21d41718928808f069c00e80b6808706c400a4009801200ae00e802a8013007412b80088057005400fc27d00150056021801504ca002a00ac0e5017e054c0c7830d05c63d440708e290281004625186cd03663a1c02a81c8801700ac00180050022007c005800501d60044019801f001209e400a401f81d6007c0198069008e09bc0a6806901ea0a0c27b810680d317ec03f808a808f03ac03440058056004400e80e1008e17ec002801d01c2020400e8123030205040d880e5052600c2023c01d0056038400e81b7003a010e0c180e51e5e030a015c2e3003a030c02182e3002200ac02382790aea0c2401980f30272064c17a8125050602840eb82310466083404e8ec681430a0c17a86551dea06ba023c033008e033c14180c5022203cc17981930142049406540c584e606d2015c0c502d600cc0158273017e055a015c121000e00aa067c13904e60532062c4a5085a170405f81571c8600cc08f8159155631cc792407d897a09140e2401f84f2007a034c06900fa046a021c0110bf60b8c00e80430066030e05f81528087004417180430892102c30a85c109263c5c0af8159191a037a021c01105c63c0c00880c31de6010a061c01d030206c40a080e50506049417a849f078e189c32182950b82102c09182b70061010e090825d03150046008812f00860b8c0aa4043808600440978443000e05a205fc0070cf5010e06e809a8023007402f80110066026a008c01d00be00440218169050612bc16a80e31b92051c59980e7019d010e0618a5102aa010c161809b003a017c0d38319096637cc6e486cf019e190407480430586026c00e8e43001202fc08f8e3d021d030e00e805f029e00cc04d804f05da0c5c06d80c280870314021816881c739ec0aa40c5803a017c06280cf000e0554019809b01c60c343c080e99ea2030a062c0e9003a017c062818702a903a60038a2b02a9037601980dc81c7004402f40dd803a017a06dc65f0c4a3be405f40cb835e087c0d040a785c624f2052c5990b262ed2048c09d01b20422044c4a10039020e01c810c80fb01f40c080a701c901f605280a101dd00b610e802d145a0284474404587a6))) (q (q (ReplayFast.packedGroup 6 0x5600f8028801f0054029805e80130884007400580a2205400280090fc612cc6f986d30c6a19ec0208cc30005014600487e300a23cbc3e7405180a2202c0028e450006002417187e280a320a4028800500da1f3c03a8003001203ec3f1406d80a220540ea882880a300243f180511e8a000a028c10500090026002800908322052004c67b0012202c002807910022d9c0e9808b0f9d002600284b90012000c33d8461080d0026002806d0f9e014408f882903a6200403f82690011022e285800280f30014134825b00be378c3f9406d8b0e20a2004c5c100be17e4004405380ce01b4049400f80a6003a027cb99159e013c5d34059959601645cb400f801e25aa031c08b00f22b2c0318ad280f3010c5ce806500f1022e03c8ace80e7310c0218c36805b00b46158c3700ca2bf2016c02d184e0174579402d805a01cc57c408997d60202041cbbd00ca2b5a040cba5177a01245d7406f974a2f340318bbc80ab361c5f5810c802f01bc00b404b809601545ce8049175501560318055172d01fe22a80ce80972e9c5cc804b17650096030802480f7238400388de80f32ecc0388b98803b239c13588c0802f2e7403c8bbe801f005c0078002802f25fc2c380f5003a046c00b81d300f501f61768620803b046c0078003003a381c049400f801e255413480931c0e046a007cc9f121605ac6f986d50cca003a00ec269062a007403dc2e31215003e007824d062d003e08d8003016a258c03d8981001e25fa03dce4b0235004e009892d1c4205ca009c0130fca09cc03d890c8027004c051892c8027004c486807d1c0e05ca03ec275129101ee0b98de300261f9413f894880df01ec031806f176101ee5cd803f173101e60168bb280ef159c6654001871a0002039c381000101c61c1800080df0dfc000406d87be0002034c45d0001019e1f5800080cb0df4000406386f6000202ec387000101661b9800080ab0dc4000404f86da0002025c36b000101261b38000808f0e2c00040438712000201fc385000100ee2a08000802f005c7be403386f6141200ec1bb003900c6687801c805f378400e4009812e0022016c379000100ae3ab88e6804f01bc00040258a5a00860338362802f09cc7bb4013802602c400b80370219005e00980b1002e00ec0864017803a0c2400980b11bc638847018021046602ac044804900f6005c16681310bc2059a010c0b10105005e0008551170a2e241bd8b8c802b0f7400040138026042401280d3003a004c2328119096e38846ef8de30112332c086843900d6005408f8115030a124400183c502ee1874312802b0042005c53e8d5280430084013402b873e1542010c59f0b2d005e049813314ba24cc0a589fc802b007471b80150bc2004c06c80d308ca00b471080651bbe0c24026811906260b2c0018017160e2e145c48b37076a116200bc2db0df9005600e80130112332c0168de3002e154400a4017821a0e7c00ac053012600545da859f178d00562cd8030802700b400e80890612027400980710bd6005c01580d7004a040400a804b14fa00bc0058d4b000600741848071096e38846ef8de3079e122c0198021053e058c08e4033814a2edc2ce8bce805f022400e804b000629f46658e211bbe378c1ac839307860f2c53683d7026e008200ac01d011200ac66580d301fe0404009802d005e0054033846a802b000400e830900e2378c0058d810a5e0054076402f80560404009809d005a022400e8dc5199603647108ddf1bc615440058d6b079604dc0498143155e0622015c017003a0c24009807100ca0224665810b005e012c6e2802b00f205fc05781ad023900be085801d0112332c00b8309002601c40168ddf1bc600bc6a28211042a00cc1ca8dbf07a500ce00180010aa200cc0188062806714fc031859b00ae2cec1bd8b3880632e745d9859d0766024a017c10b003a022466580170612004c03884b71bc6171c2e4802f14fa0cfc1a48d21022d00be00e830900e20a7c085808919963884032846b005e0e541cf8bed023a29ac5c68b87163a06545c44021808e024a00bc67b002e022400e8dc5002600b425b8ddf01a6009427c810101fe04543af86c700ba0ebc09f800b0a560f5a00bc01d00ca377c044801d1b8a00cc0854013803a01946ef8089045a013400980310bc2005c010803394fa04fc291839c804300740448ccb0612377c0328e21004211aa013c4c3176500860178113027e0b2c1584017803a004c1158e210612073c0214015802e0052009c01d0112059c116804d006600746f18577045a009c0268e21002600940fc80d1007e042c02c82cd004100fe5b680990a95004e00e8e210bc208b425b8ddf0112004c027803f0ade022c00e8e211bbe02246658003058e015403b839f1d3a07d40104055839e058c277404f80060b1c53e8001166e11641ee8b88809b00740448068804f00740448069004d00ae0398cea804f007404481670006009c00e8de3012608b404e8e211bbe00ac01980478136015c0234033803a3884026402b803a00cc0fc8003004e08b42bb802d1c4201946ef8de30056394c1b0800116da01fc02b804d85960132019c027003a378c1168e211bbe0c2401885e1158200ca023c133093e0bd40d486270d120d1c19089fc807f17440e840338006015c3bb40319c6e0072013c01d0112) (ReplayFast.packedGroup 5 0x3a01cc069007100f629f8f22800f00f40034039804e05da015c03b00722eca00ec01d003600aa002c28900090026004809700ad00f604b80530009007604b801d000900ae04b802b000900e60338004804f009c002403599e20012019c3e5000900c600480ba805f025c4fc402d812e026a012c09711cd008e04b88aa803709fc002400f812e024a003c74b000d001606a80a30012008c04a8817000a003c184830b060a1fbc05e83530f95003e04b80090046001440b867b00520264007801b000d008e04b800904f6017a003c00717310036006867a80170024005401b8052006a006c1350019008604a80c6801701e4005401580f20052004c0d5006219ec004807906ae029c03b80a90d02036469240178082004604c867a801300b42a880170042004400481010411002601685510042004403a85a7009a015409d80390011008602a802f002f005c0168551010e0084026852d0092356403083cb0a1203341e185af00a21d7c0128023013e067401e80b0805b005c016801100a2021c02a804d0096012420e819d0d8d00b602a806280430134046804e802301b45de8021072a0164010839b073e2f345898011174900860108089009a108c027402180660084016806d00de0ae45ca4033802e00cc01a83cb007e16c42d7852d0a12356201fc02d008500d60108033021200d401f40438aa201ba01fc05b010900ce040802d97d60086010803315ae14fc0388043184e022c016403380662bfc65b808315e500ce5de8033196e01945d2403380ca008404580ab005b000c30280b2804300b465b8021006630fc02e8afe8067011c01f8af8804300b465b807315f900462cf80fd0065002e050819700820084045801105a2002c36480448043108c01040ad825204b441b4087811611aa042c087009a021204ac0950cf500de04b85508023004401b8179039a1ae2027c46b002d00be017804e8117022c33d40ab95e6010c6174059815602b202bc05700ce0e5a024c10b0212016c1f4402f80b2012401740ad820202b2017c0651599005e02a8017005e1542059c06b01ee010c0b640b182c2000a010c6b906be0184010408f8052023a004c233001102560148094802b389c00a407780ee0052057ce21002900360068014815b339400a401180220052055c171002902a66e38014814f090400a40a589be0052051c2530029028630b8014813b1a6c00a409994fa005204bce07002902566e28014812335bc00a408f99960052046c4b50029022e230801480f3117c00a40758bfe0052036c4d90029014626880148083128c00a40298942005200fcde70029003e029800f0009)) (q (ReplayFast.packedGroup 3 0x6c0078017000d000633d800d000a237c012803311c2115404e802700f600ec00084d50bb900360068005193e0072006c021000a006c0114009804200140b5800900260034451813f0046227401980ad167500360068011003600b2008c021001a10f4004801308aa01f40358027014a19ea006c0210012004c48e85c3025201fa004c16b00120c2c00f8c891cea00640068030801300a4008816b027e0b1c59b80091711001633d8005013a00ac04e8036800b00d401780390c3a18940024039806a00bc01c8627000b00140074039806a00bc09384550cf600e40bb806b0c1600d4017845500f200f42ee4035806a) (ReplayFast.packedGroup 1 0x8f0116000c0578001000a001c005867a800f000404880058cf6000400a8021000a0024000801312560c1400340058042004c0008009060a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23781 : (runProg 6 (evenMask 217) (s23781,get4 s23781 0) p23781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u28 := (R u60 (R u27 (R u20 Z1422 20) 27) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4817 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z5754 u102 102) u106 106),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2151,Z7612,Z2151,Z2151⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z188 u84 84),(R Z5014 u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1254,(R (R Z6330 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2315 109),Z3690⟩,⟨⟨Z380,Z5183,Z380,Z380⟩,⟨(R u93 Z1531 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),(R Z4095 u106 106)⟩,⟨⟨Z601,(R Z5475 u102 102),Z601,Z601⟩,⟨Z1833,(R (R (R Z7421 u16 16) u59 59) u80 80),Z1833,Z1833⟩,(R u103 Z2816 103),Z4572⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4861 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z5853,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2223,(R Z7741 u104 104),Z2223,Z2223⟩,Z3437⟩,⟨⟨Z261,Z5063,Z261,Z261⟩,⟨Z1343,Z6430,Z1343,Z1343⟩,(R u126 (R u109 Z2358 109) 126),Z3760⟩,⟨⟨Z465,(R Z5238 u102 102),Z465,Z465⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7078 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2576 49),Z4175⟩,⟨⟨(R Z692 u16 16),(R Z5535 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1865 u104 104),(R (R Z7450 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2867,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4912 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),Z6050,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2246,(R Z7808 u104 104),Z2246,Z2246⟩,Z3564⟩,⟨⟨(R Z299 u102 102),Z5104,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59),(R (R Z6733 u16 16) u80 80),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59)⟩,Z2435,Z3863⟩,⟨⟨(R Z509 u106 106),(R Z5280 u102 102),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1737,Z7224,Z1737,Z1737⟩,(R u60 Z2645 60),(R Z4334 u102 102)⟩,⟨⟨Z767,(R Z5599 u102 102),Z767,Z767⟩,⟨(R u103 Z2015 103),(R (R Z7469 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2946,Z4746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4962,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z6189 u28 28),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,Z2275,Z3616⟩,⟨⟨Z343,(R Z5141 u106 106),Z343,Z343⟩,⟨(R u93 Z1490 93),Z6811,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z4008⟩,⟨⟨Z560,Z5433,Z560,Z560⟩,⟨(R u103 Z1809 103),(R (R Z7398 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734,Z4515⟩,⟨⟨(R Z930 u84 84),Z5643,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2044,(R Z7499 u59 59),Z2044,Z2044⟩,(R u126 Z3195 126),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),(R Z5768 u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2158,(R (R Z7689 u28 28) u104 104),Z2158,Z2158⟩,Z3328⟩,⟨⟨(R Z192 u84 84),(R (R Z5022 u102 102) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1299 93),Z6362,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2321 109),Z3710⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5212,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6936 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2549 113),Z4104⟩,⟨⟨Z611,(R Z5489 u106 106),Z611,Z611⟩,⟨Z1837,(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),Z1837,Z1837⟩,(R u103 Z2823 103),(R (R Z4595 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4869 u102 102) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z5974,Z1128,Z1128⟩,⟨Z2231,Z7748,Z2231,Z2231⟩,Z3455⟩,⟨⟨Z275,Z5068,Z275,Z275⟩,⟨Z1348,(R Z6538 u104 104),Z1348,Z1348⟩,(R u45 Z2383 45),Z3810⟩,⟨⟨Z475,Z5258,Z475,Z475⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2602 113),Z4215⟩,⟨⟨Z696,(R Z5542 u102 102),Z696,Z696⟩,⟨(R Z1869 u104 104),(R (R Z7454 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2887 u104 104),Z4694⟩⟩,⟨⟨⟨Z87,Z4926,Z87,Z87⟩,⟨Z1191,(R Z6070 u104 104),Z1191,Z1191⟩,(R u60 Z2250 60),Z3572⟩,⟨⟨Z328,Z5109,Z328,Z328⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z6782 u16 16) u28 28) u80 80),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,(R (R Z2459 u16 16) u64 64),Z3875⟩,⟨⟨(R u27 Z518 27),(R Z5294 u106 106),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1761 u102 102),(R Z7257 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2666,Z4351⟩,⟨⟨(R Z774 u80 80),Z5604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2021 103),(R (R Z7475 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 Z2990 126),Z4755⟩⟩,⟨⟨⟨Z139,(R Z4972 u106 106),Z139,Z139⟩,⟨(R u24 Z1210 24),(R (R Z6234 u16 16) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R (R Z2291 u106 106) u124 124),Z3633⟩,⟨⟨Z347,(R Z5148 u102 102),Z347,Z347⟩,⟨(R u93 Z1496 93),(R Z6832 u28 28),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2510 113),(R Z4014 u102 102)⟩,⟨⟨(R Z564 u91 91),Z5454,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1820,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1820,Z1820⟩,Z2757,(R Z4527 u106 106)⟩,⟨⟨Z934,Z5712,Z934,Z934⟩,⟨Z2048,Z7524,Z2048,Z2048⟩,(R u126 (R Z3207 u125 125) 126),Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4834,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5775,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2162,(R (R Z7705 u28 28) u104 104),Z2162,Z2162⟩,Z3351⟩,⟨⟨(R u65 Z221 65),(R Z5037 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1328 u28 28),Z6386,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R (R u109 Z2328 109) u125 125),Z3722⟩,⟨⟨(R u65 Z434 65),Z5224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1593 93),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2553 113),Z4132⟩,⟨⟨(R Z617 u80 80),Z5510,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1848,(R (R (R Z7441 u16 16) u28 28) u80 80),Z1848,Z1848⟩,Z2840,(R Z4603 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4884 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R Z5998 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2238,(R (R Z7768 u59 59) u64 64),Z2238,Z2238⟩,Z3462⟩,⟨⟨Z285,Z5091,Z285,Z285⟩,⟨Z1355,(R Z6562 u59 59),Z1355,Z1355⟩,(R u45 Z2395 45),Z3817⟩,⟨⟨Z488,Z5263,Z488,Z488⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7182,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),(R Z4228 u106 106)⟩,⟨⟨(R Z719 u80 80),(R Z5554 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2891 u88 88) u104 104),Z4734⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4932,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z6090,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2255,Z3579⟩,⟨⟨Z332,Z5117,Z332,Z332⟩,⟨(R u29 Z1471 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2473,Z3883⟩,⟨⟨Z539,Z5420,Z539,Z539⟩,⟨(R Z1786 u39 39),(R Z7282 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2679 u84 84) u124 124),(R Z4388 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5613,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z4761 u106 106)⟩⟩,⟨⟨⟨Z163,Z4986,Z163,Z163⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R Z6294 u16 16) u80 80),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,(R u45 Z2298 45),Z3642⟩,⟨⟨Z357,(R (R Z5158 u102 102) u106 106),Z357,Z357⟩,⟨(R u29 Z1503 29),Z6842,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2514 113),(R Z4024 u106 106)⟩,⟨⟨Z580,Z5459,Z580,Z580⟩,⟨Z1824,(R (R Z7408 u16 16) u80 80),Z1824,Z1824⟩,(R u126 Z2771 126),Z4536⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5720 u102 102),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z2055 u39 39),Z7546,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4853,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z5807 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2212 u59 59),(R (R Z7716 u28 28) u59 59),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3385⟩,⟨⟨(R u65 Z233 65),Z5058,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z6414,Z1335,Z1335⟩,(R u45 Z2333 45),Z3739⟩,⟨⟨(R u65 Z447 65),Z5229,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1639,(R (R Z7068 u16 16) u80 80),Z1639,Z1639⟩,(R u113 Z2557 113),(R Z4156 u102 102)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1858,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1858,Z1858⟩,(R u24 Z2850 24),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4906,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z6026 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2242,(R Z7803 u104 104),Z2242,Z2242⟩,Z3489⟩,⟨⟨(R Z295 u102 102),Z5096,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1359,(R (R Z6622 u59 59) u104 104),Z1359,Z1359⟩,(R u109 Z2412 109),Z3854⟩,⟨⟨Z499,Z5271,Z499,Z499⟩,⟨Z1723,(R (R Z7192 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2616 113),Z4240⟩,⟨⟨Z724,(R Z5568 u106 106),Z724,Z724⟩,⟨Z1943,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1943,Z1943⟩,(R u113 Z2928 113),Z4740⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4956,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z6146,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,Z2260,Z3595⟩,⟨⟨(R u103 Z336 103),Z5122,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1485 93),(R Z6795 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2486 u80 80) u104 104),Z3984⟩,⟨⟨Z547,Z5425,Z547,Z547⟩,⟨(R u103 Z1797 103),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2714 113),Z4408⟩,⟨⟨(R u20 Z894 20),(R Z5632 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z2029 103),(R (R (R Z7486 u16 16) u59 59) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z4769⟩⟩,⟨⟨⟨Z178,(R Z5005 u106 106),Z178,Z178⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z6314 u16 16) u80 80),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,(R u45 Z2306 45),Z3672⟩,⟨⟨(R u24 Z365 24),(R Z5173 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1527 93),(R (R Z6862 u64 64) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2519 113),Z4036⟩,⟨⟨Z593,Z5467,Z593,Z593⟩,⟨Z1829,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1829,Z1829⟩,(R Z2783 u102 102),(R Z4556 u102 102)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5734 u106 106),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z2122 109),(R Z7582 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z3304 126),Z4809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4819 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z999 20),(R Z5755 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2152,Z7614,Z2152,Z2152⟩,Z3319⟩,⟨⟨Z189,Z5015,Z189,Z189⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z6334 u16 16) u80 80),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u109 Z2317 109),Z3691⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5208,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1532 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2529 49),(R Z4096 u106 106)⟩,⟨⟨Z605,(R Z5476 u102 102),Z605,Z605⟩,⟨Z1834,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1834,Z1834⟩,Z2817,Z4575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),Z5954,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2224,(R Z7742 u104 104),Z2224,Z2224⟩,Z3451⟩,⟨⟨Z262,(R Z5064 u102 102),Z262,Z262⟩,⟨Z1344,(R Z6510 u28 28),Z1344,Z1344⟩,(R u109 Z2359 109),Z3762⟩,⟨⟨Z466,(R Z5240 u106 106),Z466,Z466⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7080 u16 16) u59 59) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2578 49),Z4176⟩,⟨⟨(R Z693 u16 16),Z5536,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1866 u104 104),(R (R (R Z7451 u16 16) u59 59) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2868,Z4675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4916,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R Z6058 u28 28),Z1161,Z1161⟩,⟨Z2247,(R Z7822 u64 64),Z2247,Z2247⟩,Z3566⟩,⟨⟨Z300,Z5105,Z300,Z300⟩,⟨Z1451,Z6748,Z1451,Z1451⟩,Z2446,Z3864⟩,⟨⟨(R Z510 u106 106),(R Z5281 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1754,Z7248,Z1754,Z1754⟩,(R u60 (R u20 Z2646 20) 60),(R Z4335 u102 102)⟩,⟨⟨(R Z771 u80 80),(R Z5601 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z2016 103),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2962 60),Z4747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4968,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z6202 u104 104),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,Z2277,Z3618⟩,⟨⟨(R u103 Z344 103),Z5142,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1491 93),(R Z6816 u59 59),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2507 113),Z4010⟩,⟨⟨(R Z561 u91 91),(R Z5434 u102 102),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1815,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1815,Z1815⟩,Z2750,Z4516⟩,⟨⟨(R Z931 u84 84),(R Z5708 u102 102),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2045,(R Z7516 u28 28),Z2045,Z2045⟩,(R u126 Z3196 126),(R Z4775 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4829 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z5769 u106 106),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z2159,(R Z7690 u28 28),Z2159,Z2159⟩,Z3333⟩,⟨⟨(R Z193 u84 84),(R Z5024 u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1304 u91 91),Z6366,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u109 Z2322 109),Z3713⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5213 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2550 113),Z4108⟩,⟨⟨(R Z612 u80 80),(R Z5490 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1838,(R (R (R Z7437 u16 16) u28 28) u80 80),Z1838,Z1838⟩,(R u103 Z2829 103),(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4871 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,Z5978,Z1131,Z1131⟩,⟨Z2235,(R Z7753 u64 64),Z2235,Z2235⟩,Z3456⟩,⟨⟨Z276,Z5069,Z276,Z276⟩,⟨Z1349,Z6546,Z1349,Z1349⟩,(R u63 (R u45 Z2385 45) 63),Z3811⟩,⟨⟨Z476,(R Z5259 u102 102),Z476,Z476⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7127 u28 28) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2603 113),Z4216⟩,⟨⟨Z714,(R Z5544 u106 106),Z714,Z714⟩,⟨(R Z1870 u104 104),(R (R Z7455 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2888 u88 88),Z4695⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4927,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,Z6074,Z1192,Z1192⟩,(R u60 Z2252 60),Z3574⟩,⟨⟨Z329,Z5110,Z329,Z329⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R Z6783 u16 16) u80 80),(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,(R (R Z2460 u16 16) u64 64),Z3880⟩,⟨⟨Z519,Z5298,Z519,Z519⟩,⟨(R Z1762 u106 106),Z7259,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2675 u124 124),Z4355⟩,⟨⟨Z776,(R Z5608 u102 102),Z776,Z776⟩,⟨(R u103 Z2022 103),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2996 u106 106) u124 124),Z4757⟩⟩,⟨⟨⟨Z141,Z4973,Z141,Z141⟩,⟨(R u24 Z1211 24),Z6238,(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R (R Z2292 u106 106) u124 124),Z3635⟩,⟨⟨Z353,(R Z5150 u106 106),Z353,Z353⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6833 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2511 113),(R Z4015 u102 102)⟩,⟨⟨Z565,(R Z5455 u102 102),Z565,Z565⟩,⟨Z1821,(R (R Z7404 u16 16) u80 80),Z1821,Z1821⟩,(R u126 Z2762 126),(R Z4528 u106 106)⟩,⟨⟨Z936,Z5713,Z936,Z936⟩,⟨Z2049,Z7525,Z2049,Z2049⟩,(R u126 (R Z3208 u125 125) 126),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5797 u102 102) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2189,(R (R Z7706 u28 28) u104 104),Z2189,Z2189⟩,Z3352⟩,⟨⟨(R u65 Z226 65),(R Z5038 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1329 u28 28),(R Z6398 u64 64),(R Z1329 u28 28),(R Z1329 u28 28)⟩,Z2329,Z3733⟩,⟨⟨(R u65 Z440 65),Z5225,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u113 Z2554 113),Z4135⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5511,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1852,(R (R (R (R Z7442 u16 16) u28 28) u59 59) u80 80),Z1852,Z1852⟩,(R u24 Z2844 24),(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4885 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z6002,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2239,(R Z7771 u104 104),Z2239,Z2239⟩,Z3463⟩,⟨⟨Z287,Z5092,Z287,Z287⟩,⟨Z1356,Z6578,Z1356,Z1356⟩,(R u63 (R u45 Z2398 45) 63),Z3818⟩,⟨⟨Z491,Z5264,Z491,Z491⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7188 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z4235⟩,⟨⟨(R Z720 u80 80),(R Z5555 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1936,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1936,Z1936⟩,(R (R Z2892 u88 88) u104 104),Z4736⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4933,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u60 Z2256 60),Z3589⟩,⟨⟨(R u103 Z333 103),(R Z5118 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1477 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2483 u80 80) u104 104),Z3885⟩,⟨⟨Z542,Z5421,Z542,Z542⟩,⟨(R Z1787 u39 39),(R (R Z7293 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2680 u84 84) u124 124),Z4400⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5618 u102 102) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z3049 u91 91) u124 124),Z4762⟩⟩,⟨⟨⟨Z172,Z4987,Z172,Z172⟩,⟨(R u24 Z1215 24),(R (R Z6298 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2302 45),Z3644⟩,⟨⟨(R u24 Z359 24),(R Z5160 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1505 29),(R Z6847 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2515 113),Z4028⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5460,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1825,(R (R (R Z7409 u16 16) u59 59) u80 80),Z1825,Z1825⟩,Z2773,Z4539⟩,⟨⟨(R Z985 u84 84),(R Z5721 u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z2084 45),(R Z7550 u59 59),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R Z4804 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R Z5838 u106 106),Z1091,Z1091⟩,⟨(R Z2214 u59 59),(R (R Z7717 u28 28) u64 64),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3432⟩,⟨⟨Z244,Z5059,Z244,Z244⟩,⟨Z1336,(R Z6418 u104 104),Z1336,Z1336⟩,(R u45 Z2334 45),Z3756⟩,⟨⟨(R u65 Z452 65),Z5230,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7069 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2558 113),(R Z4163 u106 106)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5517,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1859,(R (R Z7446 u16 16) u80 80),Z1859,Z1859⟩,(R u24 Z2853 24),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4907,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6034,Z1148,Z1148⟩,⟨Z2243,(R Z7804 u104 104),Z2243,Z2243⟩,Z3495⟩,⟨⟨(R Z296 u102 102),Z5097,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u27 Z1381 27) u28 28) u31 31),Z6630,(R (R (R u27 Z1381 27) u28 28) u31 31),(R (R (R u27 Z1381 27) u28 28) u31 31)⟩,(R u109 (R u103 Z2419 103) 109),Z3859⟩,⟨⟨Z502,Z5272,Z502,Z502⟩,⟨Z1734,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1734,Z1734⟩,(R u113 Z2617 113),Z4315⟩,⟨⟨(R Z746 u16 16),Z5572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1946,(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),Z1946,Z1946⟩,(R u113 Z2934 113),Z4741⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4957 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1203 24),(R (R Z6174 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u60 Z2261 60),Z3596⟩,⟨⟨Z340,Z5123,Z340,Z340⟩,⟨(R u93 Z1486 93),Z6799,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2487 u80 80) u104 104),Z3992⟩,⟨⟨Z551,Z5426,Z551,Z551⟩,⟨(R u103 Z1798 103),(R (R Z7376 u64 64) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2719 113),Z4451⟩,⟨⟨Z908,(R Z5633 u106 106),Z908,Z908⟩,⟨Z2041,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z2041,Z2041⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z4770⟩⟩,⟨⟨⟨Z180,Z5007,Z180,Z180⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,(R (R u45 Z2312 45) u61 61),Z3674⟩,⟨⟨Z366,(R Z5174 u106 106),Z366,Z366⟩,⟨(R u93 Z1528 93),Z6863,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2521 113),Z4056⟩,⟨⟨Z594,Z5468,Z594,Z594⟩,⟨Z1830,(R (R Z7416 u16 16) u80 80),Z1830,Z1830⟩,Z2787,(R Z4563 u106 106)⟩,⟨⟨(R u20 Z992 20),Z5738,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z2128 109),(R (R Z7586 u28 28) u59 59),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z3305 126),Z4813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z5756 u102 102),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2156,(R Z7621 u59 59),Z2156,Z2156⟩,Z3320⟩,⟨⟨(R Z190 u84 84),Z5016,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1286 93),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3707⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5209,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6932 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2530 49),Z4100⟩,⟨⟨Z606,(R Z5477 u102 102),Z606,Z606⟩,⟨Z1835,(R (R (R Z7434 u16 16) u28 28) u80 80),Z1835,Z1835⟩,(R u103 Z2819 103),Z4576⟩⟩,⟨⟨⟨Z35,Z4863,Z35,Z35⟩,⟨(R u24 Z1111 24),Z5962,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2225,(R Z7743 u104 104),Z2225,Z2225⟩,Z3452⟩,⟨⟨Z263,(R Z5066 u106 106),Z263,Z263⟩,⟨Z1345,(R Z6518 u28 28),Z1345,Z1345⟩,(R u126 (R u109 Z2365 109) 126),Z3763⟩,⟨⟨Z471,Z5242,Z471,Z471⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2587 49),Z4195⟩,⟨⟨(R Z694 u16 16),Z5537,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1867 u104 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2871,Z4676⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4917,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6062,Z1167,Z1167⟩,⟨(R u60 Z2248 60),(R (R Z7832 u59 59) u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3569⟩,⟨⟨Z308,(R Z5106 u102 102),Z308,Z308⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R Z6779 u16 16) u80 80),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,(R Z2456 u64 64),Z3866⟩,⟨⟨(R Z511 u106 106),(R Z5292 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7249 u104 104),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u60 (R u20 Z2648 20) 60),(R Z4336 u102 102)⟩,⟨⟨(R Z772 u80 80),Z5602,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2019 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2971 u62 62),Z4751⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4969,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z6206,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,Z2286,Z3619⟩,⟨⟨(R u103 Z345 103),Z5143,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1493 93),(R Z6829 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2508 113),Z4011⟩,⟨⟨(R Z562 u91 91),(R Z5436 u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1818,(R (R Z7401 u16 16) u80 80),Z1818,Z1818⟩,(R Z2755 u62 62),(R Z4519 u102 102)⟩,⟨⟨(R Z932 u84 84),(R Z5710 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2046,(R (R Z7520 u28 28) u59 59),Z2046,Z2046⟩,(R u126 Z3198 126),(R Z4777 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4831 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z5770 u106 106),Z1042,Z1042⟩,⟨Z2160,(R Z7691 u28 28),Z2160,Z2160⟩,Z3337⟩,⟨⟨Z194,(R Z5025 u102 102),Z194,Z194⟩,⟨Z1307,Z6378,Z1307,Z1307⟩,(R u109 Z2324 109),Z3715⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5215 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2551 113),Z4123⟩,⟨⟨(R Z613 u80 80),Z5494,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1844,(R (R (R Z7438 u16 16) u28 28) u80 80),Z1844,Z1844⟩,(R u103 Z2832 103),(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4872 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R Z5986 u28 28),Z1140,Z1140⟩,⟨Z2236,Z7755,Z2236,Z2236⟩,Z3458⟩,⟨⟨Z281,Z5088,Z281,Z281⟩,⟨Z1353,Z6550,Z1353,Z1353⟩,(R u45 Z2386 45),Z3813⟩,⟨⟨Z478,(R Z5261 u106 106),Z478,Z478⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7175,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113),(R Z4220 u102 102)⟩,⟨⟨Z715,Z5546,Z715,Z715⟩,⟨Z1871,(R (R (R Z7459 u16 16) u59 59) u80 80),Z1871,Z1871⟩,(R (R Z2889 u88 88) u104 104),Z4696⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4928 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z6078,Z1193,Z1193⟩,Z2253,Z3575⟩,⟨⟨(R u103 Z330 103),Z5111,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R (R Z2461 u16 16) u64 64),Z3881⟩,⟨⟨(R u27 Z522 27),Z5303,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7266 u104 104),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R Z2676 u84 84) u124 124),Z4356⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2023 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3046 u124 124) u127 127),Z4758⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4974,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z6242,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,(R (R Z2294 u106 106) u124 124),Z3639⟩,⟨⟨Z354,Z5152,Z354,Z354⟩,⟨(R u29 Z1501 29),(R Z6840 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),(R Z4016 u102 102)⟩,⟨⟨Z567,(R Z5457 u106 106),Z567,Z567⟩,⟨Z1822,(R (R Z7405 u16 16) u80 80),Z1822,Z1822⟩,Z2764,Z4531⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R (R Z5718 u102 102) u106 106),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z2050,Z7532,Z2050,Z2050⟩,(R u126 (R Z3209 u125 125) 126),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4850 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z5798 u102 102) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2198,(R Z7712 u28 28),Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u65 Z227 65),Z5042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u28 28),(R Z6406 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2330 45),Z3735⟩,⟨⟨(R u65 Z441 65),(R Z5226 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R Z7010 u104 104),Z1606,Z1606⟩,(R u113 Z2555 113),Z4136⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5512 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1853,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z1853,Z1853⟩,Z2846,(R Z4607 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4894,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z6006,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2240,(R Z7797 u104 104),Z2240,Z2240⟩,Z3465⟩,⟨⟨Z290,(R Z5093 u102 102),Z290,Z290⟩,⟨Z1357,(R Z6606 u104 104),Z1357,Z1357⟩,(R u109 Z2409 109),Z3830⟩,⟨⟨Z496,(R Z5268 u102 102),Z496,Z496⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7189 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),Z4236⟩,⟨⟨(R Z721 u80 80),(R Z5566 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1937,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1937,Z1937⟩,(R u113 Z2921 113),Z4737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4952,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),Z6130,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u60 Z2258 60),Z3591⟩,⟨⟨Z334,(R Z5120 u106 106),Z334,Z334⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R Z6791 u16 16) u59 59) u80 80),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R Z2484 u80 80),Z3886⟩,⟨⟨Z543,(R Z5422 u102 102),Z543,Z543⟩,⟨(R Z1788 u39 39),(R (R (R Z7296 u16 16) u28 28) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2682 49),Z4403⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5620 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z7484 u16 16) u59 59) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4763⟩⟩,⟨⟨⟨Z174,Z5002,Z174,Z174⟩,⟨(R u24 Z1216 24),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u45 Z2303 45),Z3645⟩,⟨⟨Z360,(R Z5161 u102 102),Z360,Z360⟩,⟨(R u29 Z1506 29),(R Z6856 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2516 113),Z4031⟩,⟨⟨(R Z589 u28 28),(R Z5464 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1826,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1826,Z1826⟩,(R u126 Z2775 126),(R Z4553 u102 102)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5732 u106 106),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z2095 45),Z7553,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4855,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z5839 u106 106),Z1095,Z1095⟩,⟨Z2217,(R (R Z7721 u28 28) u59 59),Z2217,Z2217⟩,Z3433⟩,⟨⟨Z247,Z5060,Z247,Z247⟩,⟨Z1337,Z6422,Z1337,Z1337⟩,(R u45 Z2336 45),Z3758⟩,⟨⟨Z455,Z5236,Z455,Z455⟩,⟨(R Z1654 u88 88),(R (R (R Z7071 u16 16) u28 28) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2574,Z4171⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5532,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1860,(R (R Z7447 u16 16) u80 80),Z1860,Z1860⟩,(R u24 Z2856 24),(R Z4655 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4910,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),(R (R Z6042 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2244,(R (R Z7806 u59 59) u104 104),Z2244,Z2244⟩,Z3496⟩,⟨⟨(R Z297 u102 102),Z5098,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59),Z6658,(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59)⟩,(R u109 Z2421 109),Z3860⟩,⟨⟨(R Z507 u106 106),Z5273,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1735,(R (R Z7199 u16 16) u80 80),Z1735,Z1735⟩,Z2626,Z4316⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5577,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1948,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1948,Z1948⟩,(R u113 Z2939 113),(R Z4742 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4959 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1204 24),Z6178,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u60 Z2262 60),Z3614⟩,⟨⟨(R u103 Z341 103),Z5138,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1487 93),(R Z6804 u59 59),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2490 49),Z3995⟩,⟨⟨Z556,Z5427,Z556,Z556⟩,⟨Z1800,(R Z7381 u59 59),Z1800,Z1800⟩,(R u113 Z2720 113),Z4452⟩,⟨⟨Z926,(R Z5634 u106 106),Z926,Z926⟩,⟨Z2042,(R Z7490 u28 28),Z2042,Z2042⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4771⟩⟩,⟨⟨⟨Z182,Z5008,Z182,Z182⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z6322 u16 16) u80 80),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,(R u109 Z2313 109),Z3675⟩,⟨⟨(R u24 Z369 24),Z5178,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1529 93),(R Z6868 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2524 49),Z4064⟩,⟨⟨Z599,Z5469,Z599,Z599⟩,⟨Z1831,(R (R Z7417 u16 16) u80 80),Z1831,Z1831⟩,(R u63 Z2796 63),(R Z4564 u106 106)⟩,⟨⟨(R u20 Z993 20),Z5739,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z2133 u106 106),(R (R Z7587 u28 28) u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z3306 126),Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4822,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5757 u102 102),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z2157,(R Z7688 u28 28),Z2157,Z2157⟩,Z3321⟩,⟨⟨(R Z191 u84 84),Z5017,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1287 93),Z6350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2319 109),Z3708⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5211,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1534 93),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2532 49),Z4103⟩,⟨⟨Z607,(R Z5488 u106 106),Z607,Z607⟩,⟨Z1836,(R (R (R Z7435 u16 16) u28 28) u80 80),Z1836,Z1836⟩,Z2820,(R (R Z4594 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5970 u16 16) u80 80),Z1127,Z1127⟩,⟨Z2229,(R (R Z7747 u64 64) u104 104),Z2229,Z2229⟩,Z3454⟩,⟨⟨Z267,Z5067,Z267,Z267⟩,⟨Z1347,Z6534,Z1347,Z1347⟩,Z2382,Z3764⟩,⟨⟨Z472,Z5243,Z472,Z472⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7099 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2591 49),Z4200⟩,⟨⟨(R Z695 u16 16),Z5538,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1868,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1868,Z1868⟩,Z2877,Z4680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4922,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z6066,Z1190,Z1190⟩,⟨Z2249,Z7833,Z2249,Z2249⟩,Z3570⟩,⟨⟨(R Z323 u39 39),(R Z5108 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6780 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z3868⟩,⟨⟨Z512,(R Z5293 u106 106),Z512,Z512⟩,⟨(R (R Z1760 u102 102) u106 106),Z7251,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2660,(R Z4341 u106 106)⟩,⟨⟨(R Z773 u80 80),Z5603,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2020 103),(R (R Z7474 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u126 Z2979 126),Z4753⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4970 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1209 24),Z6210,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R (R Z2289 u106 106) u124 124),Z3620⟩,⟨⟨(R u103 Z346 103),Z5144,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1494 93),(R Z6830 u28 28),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2509 113),Z4012⟩,⟨⟨(R Z563 u91 91),Z5438,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1819,(R (R Z7402 u16 16) u80 80),Z1819,Z1819⟩,(R Z2756 u62 62),(R Z4520 u102 102)⟩,⟨⟨(R Z933 u84 84),Z5711,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2047,Z7522,Z2047,Z2047⟩,(R u126 (R Z3206 u125 125) 126),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z5774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2161,(R Z7699 u28 28),Z2161,Z2161⟩,Z3339⟩,⟨⟨(R u1 Z195 1),(R Z5036 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z6382,Z1327,Z1327⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨(R u1 Z408 1),Z5217,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1582 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2552 113),Z4124⟩,⟨⟨(R Z616 u80 80),Z5499,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1847,(R (R (R Z7440 u16 16) u28 28) u80 80),Z1847,Z1847⟩,(R Z2835 u127 127),(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4883 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5990,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2237,(R Z7758 u64 64),Z2237,Z2237⟩,Z3460⟩,⟨⟨Z284,Z5089,Z284,Z284⟩,⟨Z1354,Z6554,Z1354,Z1354⟩,(R u63 (R u45 Z2394 45) 63),Z3816⟩,⟨⟨Z486,Z5262,Z486,Z486⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7181,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),(R Z4227 u106 106)⟩,⟨⟨(R Z718 u80 80),(R (R Z5552 u102 102) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2890 u88 88) u104 104),Z4733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4930 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),Z6082,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u60 Z2254 60),Z3578⟩,⟨⟨Z331,Z5116,Z331,Z331⟩,⟨(R u29 Z1469 29),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2467,Z3882⟩,⟨⟨(R u27 Z531 27),Z5418,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1765,(R (R Z7271 u64 64) u104 104),Z1765,Z1765⟩,(R (R Z2678 u84 84) u124 124),Z4383⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7479 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z4759 u102 102)⟩⟩,⟨⟨⟨Z159,Z4975,Z159,Z159⟩,⟨(R u24 (R u20 Z1213 20) 24),Z6270,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,(R u45 Z2297 45),Z3641⟩,⟨⟨(R u24 Z356 24),Z5153,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1502 29),Z6841,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),(R Z4022 u106 106)⟩,⟨⟨Z569,Z5458,Z569,Z569⟩,⟨Z1823,(R (R Z7406 u16 16) u80 80),Z1823,Z1823⟩,(R u126 Z2769 126),Z4535⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5719 u102 102),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z2053 u39 39),Z7533,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4852 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R Z5802 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2210 u59 59),(R Z7715 u28 28),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3384⟩,⟨⟨(R u65 Z232 65),Z5047,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u28 28),Z6410,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2331 45),Z3737⟩,⟨⟨(R u65 Z446 65),(R Z5228 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z7015 u64 64) u104 104),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,(R u113 Z2556 113),(R Z4155 u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5514 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1854,(R (R Z7444 u16 16) u80 80),Z1854,Z1854⟩,(R u24 Z2847 24),(R Z4608 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4904,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z6014,Z1146,Z1146⟩,⟨Z2241,(R (R Z7802 u64 64) u104 104),Z2241,Z2241⟩,Z3467⟩,⟨⟨Z294,(R Z5095 u106 106),Z294,Z294⟩,⟨Z1358,(R Z6610 u104 104),Z1358,Z1358⟩,(R u109 (R u103 Z2410 103) 109),Z3843⟩,⟨⟨Z497,(R Z5270 u106 106),Z497,Z497⟩,⟨Z1712,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1712,Z1712⟩,(R u113 Z2615 113),Z4239⟩,⟨⟨Z722,(R Z5567 u106 106),Z722,Z722⟩,⟨Z1940,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1940,Z1940⟩,(R u113 Z2927 113),Z4738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4955,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z6138 u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u60 Z2259 60),Z3593⟩,⟨⟨(R u103 Z335 103),Z5121,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1484 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2485 u80 80) u104 104),Z3983⟩,⟨⟨Z545,(R Z5424 u106 106),Z545,Z545⟩,⟨(R u103 Z1796 103),(R (R Z7297 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113),Z4404⟩,⟨⟨Z883,(R Z5621 u102 102),Z883,Z883⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3066 60),Z4764⟩⟩,⟨⟨⟨Z176,(R Z5003 u102 102),Z176,Z176⟩,⟨(R u24 Z1217 24),(R (R Z6310 u16 16) u80 80),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u45 Z2305 45),Z3658⟩,⟨⟨(R u24 Z363 24),(R Z5172 u106 106),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1508 29),(R Z6857 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2518 113),Z4032⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5466 u106 106),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1828,(R (R (R Z7412 u16 16) u28 28) u80 80),Z1828,Z1828⟩,(R u126 Z2778 126),(R Z4555 u102 102)⟩,⟨⟨(R Z988 u91 91),(R Z5733 u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z2121 109),(R Z7555 u59 59),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4859 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1096 24),(R Z5843 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2220,(R (R Z7728 u28 28) u59 59),Z2220,Z2220⟩,Z3434⟩,⟨⟨Z255,Z5062,Z255,Z255⟩,⟨Z1342,Z6426,Z1342,Z1342⟩,(R u45 Z2338 45),Z3759⟩,⟨⟨Z459,Z5237,Z459,Z459⟩,⟨(R Z1655 u80 80),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2575,Z4172⟩,⟨⟨Z671,(R Z5533 u102 102),Z671,Z671⟩,⟨Z1864,(R (R Z7448 u16 16) u80 80),Z1864,Z1864⟩,(R u24 Z2859 24),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4911,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),Z6046,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u60 Z2245 60),(R (R Z7807 u64 64) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3563⟩,⟨⟨(R Z298 u102 102),Z5102,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59),(R (R Z6716 u16 16) u80 80),(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59)⟩,(R u109 (R u103 Z2423 103) 109),Z3861⟩,⟨⟨(R Z508 u106 106),(R (R Z5278 u102 102) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1736,(R (R (R Z7200 u16 16) u59 59) u80 80),Z1736,Z1736⟩,Z2628,Z4332⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5598,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1949,(R (R Z7468 u16 16) u80 80),Z1949,Z1949⟩,(R Z2942 u125 125),(R Z4744 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4961,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1205 24),Z6182,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2273,Z3615⟩,⟨⟨(R u103 Z342 103),(R Z5139 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1489 93),(R Z6807 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2498 49),Z3996⟩,⟨⟨(R Z559 u91 91),Z5432,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u103 Z1808 103),(R Z7387 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2731 u125 125),Z4455⟩,⟨⟨Z927,Z5639,Z927,Z927⟩,⟨Z2043,Z7494,Z2043,Z2043⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4773⟩⟩,⟨⟨⟨Z185,(R Z5012 u102 102),Z185,Z185⟩,⟨(R u24 Z1221 24),(R (R Z6326 u16 16) u80 80),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u109 Z2314 109),Z3689⟩,⟨⟨(R u24 Z372 24),Z5179,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6873 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2525 49),(R Z4087 u102 102)⟩,⟨⟨Z600,(R (R Z5474 u102 102) u106 106),Z600,Z600⟩,⟨Z1832,(R (R Z7419 u16 16) u80 80),Z1832,Z1832⟩,(R Z2810 u39 39),Z4568⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5743,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z2150,(R Z7607 u104 104),Z2150,Z2150⟩,Z3310,Z4816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23781 ok23781)
