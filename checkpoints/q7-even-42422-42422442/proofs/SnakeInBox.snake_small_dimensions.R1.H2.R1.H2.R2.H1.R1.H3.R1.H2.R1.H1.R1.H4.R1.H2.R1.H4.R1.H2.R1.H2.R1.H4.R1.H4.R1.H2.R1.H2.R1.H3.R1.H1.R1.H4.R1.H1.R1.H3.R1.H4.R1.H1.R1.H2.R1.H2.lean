import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s37039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 15772016811) (lf 9150548916650155622428) (lf 15772016811) (lf 15772016811)) (node (lf 1062963875027697804) (lf 1071941932995690510) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127590573) (lf 738668408778031118) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9740205152082650513412) (lf 3441021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443220149) (lf 139651399532616) (lf 16443220149) (lf 16443220149)) (node (lf 135804116066455) (lf 1098969578946330662) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582645) (lf 8560226081394077073430) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 1400987) (lf 9150593961442522431532) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1130533264412213352) (lf 6510338135) (lf 6510338135)) (node (lf 17249018101) (lf 8781623047872106397734) (lf 17249018101) (lf 17249018101))) (node (node (lf 1400995) (lf 1117002671837872200) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 1130484879457419272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 936823494653018120) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 1153051260938453072) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663629) (lf 1071941933398343700) (lf 663629) (lf 663629)) (node (lf 8523735147) (lf 1044913185855406094) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155085) (lf 878294296783290396) (lf 1155085) (lf 1155085)) (node (lf 12282388647) (lf 6420241649148895789096) (lf 12282388647) (lf 12282388647)) (node (lf 15101272279) (lf 130852286480452) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 891802890871013412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691175955) (lf 963877533915988008) (lf 3691175955) (lf 3691175955)) (node (lf 16980123837) (lf 9150593962542034059310) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 1130538762238869612) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056427) (lf 1062963868517138500) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113757855906) (lf 1144031961552699459) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 1062934733338279944) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863)) (node (lf 3457291) (lf 9076870070726705397868) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 123156980039726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 140754333909014) (lf 16309215443) (lf 16309215443)) (node (lf 909417) (lf 7674521155976508391444) (lf 909417) (lf 909417))) (node (node (lf 13758603405) (lf 11544059948) (lf 13758603405) (lf 13758603405)) (node (lf 16711688375) (lf 7896071247040891846696) (lf 16711688375) (lf 16711688375)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 9002947946860493013028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5972860937) (lf 1008913530458210348) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 8707502788712033533960) (lf 827459) (lf 827459)) (node (lf 14093884496544902529118) (lf 8707800060372300988486) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147913) (lf 1130494775330652172) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 6051171644292049518604) (lf 136904835899593) (lf 136904835899593)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 140748495478820) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867123) (lf 9076861015148939018260) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14026924173) (lf 13422362691) (lf 14026924173) (lf 14026924173)) (node (lf 516123) (lf 7084369473998944649260) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1130534362313244752) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583272) (lf 1044926379994939430) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312397) (lf 1008913530995081268) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 7305649318299359805448) (lf 1925283) (lf 1925283)) (node (lf 141304359002305) (lf 1153051260267364422) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11342766245) (lf 9150368772665060474908) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 140754333827084) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8560226075896518934540) (lf 16040943819) (lf 16040943819)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020201997) (lf 95668786282536) (lf 3020201997) (lf 3020201997)) (node (lf 7449747527) (lf 738675560972320788) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598572) (lf 8560027918612425900046) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 140748629696550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 8781623039076013375510) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946329107) (lf 17046986878) (lf 1946329107) (lf 1946329107)) (node (lf 4362575925) (lf 9372080991117006307372) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1130537662458789992) (lf 8523604055) (lf 8523604055)) (node (lf 141303956185305) (lf 9076861025044543668262) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88255274414894044227608610) (lf 963882483530252364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1646665) (lf 747682759421771784) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1098953083654275080) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1153049062452035672) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 112161729380396) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 747682760361295894) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485231) (lf 8560181040999756775438) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42333143932933) (lf 878300893853155356) (lf 42333143932933) (lf 42333143932933)) (node (lf 16577388711) (lf 8264916056523206393896) (lf 16577388711) (lf 16577388711)) (node (lf 136904298930391) (lf 135250333057092) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975031351) (lf 140748494766116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 1144006675268616232) (lf 5838921751) (lf 5838921751)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 1108016360619688046) (lf 123709890961617) (lf 123709890961617)) (node (lf 14020088513050675216444) (lf 140751447654468) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 1135043456478969976) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1098963530357309448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8560262102494514708488) (lf 16040911015) (lf 16040911015)) (node (lf 3162383) (lf 1153056760509939822) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 385069) (lf 100067638165556) (lf 385069) (lf 385069)) (node (lf 14564352149) (lf 891802896575283236) (lf 14564352149) (lf 14564352149)) (node (lf 893009) (lf 891794094777991188) (lf 893009) (lf 893009))) (node (node (lf 112711552835717) (lf 11677491246) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711590057) (lf 9150485872852442087464) (lf 16711590057) (lf 16711590057)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 8707836070477622345764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 153937533648904) (lf 1144021519279570988) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 9371954895824997842998) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 666607516205088776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 1153035867104346182) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 936833944040112140) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 7674584201973245181964) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 139650191573046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 891803996086911014) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306044981) (lf 7674593214670058078230) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1155209) (lf 13690830915) (lf 1155209) (lf 1155209)) (node (lf 1564861) (lf 7527136367765052981292) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1130538760359821392) (lf 8389369885) (lf 8389369885)) (node (lf 1693419988130267224) (lf 7674737338654227218470) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14832345229) (lf 900827140743299136) (lf 14832345229) (lf 14832345229)) (node (lf 11953940559313576148996) (lf 9298167931624653324364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (node (lf 141304224751809) (lf 1153056757825585222) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15637749927) (lf 8264952078723155656732) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162629) (lf 747682759824424974) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8707836057283482812428) (lf 1941613) (lf 1941613)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 109962437656616) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 891797948303196180) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413527748780) (lf 9076536752677232869390) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 114359611818052) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 9076861016248450646038) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 878296496611885096) (lf 10537312403) (lf 10537312403)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 140754334580840) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812360920) (lf 972886377069330500) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 1135019269370642508) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 891797947497889800) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7969885227341442498568) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 9003083083436616695896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 936833944711200790) (lf 14027432137) (lf 14027432137)) (node (lf 131407344877742) (lf 1153035863346249742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887797112474035109892) (lf 918841536836894748) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968418967) (lf 7379481348182792060968) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930377) (lf 17181925444) (lf 136904298930377) (lf 136904298930377)) (node (lf 113039213253971785714155574) (lf 8707755005684329529380) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 100065692762246) (lf 878300894926897196) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 7527172400960118521908) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 140754334679156) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 140751984590916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120682653817520134) (lf 92369446043676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745161) (lf 140747891343368) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8707908112678497615880) (lf 1908841) (lf 1908841)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 368681) (lf 117659824472116) (lf 368681) (lf 368681)) (node (lf 16443449493) (lf 972867689868099620) (lf 16443449493) (lf 16443449493)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 13087703092) (lf 3154239499) (lf 3154239499)) (node (lf 136351657132200) (lf 9298077839840896450600) (lf 136351657132200) (lf 136351657132200)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968232630) (lf 1153049058962374692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1269907) (lf 918829992434565166) (lf 1269907) (lf 1269907)) (node (lf 17248559293) (lf 8265060184905422045248) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 8781316786604770230280) (lf 1876163) (lf 1876163)) (node (lf 140204310388959) (lf 9076770970644182138950) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112241189) (lf 7895963154052764991516) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258696) (lf 1062934733606715404) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1117020816129196200) (lf 972854491232108556) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 11363464594523139899412) (lf 123158187999296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441748167) (lf 972868789379727398) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250566708) (lf 891795194289618966) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 114358739894408) (lf 14362894422) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056381) (lf 9371810775139363586092) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1130531064315183192) (lf 15101304989) (lf 15101304989)) (node (lf 141303956300009) (lf 8781541983078813581350) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15101075613) (lf 1008911880586788928) (lf 15101075613) (lf 15101075613)) (node (lf 6912925767) (lf 9150593984532266614870) (lf 6912925767) (lf 6912925767)) (node (lf 7852630117) (lf 7305658325498614562824) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171569856) (lf 9076770976141740277840) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 128104447385737) (lf 7896071240443822080028) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 891797947900542990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 9076861010750892507148) (lf 8389501005) (lf 8389501005)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 136350717116456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879004368910) (lf 972862741596012564) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 909415) (lf 1153012773601722382) (lf 909415) (lf 909415))) (node (node (lf 13624254603) (lf 136350381572163) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578662) (lf 139653010145376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 127553751547972) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511255) (lf 7674593222366639472676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990677) (lf 819747502097350696) (lf 12147990677) (lf 12147990677)) (node (lf 8389107757) (lf 8265105211006091182126) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1130537662727225452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007723) (lf 1107994367903711300) (lf 1007723) (lf 1007723))) (node (node (lf 99517413499013) (lf 1117010366271782998) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 972862740790706184) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1153030365385375752) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 8781713156148537688168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1062934734277804054) (lf 1728595) (lf 1728595)) (node (lf 7449976937) (lf 9076861011850404134926) (lf 7449976937) (lf 7449976937))) (node (node (lf 112711552835723) (lf 1144021518205829148) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953510069) (lf 9371729708147047514152) (lf 12953510069) (lf 12953510069)) (node (lf 778315) (lf 1130522267014070342) (lf 778315) (lf 778315)) (node (lf 140204444672231) (lf 7969930278730879074340) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959222406) (lf 900827139401121836) (lf 117659959222406) (lf 117659959222406)) (node (lf 8523341879) (lf 9150548929844295155764) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 1152998479547695112) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345000124) (lf 140753326932036) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875314855) (lf 100066027552796) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 698139315498287116) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 9076861008551869251592) (lf 66527500509225) (lf 66527500509225)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3359083) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 139650057355316) (lf 1466419) (lf 1466419)) (node (lf 134154915823764) (lf 1130533259848810532) (lf 134154915823764) (lf 134154915823764)) (node (lf 16577880243) (lf 1153035863748902932) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 12885426211) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1130531063778312272) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 1153052357497307172) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 1135002774548742190) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 9298122889031309770816) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 7674521149379438624776) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 9076843028238220197958) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2751766537) (lf 7527046286976412385308) (lf 2751766537) (lf 2751766537)) (node (lf 630859) (lf 1098963530625744908) (lf 630859) (lf 630859)) (node (lf 109412288176133265261412394) (lf 8560181039900245147660) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 12148170901) (lf 112163608428616) (lf 12148170901) (lf 12148170901)) (node (lf 135804250415303) (lf 1062940781927301158) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 7674737329858134196246) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (node (lf 2056383) (lf 9150503889449974857772) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1108004265991782488) (lf 16980353229) (lf 16980353229)) (node (lf 16712130793) (lf 8781587019075087368230) (lf 16712130793) (lf 16712130793))) (node (node (lf 303139) (lf 1135012667535679552) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 698134917183275016) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 8781397851398063046664) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 9076843033735778336848) (lf 3162371) (lf 3162371))) (node (node (lf 11745468587) (lf 7896125283639350624284) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 972862741193359374) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 6124994650483552600078) (lf 139104127639757) (lf 139104127639757)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 9298122869240100470812) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1130534357884059662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 7305649321597894688782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (node (lf 12148056213) (lf 117661435084876) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061571270) (lf 1130537658029604902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 8707800033984021921814) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1071984265065775208) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 9002983976757023670310) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 698140414741495816) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 972852292208853000) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1153052360450097232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 1130534358286712852) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 140747018371086) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740957888523) (lf 878296495806578716) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819292327) (lf 7379472340983537303592) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 138004682096708) (lf 14564384969) (lf 14564384969)) (node (lf 65428660084791) (lf 936838887815807012) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838659603) (lf 1008898686447255592) (lf 5838659603) (lf 5838659603)) (node (lf 12685058221) (lf 9298167915131978907694) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 140754334613612) (lf 15101321433) (lf 15101321433)) (node (lf 2072701) (lf 1071971067906097220) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 1130533257969762312) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 1153052362329145452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 747687708499165220) (lf 14430134419) (lf 14430134419)) (node (lf 909393) (lf 1153003977911222292) (lf 909393) (lf 909393))) (node (node (lf 13758734477) (lf 11543273516) (lf 13758734477) (lf 13758734477)) (node (lf 16711606441) (lf 8265006128515753967656) (lf 16711606441) (lf 16711606441)) (node (lf 1810635) (lf 1071965573368102982) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 9076734923155465437220) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 153933104447496) (lf 1116987276527599660) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325175) (lf 7896107283534492270646) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1152999579059339272) (lf 827427) (lf 827427)) (node (lf 14093884496544902529086) (lf 8781587036667273412678) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707362447522) (lf 123155772080156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 85221546950668) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899561) (lf 1152999579327774732) (lf 136904835899561) (lf 136904835899561)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 140754334023716) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306159669) (lf 7674584207470803320854) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1171593) (lf 13423370312) (lf 1171593) (lf 1171593)) (node (lf 1007679) (lf 7527091331768779194412) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1098992668690514000) (lf 6510321693) (lf 6510321693)) (node (lf 1693419988264583256) (lf 1062940778772856870) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12684861589) (lf 1144021519816441908) (lf 12684861589) (lf 12684861589)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7674584199774221926408) (lf 1990851) (lf 1990851)) (node (lf 141304358969569) (lf 9003083073541012045894) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 92919941079177) (lf 9297942725255005323292) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 698139315632504846) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 8707800028486463782924) (lf 16040943787) (lf 16040943787)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (node (lf 5436399631) (lf 747682760227078164) (lf 5436399631) (lf 5436399631)) (node (lf 1067481769849749676) (lf 8707601871202370748430) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 140754334040102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 1153040261929697302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946329093) (lf 17046683715) (lf 1946329093) (lf 1946329093)) (node (lf 4362575917) (lf 9297969756748374245422) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 1108013062084804712) (lf 1040479) (lf 1040479)) (node (lf 17249018089) (lf 1153051258119880742) (lf 17249018089) (lf 17249018089))) (node (node (lf 88255274378863047984037892) (lf 1008918477656555596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 1130494775062216712) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1107960283043233800) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 9003074076237361938520) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 117659287601196) (lf 7449468943) (lf 7449468943)) (node (lf 6510223437) (lf 85222218039318) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 7969930266636251168782) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42334217674757) (lf 864780749122306076) (lf 42334217674757) (lf 42334217674757)) (node (lf 16577388695) (lf 9297933724652820332584) (lf 16577388695) (lf 16577388695)) (node (lf 15101272265) (lf 138005219033156) (lf 15101272265) (lf 15101272265)) (node (lf 113039213253971786519593046) (lf 7674737337554715590692) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 47832446984211) (lf 783720904101576748) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 1130538762373087342) (lf 141302345474265) (lf 141302345474265)) (node (lf 14020088513050138345532) (lf 1044953867785797700) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 1130537656016338952) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 8707836055084459556872) (lf 16577781959) (lf 16577781959)) (lf 3211535))) (node (node (node (lf 738671712145571973) (lf 3260771) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 4362461225) (lf 105565196386356) (lf 4362461225) (lf 4362461225)) (node (lf 16443400341) (lf 1130512369127571492) (lf 16443400341) (lf 16443400341)) (node (lf 860241) (lf 936830091722784788) (lf 860241) (lf 860241))) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711688361) (lf 9298059825442386935848) (lf 16711688361) (lf 16711688361)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 8781623046772594769956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 153937533632520) (lf 864786796906020910) (lf 153937533632520) (lf 153937533632520)) (node (lf 1581247) (lf 8265042170506912530496) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 141304358953183) (lf 8560262136579375169606) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045382) (lf 972862741059141644) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117020816129425576) (lf 7969732107153134878732) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250681396) (lf 8707610882799672016918) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14026907785) (lf 13691805772) (lf 14026907785) (lf 14026907785)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 140751448268880) (lf 1843421) (lf 1843421)) (node (lf 141303956300021) (lf 7969885243834116915238) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8117414155484147122316) (lf 918841539252813888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940561512599404548) (lf 9371954907919625748556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349)) (node (lf 141304224555201) (lf 8560262142076933308496) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447402121) (lf 9297969746852769595420) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1130494775464869902) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501035) (lf 1153040261258608652) (lf 8389501035) (lf 8389501035)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 112161460944936) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407054918) (lf 1130512368053829652) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 138002668585028) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 1153051257046138902) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 783718705078321192) (lf 12147925139) (lf 12147925139)) (node (lf 4094074909) (lf 9150485876150976970798) (lf 4094074909) (lf 4094074909)) (node (lf 139653010940118) (lf 1071986464089030764) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056315) (lf 1044943972181000260) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 1144026463994478659) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852103) (lf 1130512367248523272) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 9076870059731589120088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 139649520484396) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 972862741730230294) (lf 15101206733) (lf 15101206733)) (node (lf 139654017663150) (lf 8560262105793049591822) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9887797121270128132100) (lf 963877533110681628) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322663) (lf 7527055300772736909352) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570696) (lf 936857584546742342) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113039213249465437307715638) (lf 8781541981979301953572) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 117657878806662) (lf 819749694678155308) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362592303) (lf 7896125296833490157620) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 140754334695542) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224653501) (lf 1071984262045827140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 140754333794312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032777) (lf 1153049057083326472) (lf 8121032777) (lf 8121032777)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 532525) (lf 123157382692916) (lf 532525) (lf 532525)) (node (lf 134155184308434) (lf 1044925283906158628) (lf 134155184308434) (lf 134155184308434)) (node (lf 16577896691) (lf 7969930269934786052116) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 12215148598) (lf 3154239495) (lf 3154239495)) (node (lf 136352328237224) (lf 9298167911833444024360) (lf 136352328237224) (lf 136352328237224)) (node (lf 2056403) (lf 972891879123910736) (lf 2056403) (lf 2056403)) (node (lf 9150697582724241866934) (lf 9003074047650059616292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269899) (lf 918841538044854318) (lf 1269899) (lf 1269899)) (node (lf 2105537) (lf 9298077853035035983936) (lf 2105537) (lf 2105537)) (node (lf 1876131) (lf 1153002877594271752) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106334) (lf 1153040265150922822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2751782921) (lf 8264898035527627112476) (lf 2751782921) (lf 2751782921)) (node (lf 8560262142083443769480) (lf 1130533258238197772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 140746884153356) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 136352327729216) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441748119) (lf 1130522264866586662) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 936831191234412566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 7527172396562072010796) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 1062968269717995608) (lf 1810637) (lf 1810637)) (node (lf 141303956299993) (lf 1153030367398641702) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1843393) (lf 1008913531800387648) (lf 1843393) (lf 1843393)) (node (lf 5839052807) (lf 9371954913417183887446) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637)) (node (lf 1157564759124213952) (lf 1153040265822011472) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15637749897) (lf 8265006121918684200988) (lf 15637749897) (lf 15637749897)) (node (lf 100344237589254090412032012) (lf 1130512367651176462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389500973) (lf 1153051256375050252) (lf 8389500973) (lf 8389500973)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 138549740404776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1044920335634071572) (lf 1712209) (lf 1712209)) (node (lf 1040495) (lf 891790796243107854) (lf 1040495) (lf 1040495))) (node (node (lf 13624270987) (lf 10940022812) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544503578646) (lf 138555109113976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 138004279394372) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511223) (lf 7969741127546529169444) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925125) (lf 900812295390167080) (lf 12147925125) (lf 12147925125)) (node (lf 8389107741) (lf 9150548926545760272430) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 1108015258624950299) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072827) (lf 140750776483908) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 1117010368419266646) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1130522262853320712) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 7969930263337716285448) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 9076861061328427384936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 109962840309806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761491) (lf 1071941933532561430) (lf 1761491) (lf 1761491)) (node (lf 7449976913) (lf 1153051256509267982) (lf 7449976913) (lf 7449976913))) (node (node (lf 11610988677) (lf 11275624488) (lf 11610988677) (lf 11610988677)) (node (lf 12282405033) (lf 7527082322370501181480) (lf 12282405033) (lf 12282405033)) (node (lf 778267) (lf 1044943975603830854) (lf 778267) (lf 778267)) (node (lf 140204444672215) (lf 8560226089090658467876) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1543675913) (lf 918828892922937388) (lf 1543675913) (lf 1543675913)) (node (lf 8523341871) (lf 9298122882434240004148) (lf 8523341871) (lf 8523341871)) (node (lf 9445746397716005191888) (lf 6051171642093026263048) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513899808129212) (lf 140753461166148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127004935774343) (lf 105563585773596) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614601) (lf 738675560435449868) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 1153051256106614792) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 134155184259220) (lf 1071946881670430756) (lf 134155184259220) (lf 134155184259220)) (node (lf 16309182643) (lf 8707836061681529323540) (lf 16309182643) (lf 16309182643))) (node (node (lf 95667109314694) (lf 12886237248) (lf 95667109314694) (lf 95667109314694)) (node (lf 499739) (lf 7896017206044386557996) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1062963871671484496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 891803990382641190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020038606868) (lf 900827139937992756) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 1153049061244076102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766629) (lf 9150359765465805717532) (lf 7046766629) (lf 7046766629)) (node (lf 7181279307) (lf 1130537656284774412) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3211569))) (node (node (node (lf 4899020807) (lf 3375485) (lf 4899020807) (lf 4899020807)) (node (lf 99517816152213) (lf 123158724870216) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1130533259983028262) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 8560181045397803286550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 16643981347) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 9298077842039919706156) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 140751985139800) (lf 14832738461) (lf 14832738461)) (node (lf 16712130777) (lf 1153035864956862502) (lf 16712130777) (lf 16712130777))) (node (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 698136016694919176) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 1153049061915164752) (lf 3187075) (lf 3187075))) (node (node (lf 11611234443) (lf 8265060165114212745244) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1044920335231418382) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 8781325797102559870990) (lf 139104127639725) (lf 139104127639725)) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 3020251173) (lf 9372062967922403770396) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472097464460) (lf 1107970730014720014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 7674584203072756809742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490004103) (lf 3506557) (lf 13490004103) (lf 13490004103)) (node (lf 16443154597) (lf 123158993305676) (lf 16443154597) (lf 16443154597)) (node (lf 8191327264458147414166) (lf 1107976778201088038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 9002947939163911618582) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056347) (lf 9298276000423524368428) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 1130534363923857512) (lf 8523620447) (lf 8523620447)) (node (lf 16712114409) (lf 1153040263003439142) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 1144024267454660680) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1130485978969063432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1044909887320522760) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 1153055658985029712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 663625) (lf 1107970730417373204) (lf 663625) (lf 663625)) (node (lf 8523735143) (lf 7674737325460087685134) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143932939) (lf 783715955829489692) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819292311) (lf 7527046293573482151976) (lf 12819292311) (lf 12819292311)) (node (lf 16711885015) (lf 134150821412932) (lf 16711885015) (lf 16711885015)) (node (lf 69826975162455) (lf 972867685371641892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3691175943) (lf 1008913530189774888) (lf 3691175943) (lf 3691175943)) (node (lf 12685058205) (lf 9371954891426951331886) (lf 12685058205) (lf 12685058205)) (node (lf 15101321425) (lf 1099009161364930670) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347548) (lf 1098992666072973380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745221) (lf 1071941932593037320) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 9076734907762302648328) (lf 16577847527) (lf 16577847527)) (node (lf 3195149) (lf 9076897092324469669996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 1130494776941264932) (lf 16309182611) (lf 16309182611)) (node (lf 7315726417) (lf 7674584206371291693076) (lf 7315726417) (lf 7315726417))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953493673) (lf 7527172394363048755240) (lf 12953493673) (lf 12953493673)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 1153035864822644772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056275651919880) (lf 1135001675037114412) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325167) (lf 9298059833138968330294) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 6051198663690790535176) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 9002947965552190685254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486285992611741450374) (lf 136349911810076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013001) (lf 891797947766325260) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108474212521) (lf 1153003977374351372) (lf 128108474212521) (lf 128108474212521)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 136351656640566) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 91269867536422) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867109) (lf 1153011674626949142) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14026924169) (lf 13690830883) (lf 14026924169) (lf 14026924169)) (node (lf 417835) (lf 9297978762848117375020) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130537660848177232) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164312) (lf 1071947978161815590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832345237) (lf 963870386754863158) (lf 14832345237) (lf 14832345237)) (node (lf 11953832472922519257092) (lf 9372081006510169096264) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 141304358969537) (lf 9076870049835984470086) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 128104447402149) (lf 7527082315773431414812) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 698140415144149006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 9076734909961325903884) (lf 15772246187) (lf 15772246187)) (lf 3506485)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 7315234829) (lf 100066832859176) (lf 7315234829) (lf 7315234829)) (node (lf 7449747471) (lf 85222083821588) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930401964) (lf 8781388847497343172622) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490266249) (lf 3408255) (lf 13490266249) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 123159664394326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 108862053597252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1153049058022850582) (lf 16980549813) (lf 16980549813))) (node (node (lf 3557007381) (lf 17047249022) (lf 3557007381) (lf 3557007381)) (node (lf 4362575901) (lf 7896026214343152943150) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1130538761970434152) (lf 15101321431) (lf 15101321431)) (node (lf 17249018073) (lf 1153052357631524902) (lf 17249018073) (lf 17249018073))) (node (node (lf 88255274414891845003001860) (lf 1008918479804039244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 85221278515208) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 140746615717896) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 9076861052532334362712) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 123156845821996) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223433) (lf 137998776172566) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663206) (lf 8560226076996030562318) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 42334217805837) (lf 878307490923020316) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617327796375) (lf 6715398561528040243240) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 17181139012) (lf 16711950553) (lf 16711950553)) (node (lf 113039213253971786519461942) (lf 7969885242734605287460) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 7896071253637961613364) (lf 16980091037) (lf 16980091037)) (node (lf 15101305049) (lf 140754334629998) (lf 15101305049) (lf 15101305049)) (node (lf 114852565098911132447113276) (lf 1062968266563715140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88858040197222780681601030) (lf 1144050653250650179) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 1107970729612066824) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 9076770936559321677832) (lf 16577781927) (lf 16577781927)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 385065) (lf 109963242962996) (lf 385065) (lf 385065)) (node (lf 16443482329) (lf 936838892849070116) (lf 16443482329) (lf 16443482329)) (node (lf 1657385143260479568) (lf 1044916484390289428) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7527046286980775231620) (lf 12080930868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105565331554472) (lf 9371846801737359360040) (lf 105565331554472) (lf 105565331554472)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363734) (lf 1153040262869221412) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 237595) (lf 900815593925050414) (lf 237595) (lf 237595)) (node (lf 17248559295) (lf 9150485886046581620800) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349)) (node (lf 141304358887647) (lf 8707836089169320017990) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2751782949) (lf 7379454319987958022172) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819656) (lf 1044920335097200652) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1049465172316979368) (lf 1153011673955860492) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 112163071557696) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151126) (lf 936839992360697894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724918087124272316468) (lf 8781397859094644441110) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1712269) (lf 14362632278) (lf 1712269) (lf 1712269)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 140754334384208) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 8560181054193896308774) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581213) (lf 963875884313002048) (lf 1581213) (lf 1581213)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (node (lf 1157564759124410592) (lf 8707836094666878156880) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 11342749833) (lf 7379562406379015110684) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 85221681168398) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 1153049057351761932) (lf 7315742797) (lf 7315742797)) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588385046542) (lf 936833944576983060) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909419) (lf 7674593210272011567118) (lf 909419) (lf 909419))) (node (node (lf 80396297311661228071944203) (lf 3539327) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 65424633159703) (lf 136354475212896) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 118757658394692) (lf 6510288983) (lf 6510288983)) (node (lf 66528440377431) (lf 1153052356557783062) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 99516339626117) (lf 878297596123529256) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107765) (lf 9371846805035894243374) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 1062958370958917700) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 1144026468625399884) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 936833943771676680) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 8707754990291166740488) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 1153052360986968152) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 98967723868206) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 1044920335768289302) (lf 15101206729) (lf 15101206729)) (node (lf 139654017630382) (lf 1153040261392826382) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11610988683) (lf 1116999920441557020) (lf 11610988683) (lf 11610988683)) (node (lf 135801968320663) (lf 8264925063722461151272) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1130517868967493702) (lf 778333) (lf 778333)) (node (lf 140204444672243) (lf 9002902910864219226148) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117659959222418) (lf 864785697394393132) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523358271) (lf 8265060178308352278580) (lf 8523358271) (lf 8523358271)) (node (lf 15101272273) (lf 630578719186059272) (lf 15101272273) (lf 15101272273)) (node (lf 9445872513900345131228) (lf 140753058463812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059377319) (lf 95667980976156) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 698136016963354636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032745) (lf 8781713103371979554824) (lf 8121032745) (lf 8121032745)) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 532521) (lf 136351522422836) (lf 532521) (lf 532521)) (node (lf 120960776290452) (lf 1130531060825522212) (lf 120960776290452) (lf 120960776290452)) (node (lf 16443662547) (lf 8560226080294565445652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1215997189164187654) (lf 12214362166) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136352328220840) (lf 8264925065921484406828) (lf 136352328220840) (lf 136352328220840)) (node (lf 1728667) (lf 1130522267685158992) (lf 1728667) (lf 1728667)) (node (lf 9372063017957162926262) (lf 9076861023945032040484) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1286173) (lf 1008901984982138926) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 6124994647185017716744) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106302) (lf 8707908146763358076998) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7046766631) (lf 6641602571436743295004) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874766045320) (lf 1071941932861472780) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925227) (lf 7674737324360576057356) (lf 1925227) (lf 1925227)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950764670996) (lf 138551351017536) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 122610110881991) (lf 1044926383417786406) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114419) (lf 1044917583901917206) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 7896107278036934131756) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 1071975468972752984) (lf 2072797) (lf 2072797)) (node (lf 17249018103) (lf 7969930279830390702118) (lf 17249018103) (lf 17249018103))) (node (node (lf 15033958556) (lf 1116998271643877440) (lf 15033958556) (lf 15033958556)) (node (lf 98531217821732469624815622) (lf 9372063005305799114848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7969741112153366380552) (lf 7315693605) (lf 7315693605)) (node (lf 1157564758855778496) (lf 8707908152260916215888) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1044928033423917192) (lf 7527172387765978988572) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 936833944174329870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1153052355886694412) (lf 7315497005) (lf 7315497005)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 139649252048936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436448841) (lf 1130531059751780372) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 936826793187901454) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (node (lf 11437512780695877238806) (lf 139654620758136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 129752774836292) (lf 8120967257) (lf 8120967257)) (node (lf 66528440279127) (lf 8707610890496253411364) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 810733704834072708) (lf 900827139132686376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559221) (lf 9298122879135705120814) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 1108015261108060268) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089211) (lf 972891874627551300) (lf 2089211) (lf 2089211))) (node (node (lf 125905692565637) (lf 1135024764781297750) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1153051262549065832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 112161863598126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990867) (lf 1130534358420930582) (lf 1990867) (lf 1990867)) (node (lf 909421) (lf 1153052356020912142) (lf 909421) (lf 909421))) (node (node (lf 13758472325) (lf 11274838056) (lf 13758472325) (lf 13758472325)) (node (lf 16711606453) (lf 7896017203845363302440) (lf 16711606453) (lf 16711606453)) (node (lf 104576584825608356753915930) (lf 1130531063107223622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672183) (lf 8707800041680603316260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972877333) (lf 918841537910636588) (lf 5972877333) (lf 5972877333)) (node (lf 12953575599) (lf 9371909858729212428340) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 639585918440816648) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 7969930297422576746566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 1130493675819008012) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 9003083039456151584776) (lf 136904835915977) (lf 136904835915977)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3408241) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 134155184308372) (lf 1098968479434702884) (lf 134155184308372) (lf 134155184308372)) (node (lf 9224480056519836713138) (lf 1153040261795479572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722761) (lf 12885450816) (lf 9597722761) (lf 9597722761)) (node (lf 1007677) (lf 8264952087519248678956) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 1130533262801600592) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 936839987327434790) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478164998020038606860) (lf 918841538447507508) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1153003977105915912) (lf 1990891) (lf 1990891)) (node (lf 141304359002361) (lf 8781713137456840015942) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 57727112224777) (lf 6641611578635998052380) (lf 57727112224777) (lf 57727112224777)) (node (lf 614411) (lf 1107970729880502284) (lf 614411) (lf 614411)) (node (lf 15906726091) (lf 1153030365653811212) (lf 15906726091) (lf 15906726091)) (lf 3244337))) (node (node (node (lf 2751537157) (lf 3391869) (lf 2751537157) (lf 2751537157)) (node (lf 12685058213) (lf 136352864600136) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415255) (lf 1071947981182058534) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 1153030366324899862) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 9371864818334892130348) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 140754334449752) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 8560262118987189125158) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351843) (lf 963880284506996808) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 1130481580922486792) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 8781713142954398154832) (lf 3195139) (lf 3195139))) (node (node (lf 15772000427) (lf 9150503880653881835548) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298815690) (lf 1130531059349127182) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307900154029) (lf 1153003977508569102) (lf 130307900154029) (lf 130307900154029)) (lf 3506497))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 4094009381) (lf 94569274638376) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472298815628) (lf 140754333843470) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930598604) (lf 7969732108252646506510) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (node (lf 16443154581) (lf 136353133035596) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571222) (lf 1130538757541249062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114357) (lf 1153035863883120662) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 9224227824150015983770) (lf 9372062976718496792620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1099005862830047336) (lf 778327) (lf 778327)) (node (lf 16712114393) (lf 1153049059096592422) (lf 16712114393) (lf 16712114393))) (node (node (lf 29140078370853) (lf 1144024264971190339) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 738675560167014408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 1062924286098440200) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 8781695132953935151192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 109962706092076) (lf 3154436111) (lf 3154436111)) (node (lf 794705) (lf 738675561106538518) (lf 794705) (lf 794705)) (node (lf 8523735087) (lf 7969885230639977381902) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217674763) (lf 878297595318222876) (lf 42334217674763) (lf 42334217674763)) (node (lf 12282290327) (lf 7895981175048344272936) (lf 12282290327) (lf 12282290327)) (node (lf 123709622509769) (lf 138005084799044) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 1044925280483311652) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5838659591) (lf 1134999476013858856) (lf 5838659591) (lf 5838659591)) (node (lf 16980091061) (lf 9298276001523035996206) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 1130537662861443182) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675347516) (lf 1107999865461932100) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1130534357481406472) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1153035862943596552) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 1153056760375722092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 4362461229) (lf 139649654702126) (lf 4362461229) (lf 4362461229)) (node (lf 16443449555) (lf 90170355908644) (lf 16443449555) (lf 16443449555)) (node (lf 893033) (lf 8707610881700160389140) (lf 893033) (lf 893033))) (node (node (lf 112710479093893) (lf 11678277678) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688373) (lf 7896107275837910876200) (lf 16711688373) (lf 16711688373)) (node (lf 1810587) (lf 1098987171132375110) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 8560262117887677497380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 153937533648916) (lf 1135014320024813612) (lf 153937533648916) (lf 153937533648916)) (node (lf 1581121) (lf 9371846809433940754486) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 6124985639985762959368) (lf 843811) (lf 843811)) (node (lf 14093884496544365527102) (lf 9076734941847163109446) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 1130512367516958732) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 7305649320498383061004) (lf 136904835670185) (lf 136904835670185)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3162487) (lf 11208302727) (lf 11208302727)) (node (lf 16308920467) (lf 138550679928886) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003847) (lf 137999849914406) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 7305658333195195957270) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1712271) (lf 13691543628) (lf 1712271) (lf 1712271)) (node (lf 94905178124558540946620442) (lf 7379562415175108132908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 1107999867945271376) (lf 6241755165) (lf 6241755165)) (node (lf 1693419988264484952) (lf 140748628983846) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12684861581) (lf 1116992774085738550) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224751841) (lf 1153052359779008582) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766217) (lf 7896017197248293535772) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 738675560569667598) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1153035863212032012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375923727) (lf 137998641954836) (lf 6375923727) (lf 6375923727)) (node (lf 9298226494919463764140) (lf 9002749776382260445198) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 138001997414468) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 9003074039953478221846) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 774711505823563816) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389140541) (lf 9371765740242601426990) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 140753058881640) (lf 17114603743) (lf 17114603743)) (node (lf 16712016089) (lf 936857579513495620) (lf 16712016089) (lf 16712016089))) (node (node (lf 88255274414894044026257412) (lf 1117004870861127756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 137997836648456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7674737322161552801800) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 1153051261475323992) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 136350985551916) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 891797948437413910) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 8781587005880947834894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887652997285959254020) (lf 900827138327379996) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 17180876868) (lf 16711885001) (lf 16711885001)) (node (lf 113038991888536552793096246) (lf 8560181053094384680996) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 140753864188020) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719085) (lf 1071975465952673860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811084653856798556166) (lf 1144052856904466556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 1130538755527983112) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1153040260990173192) (lf 15503777959) (lf 15503777959)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 532527) (lf 112162266251316) (lf 532527) (lf 532527)) (node (lf 14832836757) (lf 1130517866685792292) (lf 14832836757) (lf 14832836757)) (node (lf 1990771) (lf 7674737328758622568468) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (node (lf 136352328237236) (lf 8265060171711282511912) (lf 136352328237236) (lf 136352328237236)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363702) (lf 8781695104366632828964) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1286299) (lf 900827139535339566) (lf 1286299) (lf 1286299)) (node (lf 1581245) (lf 7896125303430559924288) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 8707529810309797806088) (lf 1990885) (lf 1990885)) (node (lf 141304358887615) (lf 8781623065464292442182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 22542605918217) (lf 7527028272577902870556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 1130531059214909452) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150634525732254580904) (lf 936825693676273676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3342711) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 117660629778496) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1130517866820010022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 1153012774138593302) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1712265) (lf 14362001475) (lf 1712265) (lf 1712265)) (node (lf 1548443) (lf 9150449846254446313516) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1044953871208480856) (lf 16980386013) (lf 16980386013)) (node (lf 16712130805) (lf 8707755006783841157158) (lf 16712130805) (lf 16712130805))) (node (node (lf 1843357) (lf 963877535526600768) (lf 1843357) (lf 1843357)) (node (lf 5839069255) (lf 9372081008709192351820) (lf 5839069255) (lf 5839069255)) (node (lf 7047258149) (lf 747672309497905160) (lf 7047258149) (lf 7047258149)) (node (lf 1157564759124410560) (lf 8781623070961850581072) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15637749925) (lf 7527136358968959959068) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 137998239301646) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 9003074034455920082956) (lf 68726792478765) (lf 68726792478765)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 123156577386536) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407054862) (lf 1130517865612050452) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 8781397854696597929998) (lf 7449960495) (lf 7449960495))) (node (node (lf 9597722763) (lf 112163272884259) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 138553498501216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401673) (lf 138003205521476) (lf 5973401673) (lf 5973401673)) (node (lf 66528440377399) (lf 1153056754604359702) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10537312389) (lf 810740302842593320) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 9298077843139431333934) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1099008061853302892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1040507) (lf 1098987168514752580) (lf 1040507) (lf 1040507))) (node (node (lf 99517145063557) (lf 1008923977362178134) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 1130517864806744072) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 9002902895471056437256) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 1153056759033544792) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 131404458746023) (lf 100067235512366) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329734856) (lf 1130531059885998102) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144045712696983726) (lf 1153049057485979662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472331) (lf 1135014318951071772) (lf 13758472331) (lf 13758472331)) (node (lf 9076653868811560468630) (lf 9150368779262130241576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 972886381565771846) (lf 761939) (lf 761939)) (node (lf 136905775538359) (lf 1153030367264423972) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 9150503893848021368884) (lf 4228309039) (lf 4228309039)) (node (lf 17248821465) (lf 7674476113383164837896) (lf 17248821465) (lf 17248821465)) (node (lf 9445872513900345131196) (lf 1108015258624950340) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96218610196615) (lf 98966515908636) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311039013063) (lf 1130481581190922252) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047028777) (lf 9003074032256896827400) (lf 7047028777) (lf 7047028777)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474180087848) (lf 138550545711156) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1098999269854691476) (lf 1062939682415673380) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880275) (lf 8707800032884510294036) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 7379508371979579588652) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1044949473161969744) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 1153051257985663012) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478020865789331144716) (lf 1008913530592428078) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 9150548936441364922432) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 7305586267904576503816) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 8781695123058330501190) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 7379472334386467536924) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 7969885229540465754124) (lf 7449976939) (lf 7449976939)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170917) (lf 139650862661696) (lf 12148170917) (lf 12148170917)) (node (lf 122610110881943) (lf 1130531060959739942) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641320629) (lf 140747555242006) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (node (lf 1564827) (lf 8265060173910305767468) (lf 1564827) (lf 1564827)) (node (lf 1810589) (lf 1130534362850115672) (lf 1810589) (lf 1810589)) (node (lf 136905775456473) (lf 8560226090190170095654) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 1135012670153392192) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 17181925403) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549)) (node (lf 1157563659344150720) (lf 8781695128555888640080) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 7181033515) (lf 9371846795140289593372) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323595) (lf 1130517865209397262) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 6051207674188580175886) (lf 68726792233005) (lf 68726792233005)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 95669054717996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 1062934734143586324) (lf 6510223437) (lf 6510223437)) (node (lf 909359) (lf 972855590743736334) (lf 909359) (lf 909359))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503480342) (lf 139654889193596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901705) (lf 138004547862596) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 1153012775078117412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 918841537642201128) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 9371909855430677545006) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1108015258960576620) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056435) (lf 1044949469739221060) (lf 2056435) (lf 2056435))) (node (node (lf 6641602578041397330052) (lf 1135024766928781398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852101) (lf 1130531058946473992) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 1153052362060709992) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 117659421818926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728659) (lf 140747891458070) (lf 1728659) (lf 1728659)) (node (lf 7449944145) (lf 1153056754067488782) (lf 7449944145) (lf 7449944145))) (node (node (lf 11611119757) (lf 13087604776) (lf 11611119757) (lf 11611119757)) (node (lf 12953510057) (lf 8264952085320225423400) (lf 12953510057) (lf 12953510057)) (node (lf 1827037) (lf 1062958374113345606) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 8781587017975575740452) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5972877321) (lf 1008900885470511148) (lf 5972877321) (lf 5972877321)) (node (lf 17114341567) (lf 9150593965840568942644) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 7674485120582419595272) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 8560226107782356140102) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 112160655638556) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 747682759690207244) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 1153052355618258952) (lf 128108608430249) (lf 128108608430249)) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1107975678689460260) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1153049057888632852) (lf 2007157) (lf 2007157))) (node (node (lf 1171597) (lf 13087801408) (lf 1171597) (lf 1171597)) (node (lf 516147) (lf 9150395803058917769260) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1071971070926241872) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077785) (lf 972868784883269670) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663780156267462668) (lf 963869287243235380) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9150548940839411433544) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (node (lf 141304359002337) (lf 9076861042636729712710) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7046766601) (lf 7895990175650529263644) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 1130538755796418572) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 7969930265536739541004) (lf 15906726059) (lf 15906726059)) (lf 3375413))) (node (node (node (lf 4899282953) (lf 3416479) (lf 4899282953) (lf 4899282953)) (node (lf 12685058197) (lf 138551887888456) (lf 12685058197) (lf 12685058197)) (node (lf 135804653068439) (lf 1130534359494672422) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104933028069) (lf 7969930271034297679894) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (node (lf 2056371) (lf 9150548925446248644652) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1062977065811017832) (lf 1826911) (lf 1826911)) (node (lf 141303956283609) (lf 8707836071577133973542) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1368227) (lf 1117002669690388552) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 698139315229851656) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 891787497708224520) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 9076861048134287851600) (lf 3219847) (lf 3219847))) (node (node (lf 11745452171) (lf 9298077833243826683932) (lf 11745452171) (lf 11745452171)) (node (lf 990906280989769868) (lf 1062934733740933134) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104127590605) (lf 6125057700878335901710) (lf 139104127590605) (lf 139104127590605)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p37039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c0d7513f86b21b4c867845f1d7e164c1ba513d86b205ec2cd81b106ea0a3c22f86d2a2673ae48978eb922663a6489c82ab226f050489b513b844a036a89ac59b02f60d643cc879f0f3a21e43f98837109220643eb8375035e117c11291350da544e6755859b02f63ae402a8ec3225a205c41b87d703620a3c14a81411cc644de8158e44a26b157432786310a92175c75f51339d72168c898d065225f04fc731512d86b2165c2308374a2571bc476251298ca21aba88bd1170965449e0a08e44a24b04a41ba512386d244868068810a23f1fcc40c511d906e1f5a88dc70d1d89446626583fca22f14dc762511580620d9a889c5a50dae157431b447388ee11cc26d5111a13e2142887c4111d7d44361558130a21708a40d7510986ae15dc1b451078e923b12245c6cf0c52159a244c4890992122a882c0752061440e21d8486a2030a5487650ff871216ec87ec56d1d4543ee017802b1b9143e62cb846b06e943de41b879ca1eb019404750f38afe1c0c2e750f18afe1c142e750ef80ae024400450ed82f6437a875c17b044e06bc874c0d50fa6439e43487aca1cb11ec1c250e3801e002c09850e1801604ca86fc59100ba06c286ec6530dde1b4a1bfc35f06fd436e0378382a01701d4805413988f20dfa09ac139002e04d286cc17d008e067a308c0fb02391836308854d0c19435e2c785baa1ab194c348477181f604ca222c44509b5062e0bc8035041e062a36ac71d0e361dc2368c6d10aae1b520e4c5ad0391434e19e90248fe3225417388010fe1434614d888f0fd321d43f450cf8b4a1d2436750cd8d9e1b3415a8484a19710f432e50c9823a115a863c18103f6009a862c2250c61430e00c8566a1830d640308374a17f014c0308d9690c7216c43150bd84ba0c1a85dc2ef0602086285cc17f0b52159a85bc6350f2d42ae1cb90aaa16b079c2d48067038942ce04087c58f8a42c643c87988fbb21a43ee50af8c6a2142855d0a721560202856c081101e42ae43b8796a15307e411d46578ace1c7c32b84daa14f0d640bd87cf101e06c434f8374a14b16742e5487d82f240140c7478b90fa1e2c41d851a90e70ccc1a4478d8f1a21ca393c30f0e4d428e1ab8366a1431f0c84fc877101d427626384d907fd426e0bc818a8e4f1c543935099847618c284bc59d0b9142561ab856d07420d9a849c7a70f8d424631881f9060d423e2b683a50b7542363468738a11713cc1ff50898e3a14443658756a10f1a2433c8566a10b1c5c34c8740a1070c642fb872aa103210442187fca0ff1c6c27a86810e7941f619f87588e7713e439d507b884e186c7c150798e361ce439d86530b06159a83bc17d0086161c14281ed03491dfe004877f0ef941d62f083e4a0d701cc83550738e3a1ad43ab84c90cb941c628e874720df222441c506d829620f43d9c8750f6541ae1af84810b560e1a834c3450eb5419e2c081e50b9941960bf82a703d2071a831c56f031541161af9044a0c30d0c3aa505f88f20e1282ec6af0a7e16ea821c57f0b95001e00380012085416e1328306a0b30d7c1dc85a10709415e23d8386a0ab21dc428505381f604da3adc71d0eb50e061af8380a0a310ec26d486583f208623c2c78510c9413e6018c0109b5413641b880aa09721e43e2438188f60edc1c050498772411e2d0903ea08b11ec1db83848f9b03f418347898f121f3204fc153013d410e2b685bb1ffe0da2820c35f070140fe1af8382a07b1cbc3bb503b8b4e40e62d7823ca06f05fc81b503186be40c281bc1c70b4616bc1e847258e2a1c927dcc01d026120a67dc8828a06b176c31650338e3a07242d485ad0eb540c62d78382a05f05fc0e4502d820204c2815c0fb02612096412888b107140a608b8111004d409e2ae8690a04b07e4120502389e61152810c35f070d407e803851ca03b0d7c80dc5af070d40660bf85af0391405e276842f07fd405621d845aa027201c3d3c8690f4d40464458824a01f1c6c39d500d90f22012805c5af038d20ae445882aa0131ee441d50079f6a20ea416c84310591fae41688430fd5401640588370f95400e27c8404a0030c7c7f247558e3a1d527ffc80510f2214a7fec667062a1ca27fdc5db0c113fe60fc823c9fef167c2e445d383f2180c0ca821a8ba317442a585d29feb155c2ae862c9fe7152c2a6862c9fe31e444424fef814217a47f2485f8b4a1b3a3c7c78f10bd3f1618b8fc49fdb222443d4feb8e2e142c30d87409fb70c4c7ed4fe9856e0bec1224fe78302060c1834fe38e2e142c19a861b1fc60d227f2c1f9043d3f8e3df87469fc31f3c43b88029fbf0f8426d4fdd8e360cac302873c908f1c544234fdb8e2a13a433387289fb33eec1a44fd78fee1ee643f87b89fab0c8c0fc81911fa60fec10d4fd383223f4619182189f9f1fdc3f0c87f0fc13f361b0836309b53f2e13b8fc09f93041c32f84569f8f01cc1c14fc589d217cc3954fc384ba3f060fc8323060d3efe0a684e902b53ef608381469f773ed43fb47958f2a20ac236484789d21ca23ffc7c30c6b21dc3e746338c66155431a47938f261ffa3bdc77b108e15227dcc86111213ede21d84569f6b21fc43e4889911622227d9c32304351efe444888b0fe91e463c887be9f63109c7d7c5030a393eb60a684e3061a056a290c3df07f9147e29084b50a3d3eae2f3830109b5) (ReplayFast.packedGroup 6 0x16841af917b01e545de75d91410b420d7c079838922ee3a628bfc069070545f61c48382a2f70e2409c5179a28203cc1c490471d7545de03a8382a0e314148385147a2e217328a0ceab01e63aec8a0870f228d45d60f5808ea29b15dc3365141a2823aaa8a3ceb9071a3a8a3d4c8770f51450675d914103e603cc1c485d11d7545060798d6307223a8a898c17b227e06bc14782250262007406d47ed8276398a3bec041011d09e644587ed05cd03ce75d80f30efa09e2887c70f22711df60378e0500d2358c0398e6300ea3a64026801b22720ef42d081d3228e1e7441b87d7223e166409c8ec284f303cc0268ebb1d5609e403280671cc63a643be859b0db21c3c37c87051d723b0c7608463225a194414a91308efb019c74c80631c0a089c02680651cc6166c0bd81f306b21df475c846306ea204440b8879106e20143eb81b3051e0b44751813d1c8a0a1c7609109006e03a46e4477d80ce3a640318e05044e01340328e630b3605ec0f980e91b921df4722916922ea06cc14782d306a63b123bec0f500661df213ccebb01e63aac13c8e990b36358c887806b1c0a01340e9911f0f9e21dc3cb9146a23f05ec0e99140a21f358c731914504f23aac74c804d03a602042cd83590f3e1e743f9883710321f5c1ba8129227d43be32986cc84f3358c0388e63227201b470280711cc607a42d18eab009a00648a2870f0276391413c835905523b0c40990f884f3313c62682d105a6070c13c827f067a0c1c11a910e9027204443c8805102521a62be914a902745a48a642b3827a398a079c2b31ac63aec07986b186be16841e0838288bb05fc80540f39d761ac4079445988b2130422e46c18d821222079ceab0566358c75d88131cc6453c74c886907923ae475180e91b9200dc07948699026398c8a78e9903e6023c751802903e6166c030817b21c6038c1478e05044e06cc82f85690b9e1674887481383e60d6402f886907923ae4751813d08c639140748dc9006e038c702809121de3a642cd822706ea1eb63d68812a1df017c1ac8c4f189a05fc2d181c7038a0aa415182a11d8643e44088879100a44247608411050e3afc16a8235069e0c1a434c05f03e60d6404780110052010401f8ea31c8a372407a80e31c0a1df474c85a3038e173c15485691d86448c87c40f38b3601840bd835901c63814048822710d204c409a80f308be00241ba911f0f0d21a62cd817b051e0aac0d98ec30fb2447c89647ad90d21eb406a477d80c205ec1ac8091044e43bc3be88790f571eac06a517586b21f4443c8805229a00dc7515173a1ce204a8b8c54d0c6145be17d823aa2db038c7025131902e44c4357516988a245a28b5c27f05a9459e15582d2a1cb16841af83bd21c9457e21f84daa2bb15642ad8026a2b30d6414a90f9227e447688e8816a0bf0d643e88879100a0da22eac35f0b3e0ef482f42b39d76175435882b322ba0acc0e58569227b168c2e542b38d620aca895c6b50acd150602a912c8567150c29e91670a820acc8b385410b42457a832c72f0edd0ace74c805322b10abe15782b3060d15062a1853d1d5601542a085a30b3a3a6475f914501021e7441b87d722151506755912b00aa459c8a280810a8244f474c45419d8601542a0914501021e7c3f9881921f2419473151518a6e1dda895d12b1d5544f62a1853d0f3a20dc3eb81af044a4542895c055228a02043cf879d0fe620dc40c87d722563a6489e865322d33b042bb8ea2a2cf3af42b98ea2a163020409f8141005243ec7318e4502c20a1c30845d59d7642c42ea516590f221242a451618b2e0d6487c846b102e1acc898c83710d9202e0bf81c68f0b1e14405486790ee219a858d15d226242c489a91319d56072c898915d83a63a62898c05506b205fc2d19065038e398c1548ec321f2204443c8805226144e609f8eb8a2630d648a2914c8bab3aec89885d50d62168489c8ec322be3a640bd80530b3245668a3879d106e1f5c0d782250b42454611486231d7d452e2ed860aa27345642d0912b82fe07a4351c2a9038d175675d91611d3217548a8912b2271188e2ed86308bab3aac8a2859b02f601541ac80810f321e7c3ce88790fe620dc42488190fae0dd489f81af044a457476186a30a921754311914aa2bb166c0bd81af044a0d648ae516388be0a3c09b51619d76168c8b0870f20ca44bc75c51619d76168c898915f8afa456a8aec59f227a157432785490c4618c475f515b83d2172a899c47d20a544c675d91332262456674c8053228e1e6443c88051d46455e1ab803106d144c689a90b19d72168489846b18e163b12356d0b11009151635885450d5945560189108a2a705ec2cc8295036144d62d0835f077a0e0a899cebd1d763aac89a9132a27f05ec2cd81b0a20f441c75f513580aa4514040879f0fe620641ac91351d3244fc76190f9229e398a8a8c7091d89453e2d19064a29b0da4751513f80aa4514040879f0fe644d474c88190dee0aa42d18ec5227e45342c98ebf0e923fd28a6c35906ea117c36887490c7a3afa89ac055228a020489a8ec30b3605ec1ac87990f3e1e7443c87f3106e212440c87d706ea06c40d786a3044a15242ea85d722973afc8a4c59d0c6144d62cd817b00aa1bdc8a3879d226a20dc14787d70361451e040914580623a8a89ac59f2269450e1558134a283)) (q (ReplayFast.packedGroup 6 0xd64891910ea16b1ccc0e386d901e611f415586d10c82441a399c0f31d5621b473190b51c8a04f475c91150e6542d675580f310da398c85a8e99222b3aac07981d522b245e476150b5838e1b641c381e72306445476150558b1e458c82a90d6838f03cc755886d070e43f40e3817b01e63aac2c781d521ae214443b87cf035e089c8b6480f82f6163c1ac90d710a221dc3e7880f224a06c27e1c3411f85071e0798eab038e21b61c78ea2838f0e1c74c80f31d56163c0e38e452306443c7618817106e21b489b8eb908c242d41c391831d86079c033817f01e63b143808ec10ca21abc320828f22863afa85ac38703ce03cc6278c4d216a3b1289bc38703ce03cc6278c4d1d8a1c3485ac2b322f608de0f3806702fe42d42d48235046e44da159c35122d5071e1c38e9900ce05fc07981e70e663ae415981c70b5245ea399ce991d8a1c341c381e700ce05fc0798c4f189a191c3208ebd1d7e42d42d48235046e071c150830706a21ccc8a8510f870e460c76180f31d56163c1ac837521f2117c88750fda1fa03ca8c1c06703ce1a8a8bcc0f30c823afc2d290faa2cf1fcc3ec5133870e03cc03284511d821b6c76182ab2265458e0bd83590f9e203c0d8916306e9450e2d481c6a26f071c897c2a1060d43fe87f80f2a24f038c1c342b58b4a0ad2159c2a705651aae29f86aaa1631444834505f8076417a857d0af0b7541760bf82a90b5a070a351c17f0d4504e62d5813886d30d5c2b683689d770d6475d4d6382f608c40d7486f86ae0da2239c17b03610ad63a486cc839301c40bf82b503910e1e6b180f303be11cc1d8838708be42c4755912722ce44bc74c813f1cc601cc2408ec30dba0504722886f051e40aa437c59102f606c43ec87f310ae21bc82e512f8f3a44ba893cd6308e60e1c22f90b11d5603cc2d881f500ea04fc73182a7226d446e07986d90dbe3b04762865321ff433c8bd50b181e60ec40ef83590b1e01541ba8817101e20dc43b88550f2e402c8588ec0a037058408e500b8ad61b7c86b438781e6358c23981df21fe406c8b3813f1cc601cc3ce8e990b220e1c3ec87f310ae0504722905305563b0c36e8813a11e3a8a3cec17f20150e1e079859106be077c3ce8813070d406e87f835f01e616c40fa8075203543fe0798d6308e6123c2d88eab07a643fc0fa80f303be0ec456384611d86118c8a18e62a21713ac29d50ffa24e04fc7318071054e414a75dc46306e911ce75c911b08e5204e2d785a71d323afc3f6c17b221511ce6b180f308e60ea4751479d81e601d40378e9922d23812239c8131d72358c3ce8e4508e611ec3f644739ac63ae423988130f3a39148b3802d01e6077c09d8e63222e43fc7618ebb0101459e029918902fe3a6275dc7991d761e7a87fc0730b56459c155834f05a204dc86e810105193aee43c87f3100a215c75d479d90263ae42398d6301e6077c3ce847908f63b0c731858d00a24454564917921fd445607986db1d823b14143835305a91e7675c881308e6358c07981df0f3a398c03980fb026e0a3c15382ab1d323b0c0bd859100a606c43e887d910f21fcc40288571d762b2422886db1d813aee07981df1d763a8c1f383570ada44523cec0f300a244e474c879d228b169c8bd479d81e6077c8a2879d010145e68bc8ea28f3b03cc2c8879d106e1f5c7e39182a313014c0288e991cc6402e153900aa2d3164488f4fc780de4082409ceb91ac603cc0ef8eab073a3f1c37d87071d863b048bf8855106e1e7440986d922d1460e88f8e04a2d30154079839d03be45a4751917921ad45fe2b586db21ad45ee3208ebe9f8f3aac6b180551f8d1a8e2d686a2a21f11dc73150fb81e6191c3208ebd1d8a3afc82bc5db0e9218b281ec5dd09b511ce88d84729027443c722447381e616c40fa903d1cc601c4239835f0b5e415a239c0f30b6240f473181f51ac63aac23984a308ef0a9c09a447380aa03cc1ce858f06b20a9c038817f026a117c1ba880f10ee1e5c8878e4501f611dc02a8c4f189a113c2398fcd102600a487d8099004d443e02a80f3073a077c0168080a07b03cc2d881f51ac6077c028910f00ea16bc81f83891d4644e425384791d8616348bc90ff0db6191c7628ec11d7a0d4c81e5179806203cc0ef917790aa450641b879d010144e603a901ca21f358c0288fc781e616c41e79117228a03cc755858f06b20e7422f8375101e21dc3cb81df0101204e079858f06b20e7488b845f10260dd275dc0f30b1a43fc36d86470c823b147608ebd1d7e1f562c185db0d671cbc30340f3a28203cc1c48ebb0b420d7c7e38ebb0d661c1476086f91d8619448bb85990e1e3ae436c817b228203cc1c4805d08ca0a54357886b10b61f540d881cb027a39148878d6300d21df2887cebb221e1ace75d91410b420d7c07983890d6645fc6b146b3a2ee074c75d91410b420d7c07983891f8e1acc8bb829522723b0a872c7d90a921fcc427484980e64392359c0f31d76460c75183570afa3af42bf8ec10ad245dc029817b228216841c4917900de381411381ad0fa21f6443c87f3109221bc8bd8ec30b3219442a485d71d7e0dfc22f86b30e7e3fca8c3c44909b545ee75180f3074e45ec75c51858b4245f61af917c9f8f3f1c731518381e60e2475d91410b42172289cd17b227146061af807309020e128bdcebb2282) (q (ReplayFast.packedGroup 6 0x192c7bf5123807a21ba203c59103ae06ba1a6c7770eda0d343ad44018802130c2034ec18e923b021b2c03b06c9447e11c85a9205d3aae11c8eaaa15f113c8c34ebb80be3aea404c6730acd1abe32891090d5e20cc4044e0f8a361e0441d4e0d84ca211a705c2010acd38262aa86069b8337040008e0f0c9619243218e091c16384c88f8e0c9d8b16947624dc18002102c6e050138d0e114a751c573012200dc1068df78166404c8514dc1800237047078df7215e448c75151258f520352891c6491d623adc88fc70b222937de1e080690c9637da88dc51502e9445e7f990a4a22b1674883c57d0b9543f62bf859f0dda172a86dc343060d41f62778734a08b01943b84ecf8b4e4082708c28708a5383e0468dc09c0713ac22a4e018ca61bac15a4dff89da0ff26fbc40d2042169c7674dc1800241f48228dff00ce398c87e8df71c06017c0f3808f005200fc0208e011b820fac86d8e090b46441c8798e0f230615dc708836b2242213a86dc05f21b611ac3518e10a20f168c0f590f108b141d6806836a9f8b40341b44eb982260412703c0371f8937fe822907d000241d485390fd1bee37fc7018eb90b3a07cc8788e0f220e43e470351078b3601742318375102a20cc2e886d90df2384414a9128a1fb00042059075214e07cc75b870b0ba141d600090fd20e943fe0948374a1fb42ac000840b1d4543ee11381aea1f31c3c2e850ef8b3e1be42e750eb8b3e1bb487750df84c6041286ec53d2145436e01b858f1f8a43368908374a197115485ac4d107fd42be206840b1d6542ae0349040a14f01a4722509587c2027a625cc491896136a7f4c3411fd142368068364a1130fac851507da0fa003c0328132a10b15f42e6508382121dfa83ec06520fa07cc047507d80ca41040008ea3081641d63258e08a0cf214c831d00d10dd41162128000a06701641138591035d40660b984b2a01744746264ffd8e1212ca7eec57d0b913f161f590949f57170c37b87030cba159a762cff50d993b0e7f990969d833fd415a4ebf8b3a40d275cc40b08123832755c5a903893a867508ead07163a92750c39f07263a82751c64b1d5d3a6614781349cc716bc1c24e458b420e12702c5992155122e2d2848a911716b4866487f80c640fa43cc05921d521de02f916090eb05fc819486d8e423eaa435c39920152186027916890b7014c88f485980c24562427c35921f121360bc906290971c5484148438e364232420c5092109056e0a6815a8e5b1c54396418982f206220c7c179031d06360bc818c82bb05340ae415f829a057a0abc14d02ad05660a6815886cb0d5c1b2436b86ae0daa0d9c17b036506b60bd81ac86eb0d641ba41af82f606ba3a1c7170e851d1638b87448e831c5c3a048378e2a3f1241ac7151ff91ca638a87288e571c5439547478e2e1d1a400c3a510d91f0640087c08f43210c3d04821908621023f9c84310411ed642187b48f0f1fcc3c3479f8fe61e7a3c1c8370f05205e41b8816812b218404a481f90c2207a40dc86110351f8e43a87e28f0321fc3c0481d90fe20722ecc88b0bb112f644584bc8fcf222c3f3483390b621aa3d2c8790f491de643b87788bb321642ec4549909e1522418c84d0a911fbe4258548897b20c425e47a1906a12f23c0c83309790b9e3f782e6812b1e8404a40098f0200223bcc77900111e0e3c180088f0f1e1c0044dc98aba1822627c5a706fd3136030913e8a830e6c2a0485786be436a423c71f2195062e2ba818a90270d8483a473b8e361cea402c71d20f90e0603983808fb301cc82247cf8b46419a082c1510209197638f865c8ea71c743a947578e3a1d5a3acc71d0eb107160bf81c4838705fc0e143e586c20f920b5c14f02d5069e0be81a6834b05f40d241a182fa06820d1c17d0345179e39085e68e731c6c39c47378e361cda39ac71b0e690e161af838484d3060c134419f82fa067a39ec71b0e790e0e18d8846856716ac8c0423780e2453a111c3432111071e03a901881ff13e47ee400180023aac0e3805b102503ce21d848280030e1c07f80010db208dc75c83bf0fb100061c380ff09023a6407981d501e60e1c1598ea3077e3ae41c48e990b2205ec847885310a221e443b88050f9e088c0008037035e372411380dd1c090ace1af838701fe019415983829027449c70247d988f6445a3eac7750d021dca240c1e70f3908de07f80f30dba1b7c7618ec1090216ac15590dc84470da407941b18b2205ec85781b0843b0874176822281ff0e1c73180ff00ae45b207fc0ff1cc603cc74c817b00ba08dc75c81d50faa437c3ec87f310ae03cc0ea81c70b223a8c84786dd1d860acc87d47d581e601740ea82371d7216440bd828f052a3b0c8938e05044e06bc3ec87f310ae03cc88d881285674514079423780ba1f5207fc0f3070e079c3ea8eb91cc6313c626813d1c8a01043208ec51d7e0d4c11b827f0566058c08e870102ea03fc29884529d7b01a481f486d80760da23eac387038e03cc8bd83bf0e6701a41b3c5a7207d071e0798eab10da1ccc0e386d901e60d9c75c86dd0dbe3b0c7608ec50556194c87f43678e66071c8998e4521fa03cc755858f06b242d476186db1d8a3b04751803b220e3a640ea8641214e3afc43b880306ce191c1f387d51d79443e2ed8606a20f1ccc0e391331c8a3a8c01d90fd1d56) (ReplayFast.packedGroup 6 0x1fac784805322c23cdc8d691dd1f41417e14491e31f350a267d080f70fd63c242cd8e391bee36e402991610512453c1418e911cc244c46fb8db9005a3e8407b87eb1e12014c8b0880fa2821f5a144cfa101ee1fac784859b1bee36e40299161101e3a441448e6102823e348a18fa50e0e0b441478f3708e615b482f51439d223e8407b87eb1e12166c6fb8db900a645842b59143034a438c79b828f20be11ca8a1c56b1bee36e42cd805322c23e842a5854d1e6e417c7bfd0c5035d0a2671c817d01ee012407d8289034a067c2a88027218e025c10f480f9bee36e47d080f70fd63c24029916102763984024880e9c7337dc6dc8fa101ee1fac784805322c2002c037806b1ebe3a4471c8f9b073a453c407c1a50ad2203c36c82d506a63e9a755c03106d138e607b806b1d22002c2c0914f03491fae0368eaa81ef37dc6dc91431e1203dc71c81cf0fd6012476a4e399efe37dc6dc8e39009e3cdc01880810f2e18d48a18f0921f63dfc6fb8db91c72013c79b803101021e64806853d10dd465e04880d49eff3cdc6fb8db907223d7c1d38f8d1f420ea47cd859d07120e8c7bf837f08ea476407b91430e1e172429a844f0a9a3fcc31883450eae08ec1a9877705da1cf28b1c7970c6a21823f5c0f722863c246fb8db9039e075c76a91bb1f3508be01683a710dd03de07b8e6081f33e346fb81411b7103de6fb8db9233e37dc6dc813b1c72458c7cd8df71b7200b402791431e12075c8cb80810f2e18d4203817b0b22123c239822f01ee3d7c7d085a71d2201cc23d902081ef00b402780810f2e427c3cc835906ea103c068877f01ea03e407b829b0fd611b28cbcdf71b723e841d7839d1efe3d7c2d387d92325458e6fb8db9005a450c7848e39009e474476a81cf232e3d7c2cd90fb0fae43dc8b18080a3a307bc2c08fa10b3a37dc6dc802d22863c2471c804f03a6465c0a08f5f1f1a166c387885b0b9e46fe3eb83892281450e6fb8db923a23e6c11b8e91228647447cd8df71b72478c76a81d9237e3cda8f1c049237546fe8e88f9b03d246f46fb8db91c72013c8df87cb21ee02041c483a70ba21c3c7c651bf9f4247447cd91df1f4a15e48de8df71b7238e402791891be246fc8d551e18af6448a8efc57f03d2477638290a4a3b707940d251d98afe37dc6dc8389074e17243818f8ca3af01c4153880a85130124144819f065218428eac0490b0e0a2c0d251d19bee36e479b80311f4216a48e88f5f00ea45f42b68e39009e077c8d551d19e6e37dc6dc839d03be38e402791d0a3a715bc8c451d18062473e2b691aaa0c7418c3cc51cd8132204a8e5c02b2393013c04051c783c21e728e1c47508e2136a8e0c3e7214544de8b08df7010236e27d0cfa1226e19047cd51a58506047289bcfa1226e3d7c8e0840901ce3dfa89bcdf71b7244dc8a2c05100a645147485137a34a47048cd8f7f1bee36e48e19137238b00c479b51c39bee36e41d18f36a26f3e848e0919b1efe01bc8b08df71b7202043cc8797201a18d43f68f09226e470c6f85137a26e012476a90891e6d44de6908d1d1e6e422476a81e5226d1fb62ca87eca387037c8e0cfa11bee36e471c91c10c6a46dc784840d08223dfc7af8075209147068de8df71b72013c8b08fa10f2e1f0c04091c11cc2465c2088f5ea38346fc6f883891bee36e479b8391074e3d7c7c684511f4a15dc8c490471daa002c8dd51bf9e6e37dc6dc83a301da3dfa8decdf71b7200a4017802d1daa39848ddc1ef0b0246e614181a4a36f165442d51b58afe1bf42e451b380e6411a8d8c3e7235f15ec851519b8b42466a8d1c5950056468a844c57b2111179e1ef85e6a35b3e942bb91ab90de46a6406879f0101469e0379046a34b465c73051a3846246860409191a16e06ba8b0d16123223e6c6fb8db903a607647848ed5046e01248a18e90a33f05047c6519d8e1e0f0c2e8519b8772215a8ccc5a10e1e0ef42e751979bee36e409d81411d2221247c651958e1e172a8c9c13b1d21453e6fb914f1b7146466fb81df1b71463e2d781c4a2c337dc6dc916103b23b528bccdf71b72458e1c88f36a2c337dc6dc916103a63c228b0c1cb1bee36e40ef8f9b0b0208dc0d28e91229f0a0c8a1c13b1cc137de0748df70396079c78491431d2201740f98f9b0b2207b476a8df1006a082442687c30c6a43ec8c74df7a2c237c48a18e911e6e0d5c01b83eb1bee038c71c809100ae453c0349178a29f450c7488df10efa023c730804301ea3b540bc82090ef21e8c0594df79bee0f248b151439bee453c1e283c92285453e6f891911e6e43d40218ed5043a453c104916108360fac2008aa4a323072c0f681f303ce3b547cd8f090ade46243e186352066463e71c80e5224d462601a8209213545a62c381a49bef45a46fb83bb2312450a8c0c54b207d37de8b48069230237dc76a918d8086023a8c5c3231fc946263589168a30f030c20051819bee07b476a517b80ce023a8bcc40b1ebd45b62ce85cca2d716040d15169a2c23d7c071840b1c71458e3258f9a9bef3cdc01e857b1f1a038c07780e91c723dfc6f8839f04120fac0488df6a2c303bc7bf5159841244fa8a8c0610b361fb28a7c1db039a3e6c8a2c2371e11450e8938f9aa27f15ec84d900510dd44de2d185812267202c0e281a51f86068a358c0690d6144a6021819ea24f)))) (q (q (ReplayFast.packedGroup 6 0x15ec104803706be32fc48881eb17420e44929524f86be32fc64e838f03b6213449c89110f96023487b8ba100aa02028efc4c709b21014927820b127a49548ef92578c8e2f328efc4c709b21014105893d05de17c44a391df0e79495610585750aa20d7c2d482ef098e00d41f78c8d0c8e32642f88cad128e1cf48a091b5039607ac1c48b8d24a70154730524f8aa2493c106893d07de311c0d181e524a3191c64c524f977649360f081a2925b05440a9892d1256009a925c20b1775210e27a83271085492614281a0a48f02b40ae524586c60d7c2425243883e137c056815d1aaa48b2920c58308a548fe2708fd90e5548f639085e109b548ee0c0817f047548e627185e4a46f1a1c22c52358a0a1c5c0a684e30f0148ce21d848ca46310ec2518454a4370a2c90d522f86c20ff2916c4df23e91a2e33d868b0acd48ae2828d7120de146a914c3d5079a16848104d71867235c2913d0090a35031e063816aa44b141453b52239e3e36741c88f3ea44313dc3b386812439474638a91d0a43f17741f2521d865a1ce28e6d1cd09b547ee27e91faa437161c0d35219868a3c2635d82438a221d5a11fc24305ea08fa425c4df1e12212a8e8d1d10e55485e1a287588ed713bc3b552158b0e068a909c5ad038548462708834a41f0c84807520d8982121a905c5b50dd148262c281a28ed71dac807520789ca1caa902c2870d211fc638b869b04b61fc43a25203840a09c2900c585034147fe35e8756a3fb161c2c2873c9ae314146b851fb865a403a8fcc88920bd47de272884aa3eb0f641fa51f38ece47c63418738a3df143c3ad51ed8f0620c27d3c5091f4d47ae19a8744a0bf142c82f482d905a11b2898c4ef0656143c3af8343201e1d5c3ac85fb2261479e05d91e6a3d307e41a28240a3cf02d401351d98d0247128e8c7a111094716195876709de1ce28dec5f107b21cac8cfc7f307e145861ec83f0a28b16d437351438b52070a89bc06d048144c62d29078a24f22243a350a7837a036411d505f8c361d1a7d3c6990e893e8610c8f9b8b0a06927c6c3d9082d3d7e03680269e13221441085169dab07b48c648299052104a748c6270e8d1796086815a813b087c04e85e507c9399e2858db89bef0cf41204447888e136a6f8c6a90e890a6e094829a9b730ce46b8c69b0e89355e2d181c29aab207c3de482d905a224a3f9c7f311093486440878d0dd1347e1f284da9a37220c40f83f48e9f08640fe860687bb01240cf4351836a08ea173c2bf05821742149c58103410a46148829300c2017c6aa4293852235c402e8d568523014402980551ccd0a262bd9188840f160407cc043034503de1e090a6812b3e8407b828901f2348471c8f5f012a166c0f48f08812b417c7c6874f1f4e3e8407b8d211c723d7c1a880f9051245840678df71b72346c68f8df11d2239840f48f09010205e41ac87990f2e412c31a909f213631341ba8207040a0a4c148812b05ce1dfc1ee80949be33e8407b8d211c723d7c76a87970c6a3e6c035905f1f1a1d3c7d3835122c237dc6dc8e611be2025c06d4ed59f1a3e9c76a505fa2861d3e07c874f05113e9e8de80f89f370d448b080f71f42089411c8f091e6f166c0d74ed586a244da690cdf71b7245841a883891e6e00c46908ed50af639848988df09cc342cc8c44d2181f207bc144474f83de3b521a8c0f91bee45146dc40f99bee36e48938ed501f2014402980551d223c248e38f5e81f347147af83511cc23e842d380f700de37dc6dc902120be0d4407c8e6086a347147af8fa10b4e03dc037917d1bee36e41a8874f1be200ac69090f7226d34867cd8f370ada47147af83511f42169c07b806f22fa449c76a828922c221548e8474f9e6e449c76a804902fa0d7c07b806f012e009c07d8e911f423e6c2d3917d1bee36e4018856d233e43dc42a91d886a31b648e28f5f1f42169c07b806f22fa45846fb8db906a243dc79b85e3806202021a8cf9b0512449c76a81e11e12164414191c51ebe45846fb8db90fae101c2398225051e0b3c7d085a71a42347431986311f4e1d3c2ae85e306a20c1c07ec0fd04d147668938ed51f363e842d380f700de45f4144916123a316ec2c891d0a38b37dc6dc91c51bee36e47cd839d0b1e44dc3cb8635213e47641ba51e580da447a8eec06b0265476622f91271daa0a248ec8e9103c245847848e999d3231328ecc28922c204a462691d183c23c228bcc1291899449e7cd91791ebe449c6f88df71b72458402a839d237700bc85991d2a24f3e6c07b80e1224d45e607b917901be37c28d6c23901b5467e8b08df71b72464e0288080a2f33e6c7d085a701ee01bc8be8df71b7200bc0c2828922c2474c0fa87cb223e43dc153808100a23a428a7c05301010a267c68df71b723e8407b87eb1e12014c8b082891daa00bc0408799209644c46f89189228715ec79b51418b3a1bf42e5513181be03da7d2c50f0ead3e3607b8fa1071238e48bc8f5e9c7301bc1b342899f4237dc6dc8e3905120e241b38f5f073a3e6c2ce85810b990a2671c8fa105123d7c2d383672042128c8988e6123aa3e946fb8db91f4203dc3f58f0923c63e6c2b5859122c23e3436f85bb10a640348aa8f36a26338e41448f5f1f42169c8108df71b7205047c6905f88f6464a144cdf71b72417c730802d05123e6c2c08fa101ee) (ReplayFast.packedGroup 6 0x495c94345b9810e022493c8af300860104943814f13b200a4552810d15b20dac343880d15f21e242dc818f18a549e602092870b3a49e2941cb790082191c5e6859d250e49bc1e4927983e643ca937c4c709aa115292bc57f0e061722002c00524ae001493c8bc5209200149375279800a065c0549293176a191c5e6859d250649e41c88bc2a4f300a43238bcd00aa02043cc8797201a412c31a929124f207945df859b21f54a465dd8575252149e6014804917862ee42b990a3045e44249318bcb24f22f62941cbcd05de0c0410f81cb03a607645df8bbb2506202a949c02901ce2f241cb928ca523492c84d8bbaa51b01540a980db04722efc928c1d318bb166c9344005832e02a4014800518ba494402a928d0c8e2fec936823918ea074c2cd9269251f0e4464c528d8c8e32641c88ea2a4a349443238cbaa4a3169c81f838924a2039c94652519d464942946c64717f5317662e800500f2065c054802902a603c43248cd71966077c71c838901b608e4636928b80a61644934526187120ebc71c8cba98bb13642638403000a083403c82ef0602087c1b6926118ba0e5c1e78af2a4c30fb462ec64719ad00160cb80a9005231742ba81d92516001402a8e6107221f1e1cb8c90800b01e40148005071203c471c9260800b07642ba91890f8e1e9c1068e61000a498c059528b98ba07642ba91890f9643dc0cb80a90052054c824928b1cc2472c02a805317e246b4634528b871249841c8839b192a131c26c8405195a14cc21b526183b215d48c487cb209a00a493052658e12333a930d2651919450665b83a7191931760cb80a924c245040f78c5ca513053c08689d8a50f131c26a845a98bb083401482ef0602087c2638c4300a64a2439e8c5d250e01e426c84c7080a2bec630870b15f2199c025811b15b14a260e5857f0e0a4a1c2ce85c9188e0e242b991a921454a1e1f78c46a28349841068079032e0bbc180821f250e497c944857f22823182944c4d905de131c39e8aab0be21014552528781520bbc180821f098e135402485812492116a942c153235949860f481970b3a0bbc180821f10164984941c581052649ce15e85ca9d470fbc75152618fd601e411b8c2701e2467409f8c5090db0bf426a86a32505065e054801100260bbc180821f09b2133c17b84c705fa13544368197047a49840e5927303b2077c31e8c5b1a0616042d186a30ace4a0e924865ca4e70c0417b8197048218f4939528181c60902939c0e31749498618080a905de087c930863d24e51f6e82587daa4ef2e340218c46a4e713642638bd5174a083420292731941498618082f7032e0904054802924ee49842ba86470c7a19246818bd519be466c66180551cc249fe1c88ca0a4ef0c0417b8197047a0bbc10f84d9098e101431e9276a4fb303409d8c2b24f70a9c8715279878643ca93bcbd5194208341f781e11549498631e8c5a832f02a41778301043e065c31e9260a4e70fbc0438aa4a4c3492c26c84c717aa316c939840519420fbc55281db039a4982939c57517aa072c0c587cb209a49ca93ac0db209d49ce5ea8029194249961f7836a832f02a41778301043e13640a784c700860124202863d19422f545d28c2107de08344ec9265032e043456c5265954a074c0ef926198fa340c8efc5a30389229e826836a81530bbc180821f02a2054c8ef80a902fa49340139261114e083431e8bd4914f131c26c84050602053c17b8bd11a26499411e8c790452254c05688a6a4cb0794929c64119fd493e07382408153477c1778301043e054417b815324ea492c49d9273048208f40bf802724ca492c0a788a317a2315c64e80a907d6493c66d8cff01ca494c0ec8ba0a4e7492c496815301b605440a9927102fe2314013524ba4e6492c5e8527589b2131c20252738412083462b5271a4e208ac1138c7ca4e3136426784c709aa2fa4114904ea4db054c06d526798ca089c5f6524d82a2054c93351dfa49a0bbc180821f23be05440a99261041608345dd817d004e15440d181cb24da49be3248bc8a4db08341af8bc517862efc93680610b3603945bc8031072249a2936c55f0ab249ae18082f7213149a60a980db044a4682933c1a302fa1544013526185de0c0410f9260a4cb039c931493b82a2054c49d893d004d498e93183ed07d22f0a931cbc907de3242930c15102a623144608026a4bf497c0e681d91711497e62181d3170d497692e81db03aa310a92ecc53039a31d292dc30105ee496631880e7047549361778301043e477c0a88153249a009c64e82ef0602087c63c817d18ae07345e88209121e156c26c84c7051210143e1893b0c6a0fac66d9259197e40fc824808d03e949660a9859b00c24962926c2ef0602087c8ef8c7917a2054c1af8c9d197e00dc2cd8061249a315c104857b039a426c92d87c2a49b31e41af8cbf00c2166c64e80370aa2054c0d181a70396493467f81f117420e44040879724b718d492cd0fb24ab06bc89d8bfea49b072c63c835f197e327401b838f0ada493492a904d10dd49563eb90330c962ffc0728cdaa49b32741af8cbf071e072c63c8061006e2e8414280811a2e1e648069108a3bf13640a884c702a605fc0138551080a477c5e89255249a315a92acc9d006e15442d48209127a0fac66d924f19fe494c0e581d90b9a0f1c5d05253993a)) (q (ReplayFast.packedGroup 6 0x190488f8bcb17762f540179255178a2f0c94bc05503be473a88fc641106615140ef858b00564a5c88f8055237602043cc900d254b0da4623529783be136426784c709aa4a5c92a8c5b2376013c073904ea52f4a5c62848339066192c5e448338a8a077c01588330c9632cc6488ce380aa473a419c4d9098e4a941ff80050b0a151401581df0b164aac2ed8607255a20cc3cc900d0c96324467591090e5e338a957c22524d94ab63258cd2a557192c3208cdea54b15140ef858b254a447c95591d30c824a5c3e590f70c9620cc66f52ab8c960002953ce3901e14a9601581df02a6163c02a91bb000210242058c5b17ce49a406d82391885447e0ef84d9099e131c26a8c4b23761904029804f00a2330c6348bf1185e0a9c88f529783be46ec3208053009e33d4638928517f1453e6068e01a52e04ec61548338056472c040805300a24a5c614928517c915162a288158c822e92359c0e7172915162c58b99000a176c35981cb03aa2e242d4880b0fd61a8c8eb828f16f62eb45c1805701e249545c8846b109e205431688330e7e16d42a246b3800a2ec45c6858b17322de435585db02a649545c8858f1c022eb435992a501b62dec02d914ea54b453c030805b171208e45bd514f82a2213c1ba8b831d57117c09946b3806e15b44088817201a412c42a90a310ce45fc1f38b87175216143594e018b4a415a602c7570c59219e0ed91d28d57192c5ca458b8b162e3400281df180a2f0c75586410c9632846488cad0bb6453c3cb909f10ce380464685a72042415c316845f19521cfc2c686ab253538062c7854110d641ac6548ca508be3802902c17d02a2131c26a8153253a46b6013804908a9453e8e580e717d93aae01581df10a6215482590f723a60204623813f00aa014c6158c8d238e3192602c48f000a1b6436f86dd098e13546528cad1d5632a22c5c48f000a162c36c86df0dba453c0ef8c04a29f131c26a8ba917622eb4755c5830ca61cbc9028454980b00142c586dd0dbe1b642478031235a3aac401909f0c824a9c8a78c05254a126483552a5a54a331a954d2a90b52169464252a99a5216b463e4c05980a169c2d58d28a54f00142c591ad0c821b7436c848f098e13542c4858f0b22114c60292a5899e13546618ccb199e31a43a48653111546b6018856d20c541ae02a83748b174a940ef906b0f3243dc80688550b16423a835d2a503be15b4755900d10a61904847929b21ae16242c88c05178a330c6658c6923960aa48f28bf0980b054c8358c851a522f748d691cb180941ae83592a720ae04fc61d52a7827e30fa952cb79006e4a940e581db03aa2e1c5c492a7100244245bf91d517514a9e3518bad0b1a123c26784d51006427c3208ba50b52475c5c184871d7640845c852a5a54a16342c88bad17121a8c0f08b8723a61f2c826858aa54b00dc2b690670b75162e2c6858b0b1215b48ab8ba525472eb482b8bb0a543176c85c529f81de0f2a94ec35f07a138460a8814f098e1354708811ca537163436e85baa5331554305529782a211ec099529583320862948c53725170d4c0ba48a7a4ae229a944c3ff0c1545760a8815322b94a0e21885cca4ef1bf42295273847a036a929c48f08a93eae040908d0f31344e2be83c30b9127662ed85c91f561732453c7090e7121fe0a88132831f063c43ec8a70f9502a61c4928910fa428a002c0a905de0c0410f84d9098e00145e88405193a27645d08043249621fc0448cbf1a262ffc0728cdb07d60e2c5794d1381de32fc2058cda90ff001405489d9174221fc044836690ff00146899253000a02a44ec8ba10086315c64e8bd110fe00a48c2927290ff0c0417b81cb039a076c63c8cff0b4607141e0887f048149ce14487cb209a422468bc0ef19b5276600282ef0602087c0548c9d17a200a44ec8c570092345c67f81df075249cc93b86411a2549de9368239251631e2939c00505de0c0410f80a9193a00a45e889d918ae012468b8cff0752077c2b68bff20c6472a92ac3b706cd345e64e89d918ae495468b83890722411c65f52558b02072c0e981a118f2168c939880a9a2f32744ec8c570b02307c93b87990f2e403431a91091a2e4a0c9488cbf24aa31e40f29248a4ab054c2cd885b24a94a462c085a124de1c0c1de81ef0b9d4a0e02a805300a232fc63c8c390b4207948eb5277828204ec0408cf3187201544248cbe93b3076414487cb21ee49dc67f89d9197e01541c88080a4ef076414487cb21ee0ea48e580810c822ffc0298d1324da08e463c49d983b20a243e5904d21ee46148e5908917fe466c66d4197828233ca002c0a913b2001426a84c700821152002c0a9032e0014941927707de2e3293bc005032e02a41778301043e4a0c4ec927706ce2e445cc820d25222e32949c09101654a4626c84c7071a10145795277871202a40cb8005250649e40738b7b1d462e324ecc2ef0602087c0548197000a276493b92798c922e5293bc00505de0c0410f80a9032e2764941820d005249dc2b983ef01ce2dec04880b30f4e201c1b5527785de0c0410f80a9032e00144ec8b8ca4c7072c0ed919d1739276694184d9098e10144ec927701de08349318087154a076c04492791931276626384d9080a0104106857307de16e44ec8649182927661f784c709b210141e2836715e630441c78c1b0b3a) (q (ReplayFast.packedGroup 6 0x10cc824926d21d60a44387894f1a26012c8ae494f899e1c3c1738d13096640ac2cf9232852300142be815102a63aac4a7894d1562009c1658ff7052143ae0a884d502a605f48138eab129e009c0249022a04f07bc8ce4bdd8f36053c219817490ff409c304479b898e1e6c26a887f17970f0c229487f8f3600142be860b0c1a131c2aa84d50b92343c229479b81ce1e6a3eec70522b51e6e002857d0c1615543cd81cb0fb91e6e002857d0c1615543cd87dd8e0a172a3cdd14107720f0c37b82f7099e0014306872f0eb215f430585550aba13542e3879b0d9e43ac15584848f371bdc8a083b907860e24002815302a215f4305855f0ac2009c3d68435052313542678483005205440a781e903de49c40ba8133068e0a4404087990f36412c3ee825717ba486c5e5887f1789486e1048c5b17ce468c6214bdd97ba32a440a8c5ea2830014306857d0c16155434085c8a15b013c42d87d721ee412475580808f5b1bdc5d2830105ee1eb411e926d16f610448248b908f5b1bdc002857d16f21eb430686090aaa42b421885cd02a60544002857d0c1215842af80270aba07940258bb10dfa046c34850c5a12602ca856d0ad03d24a0a856cb8d175215dc5d2830105ee2e2411e926d16f601648568b89170e497c8c487ff0fd942b60f792828f5b2e342be84c709aa1eb40f7924923c6116a490c5a303ca172c14982bd10151eb65d2857d05de131c49090ad0f5a2e1c4908209099e13540f486a323ae46745d68b83090e2e642328aa6a15b2e1c1048ba506020bdc5c4823d0452287a490cb870b12168c2d08b8924be2e44114806105121ffc0d747ad8396172c38587050e711bde00285db0dee24843d64eaba2820e6c1c88c949a1f0bbc26388a699f300bc0158bba986718b43ae91fe924315f48a586090b3a0bbc26782f7098e18b421885c90eba1ce43768756902b076414447ad800a1bdc2a28bcd173a326401587ad102a314c144857b0f9643dc4908e612396014c5fd928518e924861c4839106ce32ea40acb9d0b0a20542c2914b0f5a2484619804f250a2fea619c58522960f9c3d68c9901021e6480690a30aee341c6198365183530ce024921a924331d4218805306ce020465d879701ce166c436c63510b62fea3d6c5db0396074c0ec8c7518a605fc2d48585249a21b400985668def00142a2830105de080c10c8585102a248437b8bcd0f5a33bc61981cb03a631d42d491d7027e30d2619c2030b0a20543d6802b1866169482b8d0e986733bc2c2817d0bb6133c17b82fd09aa342c43f8cbb06be169c1b385670c5a19743ab872f0862181a43fc055215a15023d6c02b24aa32ec02a87ad0b1245742d4804918ea306c0e9813b010230d43cb887f213e117c83547ada4aa32ec02a802b1866342c67c81cb03a631d43f581c523ae2fec1128c3501221eb44274cf98b2e01540a880810f2e427c427906b1d5630d2619d25519761bec67c8c33068e343c3a485330ee933e60e581d30d4631d2619c05500560204311879b044a1f7412b46f79242151400282ef060208642c288150b3a4994619925b0dee344a619d0490b3a00142c285db099e0bdc93b875718661c246894c338b3a2f2c65b8cf9005601542cb92a701021e5c31a909f109e431461981af046e31c2953c1cb252f1c2c2e552778b3a18b2932c59d000a176c17783010432133c17b848f24b6499460284d5091e131c93b5265899e16742c285db029e0bdc2e484310c0e18b43ab875f0ec205d292dc59d000a0bbc18082190b0a49942e581e50bb6167492d5265898e1354376845292df1ad431649218a8a001417783010432054c0a8817d098e13545ce9265235a4124009926517322e442ce8585099e13540f785cb034a1be45d6848308c2248412a82c712dd49962ce90391a2520561c48367102a2e445c68b9d071a16742e48b9920731c245d84815871220541c883a7197632dc2ce92650b9120561c48c8d19320e6c2ce85c9192a1c2465645458a8a205481c838906ce44ec1d883a9073a338a89dcb91071e2e3281cc8150a8a0e2481c8b95072a4a9c5c850398a8a20541c483af073a4a9c659483390660ea41d78c9090672e541d08b8c902b151440a83a90dff1904650458b86020bdc0a980db2072215a2a2c58b0a8a077c419929700561bfc89d8cc7240b01540408799201a19041b48ca0a2771bfc2c5883322760c0417b8153076e40fc2d7823d01b649c451d513b8c8233d288fc04f00a22fe43ec8be4998f190466146ff8b1620cc88f86ff19c6151494b802b000a16140ef913b240a495466385890b5231a402992690102458c5f84cc78ada176c015863120ae332c2c692ab0f3243dc8068855214616ec1f386db0c0e1cbc66352ab8056472c0408bf100a608e463452058b16447c37f85b1196e48141b3513b8bb616140be84cf05ee44ec65b835f0b4e159c810862d0d861d5a89dd255199d338e64a925519191bfe00285db0a8a162c419911f252e00ac2c281df0b1e015404087990f2e1e6c87b87a5213e1f7442a906b08be338c64a92ab0ad6329465681530a661bfc39786090c0e1ddc10183e7068e4a4c12b913b17d94aae2c781510b761b646568ec11952213c0998c2a99c715142c58833252e077c0158ce2a52f2f2c5e1864117aa00c492a92971789447e41985450b16) (ReplayFast.packedGroup 6 0x2aee62f8bc4939f00142a2804b06ca27d426c84c7139e2aec5c383ff206216740be857d0bb618b430382fd09aa109c5d8872f20ae1d7c32e898d0acd2aee4e7836517222aec875c4091749423693980f095770bbc1808185043200142a2804b06ca2aec4fa4d0f8afa343a4e7c365139e0e5c1d18c8c9a1f176c2ce86091823343c2e449cf86ca273c6088bc498bf10245ea4c118f36190c5ea840b251a2ed24e7c54500960d944fa800509b20c0417784c70056273c0c287dd04320ffc6468869180b102465049cf809615141b289f5000a136418082ef099e131c26a89cf0432312c2048c5b1577427443449cf98be012c2a2836513ea136426383ff180a07bc0a9815102fa053c8468aa5139e247c0138049033230440868abaa11b074c8468c68980b012c2a2836513ea00140f790eb099e0bdc204840b230a176c2ce91150e161be4602518589b20c0426782f7098e13540a9823d24e943ae2be8d258b461f3c2e5870f0799317e015804b000a15141b289f50afa13642638203041243ac3cc8797201a427c62f83ff10d207bc3218ca1221249246924c5f89b2133c26384d5189601548c281e9046e1a8c613884f18bd461602a925f1886102c2cd926917cd43ae025854506ca27d4875805500a601446348237185d43ae01582510101423611b91e3185e04ec6084b3198b6478c61049f589b205442638153179a2e7466b8cbb00560e5c02a842113ea0824629817d07fe0f3c64c897b004e012460d908d0f3202040e9813b122a31d24facbcd173a335c65d8421072e13640a8814f098e054c8758c5302fa0ffc1e789f515e625ec01380490332306c0868b30a1d7108402a83970056054c0ec84090102398468187990a7a1e949498bfb24d2036c11c8c7486cb151402590eb19ae2e745e6815302a20d7c1b2817f004e00a464c87dd18a6012460d917d02a605441af817f004e00a45e68cd70fba471c629517d827630d23eec3a30fba20528acc17f03d22f62875c0050afa0d9402584cf09aa07a43ce91990d46121c9148e44a16f42dc64a83a319a542de1d383ad19211bde0f285ca8b17086430643658096162c2d0835f09b2054426384d502a60d9485b817d004e0ffc02486f7077a115285bc0050b160d942ed804b0afa136418082ef098e0864944436586ca012c856cb952063190c5d24bd98afa0bf426a85db222a159c38286f90cb90d96002858b0afa0d940e581d324be478c8cc8c0b028231c21b2c04b0b161684002857d06be1364180815105de131c0a98365177e014c81883ff0f362f0c04087990f2e403431a87ed17aa176c3058607043205f488480270ace2f640c986732229422604090b70fd940c61b2804b17920e8c5e143658b1646141b2502799be0e8c65046f7800a15f4180815105de054c2ed860b0b9a08640c9817d004d0d96025858b0b4200142be835f09b20c040a882ef098e0bf426a815307fe0d942ed860b0c0e08640be80270ace064c88a86730cba1bc439c436580560d7c0a881530dee05f40138049204e014c04087990f2e403431a87ed19be328461083eb06c9409e37b815302a20d7c0be802700922f76605813b028230a44248c708def00ac37b8c6d18ca310c14487dda00a422237bc02b00a602043cc8797209618d43f68c5b05123282357cc6d18ca310c1f5820915e5162e0258545179a2e7466b8c751932014c0e9802b07d60e8c04087990f2e403431a90a30a7a216c0d792af17f5012e2a286f700962f346818b9d00561f745ee86af18ea074c02987ed0fa21f5c82590f701020e242c58bfb204e45740248c99102a314a357c35f02a2054c0bf85af004e012464c8c5303b20a243e590f70d5e409e8be91ca97bb15140258b9d0fba0c0437b82f717ba162c1209027179a2fec6818c1b193242b48188c74a15b0d5c048804f005605ec8d187ed074e1f44677877f070203d461a50278396074c8c78c7497bb306c1db814119dd2ae601581d922b11f762a2804b0fba32ea4a7c151029e01248d24915a4f630d23eec54500961bdc68184110d5f039c5fd404b8dee001418082ef05ee15f40258219122a2de45d2894f204e2e4435781e5047a10449368b7a8d5f2e942c98b8d006e0c0417b85cd0b960f0c2088b9916f649b411e880b051e1abc37c8bac8d5f172c36c85cd0712118435787dd1751253e8ae8193009249bc1e190390ba12456177830100960864002857d0dee0bdc073824117ba24541e1894f0f9e173493885a124362ac248ac0e706021bdc17b82410f36136426784c709aa24542c485a30b42167c938915b21d61d6c0e990ad1572186c827491581ce0c0437b82f70482054c0a882ef009608640be80050afa131c26a902721d607148d69271122a486e0e9915b98fa31a48a0c41117d143ae37b80e706020bdc120815302a20bbc025821902fa064c0f2802724e2232a813c17d02a2054c1af83b9204d2f760a9815105de0c04025821902fa00142be838917ba3aac1af85a1204f009c0c985cc97bb0bbc180804b204e08624a7c2ef0602012c10c86f701ce1f3c93882f7048205f40a881530326232c01347ad847a49b23cdc02b00622f0a025c6f706020bdc9278bdd0f3649b437b84310f5a253c938804a929f072c92f85d1058e0a4a3d6c5a3052307a40e2404b800a1eb43cd86f70862))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2207c0af08222e942d48b7906020bbc311821f1742083450f4145971a21bc1b5838907ce10da057cabb17320db41ac8b790122033c025804d0602053c17b8b89047601dc0bd859b044e047c078841b0a6a103c2088ba50c6611f409a828f03661f44806814506de02bc5bf8451171a2ea401b9108815f1e94019877f021202bc0588203041a08241f38ba1170e16148a5414593be2c642718519107a1ecc0a28033210511f60a7853502ea133c17b847d06a61d5a57ac5a922b12aee0258c0b171201c45c1848f099e13541b6848515762bd42318b7906020bbc10f8ba1041a28aa57ac301019e0bdc120804b036e01c45bc804d001630cc57a8c05841248245c34af5971a0e345c18463091e133c26a836d090a2bd4602886907a130ce18080cf05ee09042ed804b038206dc0388b8308c62de402680190016006c17784c705fa135410182190b0a42e40d28c050c0e1a2c32e90570e7130161f38b8d006e0e3494987a30f4e427c40390dd06e92aee55d841117492aee2d48b79180a2aea605c48f0096002c26384d50352302c0e5925f03aa2e742c091e3034a0a1422b4c0b819e012c0d482f7060208ec2cd804d21f61f5c2088817174a30148968bad0c661d245d84c05871a2e325e4c6bb09052aee5c68aa78c463a8c5d049f582a2053c0168cf9234a2ee2488c13d181516e601e857b0b720a223cec5390e710d962a88553004d07162af85510862182a025c0a901de012a054c04b000a1364263836507fe07142d480a90f3a335c0f58abb10151e760258005098e13543ce89110b0a010c0d290770506116a488c0a9038a1e7402580050bb6136426383ff06020bbc26a821913ea00040ed89110082182c2c1845a8153012c1b2817f02a2054c5e480a9039607ac0f18c0506be2a9a602c64b1932314c65d83eb006e08242bd909b071616e680290a28153192c002836509b2131c025817f07fe07142d4880b15761fac5e4830102a20bbc0a98c9907d600dc602835f004e010c020821918a6306c104857b015216e4579839f19dd30165fd840b19752aee2d485db099e0bdc55d4bc986ca07142d480050bb6136426383ff099e0bdc3ce880b0c962f3455dc57d222a30cc303479d8096079c1b241c589b2012c1b284c702fe0ffc0e282ef0602078c10c8005010e31720e2cbc9038a337c3208cd6838b012c1b2830105ee1e74021915d03891e76025836517921e7426c84c702fe0ffc002830105de086462e8abb0b5e022481f4abb89b2131c1ff8abb180a0fac0448af307160e8465d4c05980a323262ec15102a6009c2a8855f0c151e761018c5d0f3a27d262ec0432499312e5e6820918a51e7626784d5189615142d7879d0d46408481f83bf090d312e1b68abb0412190c62d4bc980960d9418082f703d6168c0e2d281038927d65e4892d84120002489cd2517850d9649683648a8b136426784c709aa2f141048c4a86cb0c0462e8365000a0bdc11d89130a8a49c4357893b13ea219c3e5904d1c0e499a4facbfb044e31d249dcc43044e2f9a357c5db2291151648982f7060208ec1778c5d0432053c2a2892b114a02b484e89508a8b0d9448982f7060208ec49d82ef18ba086402584d902a2131c0a983ff0d5e15141c4802713ea49748188209188e0e846295031810e2a824fac4d9099e131c26a89f5208e4232357c36512260bdc180823b12760bbc62e8219009613640a884cf098e13540a983ff0a8a009c818925d0d5e0f04846d08d18d11abe92e84d9099e131c26a90470d5e42360e68c4aa06302240438ab092270bdc180823b127631741b2804b178a2efc5da8bbb039a089c1af815102a627d48ae8027207e023448949f589b2131c1ff8089010e2ac420e8ab292770d94496893b13e92a9e043802692770c0449684d905de317410c83650096131c81883ff154e0fac49d908d04120224579493b92760824846c40b17cd40c61c58aa68f5b0c0417b87ac9a4b08246234c5d86ca012c00284d90602054417b84c702a605f402183ff22ba009c2a2892d047627d462e862324e131764a983eb154f102c5f649f588162ed2496c0e3009515161af804b178a32341f580e306be31a418082f704762fc4113895286cb012c0a8815306ca32cc1af854502fa010c013454598da2f24025830105de0bdc10c800104120734071823b17ea089c550808712590d96636804b098e13541b2854503aa073466b8001139f478c83b845a8a8b2f240258545000924460a88153121e244401345458b3601840a980db17ea43ec3e884112096337c2ed86310b3a457466b804323a600021b2c30105ee038c11d404b86020bdc0a9804b18ba423402589cf172a0d945e4854513ea0c041779031043207a400082091966349426784d5046e1a8c2468c3119ce11ac5535031809615141b289f5139e2e54659879b1a4a01540f28c91072202043cb909f046e1a8c618884f19cd34960ec800123c608dc60a813b1861317602589cf172a00142a2836513ea15f462e81cb03a607646368d250001317681880050bb61514025836513ea167431889cf172a32cc02a879b06020bdc8c2823b18ba31b28c2c0050bb61514025836513ea1674318823901e140c60258365139e32cc5ca83911921317e64680550812102c6508bed0bb61674318823924a231924e7c421139d) (ReplayFast.packedGroup 6 0x3aec94d8c391a3a33be032910c98f32f4464e819718ae15ec01e8c1f871221ba5eccc9d032e315c2bd803d17a20e248318bd9197e015464e819718ae00f45e88bff871207640404bd9993a40c40cbcbd1000a336c63c804300922e8460f8bd9197e0edc0cb4bd998f2010c5d08bd10712001466d8bff19e60f0c67f858f17b21e5c84f906b08be31e40248c1f00862e84005815119dd2f665e8800519b62ffc67983c318f2010c5d080550092307c014838901022f6409d927b187133be09d813318712ffe63c8043174201245ff4c7998f233fc8f18bd118f233fc0028cdb078633cc1e38bff174131e65e8800519b6131c26a8c7917420f142298c7920ee2e8263cc17d17a2001466d815102a631e465f835f076e009c679807319dd31e60ef8bd100aa32740188389239d317602a803123552ffe0a08c1e97a3327462e8bd100ce01c45d08c3917fe077c0ec8cff1c0e315a5ffcc5d17a2019c5d0803100ea32fc846804d00160c04177814f02a602043cc900d20962ffc29e858f214633fc1f387cf18ae086c84d80cd24952ffe62e8bd100ea32fc8468067174200c402680810f2e427c0388c39000a336c26c84c71d7633cc29a843701da10125e8d08d18ba013463c8d17174200c40e98bd1197e166c859800519b6047c073807697a331e468b8ba103a600c48468c5d009a001466d806f17fe089c040879701da44940488bd0a16730e40358bff215b203c42d508d9a2e2e841d48391074e33fc65f8cf3211a40c662b857b18ba006c005812b18f2315c0e7806f17fe0134113903117a202448c491250f8542362c081ef2331345e0028d16a06300140768cda9a4b1ffc84d4c5d800a336c201c0ed009504ae0a8815302fe01d4013400582562ffc692840318ae32742bd803d0836131c26c83fd02562ffc0028bd120622e841d1804f18ba46aa841c14f252140c618082ef029e054c01f821b019931760e5840318ae073c0ee8c7918ba33fa619c57b007a2ea6859909a880700145e8815102a605f40238ba918f230cc2018027193a0d7c65f80610b3640c406e8ba10062074c9345031800a2f440a9804702a2100c0be802706be40c2201c403009a30cc5d48c7900d201bc5d08bff193a00c411381d30c96020467f87970b02168431a81af0b32347437c81ef0b9530ce619908d00d2420a846c00517a2011c0be815102a6009c1af9083993a0e2c65f4ba9975201b403a90319a4a2ffa703d1e30276307a692c40b197d2ea60028bd1008e05f40a88153004e0d7c201ccbf0256102c5ff412b800a037c5e84005814234945ff9083211a2ea45d081d320622ea45d08d2517fe106c0508e0719fe0014015805301021e5c84f86350f3205ec26c84c70142100c0a7806f00d632fc61c83590b3631341ba81ef0256284c4d880a50efd381e5d48ba10056014c0408799201a381c64e508d98f201b4025503198ae40c464e5083975230ce6198ba0a0632ea45d087dd80561f725d4cd2517fe02845d44d25814234945d0840b197e01a40024d25819e106c050807901e133be09f8c3898bb08dc2d184cf09aa01d4351903f20420ef42434c3387463272602c0d900952f6663c81d719fd2ea6031800496ff0e5c9304b7999be1fb46364af5987604fc67a4abb89d20c6c3954aa783a632224efc3a9076232524ecc1c1081a21de2058cc28e7f01d48c7440f89d21caa0e0c4d9099e131c26a8bf5209e10245f8414583a6077c63a400380062dec0a280e724f22e820a2c1c10096000c5bd806f172201b45c4859b00d62e0c026830105ee15f42078ba5047a08a43218145172a2ec42cf86f10b96172468981cb07122e643f6911d1d75103e0e0804b0006103c5bd46b3a0ae41e2327c59f0df2172a2a1c019003616745ec440f8b3a103a23ec57d0032006c17e84d50b3a2762207c5db01b218c20e0c00316f62e7432586b2828b2e0c5c48b91099e0bdc17e84d5175a0adc246846b052a2c32001c04b00062e4403a82f7019e0c0411d8073099e13540a285a1081e2e8407883b90c7a2e945d886310c660dfc2a6874903821722207c003172205142d0804b00ea0bdc06783010476103c1dc86232159103e0a2857d00062e442d0804b00e617242d084cf09aa0dfc5d886f103831c2424341458096000c5c8807505ee033c180823b173a191c5d08641174a02be2d3862280070514057800304562e942d4822506da2de40e081e5173a0db45c6913b154d07065bc8b87041200d40e581e9173a44ec89f8b8c828b2aec5cc8b7906020bbc0a28219170e082423e9263140d0516057800304562e941129143028a2e7414785a9009601c45c1836d16f2006c5c6913b1d462e842ed85850c5e42e439f864f0d8a21dc5d641458096002c00d830105de45ac57a821e80072de45c6803700962de455d8b99015e01c45c1840f0602033c17b824108fa01340e081450862000a0a2cb8d0a6a10dc1c483c31d462e745d0856d0a86200c0a24543a13e213c9514003971a012c5bc836d15762e6405780711706103c0db847d009a000c1ac80910016136426383e7080a2dfc5d492930f461de42a181792146277c5c34ba9840630125bfc803100e1de43d3817901662e1c1019208800714d4048804d000603d45bf8451171a2ea42bb81451817449440149df8f9e44ec5ce447d819e)) (q (ReplayFast.packedGroup 6 0x2dfa5e1c04f223e2fd25bfc4d9099e131c26a904f01c2337a3e2cc47181a161410b8283034d1bfe0dd86ff0f8a00a4018802f0c9600140a781531566033410b8c468f8b192c5bf8197000a1f1402a80810f3240345e183e715422aca5e1c19700aa02043cc904b201a00140a78153019a080c10b884d25491f160cb8005029e054c65983fb01c203345f88203042e013c62480810f8a21325dac04f01be2fc25bfc0050bb602ec05e8047008a065c5bf879901020154029805118d249ec6174b7f832e00148258fc5181a311c2b7818d0c1609bc2c18ca48dff1bfc663819724092bd610180cc95670fec64846ff80621bfa4a7c2170199244e029800b005249a20ddc04b037601b44898aa7032e012c0dd806d1226253c5598b7f15ea00ac61c4af5809601340cb80810f2e18d4203861f009601340cb859101021e5c31a8473051e427c17b806b099e330c61d8af510b20dd4694845f0df61b44841875896ff012c0268bcd18ea340c0159088922706ec07380050bb6012c0dd806b00da253c0cb8913180a2dfc65d8c75186a21645d08d0a96ff253c0dd8913009601340cb8b7f0fae43dc3cd808096ff065c4a781bb1226301400285db009601ac0368ba116fe31a4617910119952dfe02581bb00d601b40cb864b18da30c442c8ce692272dfc66b839d19650da687f8c4c8377253c0dd8369122632ea557c9f5183641e24fac4cf05ee0bf426a865d0e5e1d5a489cbf1032e2f140028aaf23961e5c31a903318d21e643d2802b0122161402580190016006c17e84d5198e176c2d490b90c6218b40db81a50346080c05983e70c0e2ed46674369800a06ec2c2894f00960134005819712260e746218369005602043cc879721ee40343d2909f10aa2f0c4fa8641180127d60388be50c2627d25e1c04b00e200142c280190016006c17e84d5012210444fa8c3b0bb616a485c86310c5a06dc0d281a3040602cc1f38607187e2ed634587490cb927d62c7804d06ea117c42789f503524aa40028ca11952415c65649f583524aa400285850016006c0cb82fd09aa15b485190d707ce1b640f081a5050a27d432e92a11a5127d600c801b05de131c3518ec10bb641e43034369873a065c5da89f50f3240343cd83691785310e3cd8079009601dc2c7839d009a065c04087970c6a427c1ba845f18863a645f44c43873a012c026819701021e5c87b88550c6a1e6480682f7060208ec2088197073a001426782f72066456c2ed86310c662e84954875722fe3204397860718ca0f9c550c56d2145244e025804d032e2f345fd802b154202043cb8635122630d40388c751857166c42d491397f62f3402581bb129e01e408f891300ed306e2ed87490c5d244e002800b1542104468185a90bb601342c280190036244c10181a3177706dc3184913800a176c048802b032e0bbc26380810f321e5c3d2909f0166213c1f38d0b0d66181a0ddc94f009601340cb830105ee42ec67c8ab301021e6482589130376089411d81b71776314c5e68209140d2eee025804d032e33e404087970f52306c5f391971775306e025804d0ade065c8dd8c5d1785244e65d8545109a31220ddc04b122601e40fa81bb009a065c4a78ab3183630ac4e591bb187319045ea4c2b8c46001260dc04b009a065c67c894f156602043cc904b18a62f341448c9895672a8465d8aaf87523232550c39d251d272e5f3841118b5244e03c894f01e242ec0cb814f1836272c55083170a8a244c1298391155e2ac40b98431156a490c5594c1ba1760924503494f80f2012c03a894f03ea0bdc0378301047601340cb8005015e306c63a8c43177e30ac6324c1b8096013460d8d0318b62f546508c2b875246ea60dccf92176012c02687ed0fae43dc0408c1b04622a8448983a91895253e17b804b00de0c0403a823b00e601340058005015e065c4a78c2b180219045fd4c2b93ea1e5c31a8aa710c246dc6814aa798ea190463e494f954e0ea4615894f0276303260dcbfb07522fb25d8c06f01e12a9e61a894f0276306a4fac081239627d22a1d01f0e55070e7d890070e55065e00281458396070c0cb85430b0a309c025800b034a0a0c0a2807103be45f460d454383be076462941978386065c0e58003173a309c0ed8b868387072c5d88c27032e000c0e185a30a86420c55345439762072c2be8c270096002c0d2828523c61354263845683872ec40e58c270096002c2be81a5032e000c61c85430b960af4553830105ee01b412081c2984f011c6134bb1832e072c92f85a318ae30e45d84c57832e497c0e581d90b46318461cc57d252d1a8e18082f720ba44dc35147858f0a4532381c3c30e061742613c585042e068a5ecc0850151065e26384d5032e02a40338065185207540e68c35139e309a0cbc197001600fc025436582a2054c1b24bd185de131c306860b0b061ce2488c15102a6157c2b08026832f2444077811f0396133c17b82fd09aa02a4031806700d249742be819707921c3c87782b7091a40641694197823e133c26a84851c22065c0e68dc0815303bc07480a89223072c2c2891103492e862d2863092230a0c83b9286832f24446384005800a336c5e8819718ae2f645d083c719fe076c5e8800519b62f645d083bb197e0f1c67f858f078a33cc64e819718ae15ec1c4815118f2200c806909f10a6) (q (ReplayFast.packedGroup 6 0x233bc62d0c0e0da42b34547800a08bc07a8031029e054c10b80cd15660e1e20580df17d907060178031029e054c3cd8c4707f6253a07ac055045e065c002814f02a603d41c381c107f603840668203042e272c6198bed082232820e0c38701ea0db406f81c113b2104466f41e583ca309a1c3c0f5000a06ec2be85db070e181c0618608870f06ec2ce80050bb603d402a822f0afa01e40cb8301029e0bdc0a985470cee02043cc900d0c62037c11d86b5019a24841f383fb0d6646bc1c346b3800a15f42ed859d0cee0db435946b5800a03d4101821701da06ec03c86b5070f2f9c20583868d6b01540cb836d000a30cc359cc5f192119de00d90c28a8f16742ed85630aca21da1b4c5db05de131c35940f5809600140dd822f01ea0bf4035806d0b3a176c02a819701021e5c84f86350c6218b41128f371852213c642874919110bf62ce85db06020bdc84c804b003215f42ce801b0bb6159c17e84d506d244542a3865d0cee19cc8ed90bb0c11151e00c857d0b3a006c2ed896f0acd0da62ce85db1776012a07ac36900aa065c04087970c6a1e6402583590376136426784c709aa1ad4430807113be14f42a3859317aa413c61d8e6101221dfc07a8b3093bf01540408797213e136426784c709aa0dd44ef904f1876102c2318cdf078633d24efc40908222fd45f283c308c62fe235ac05501021e5c84f8635009601b403586b506ea277c20487ed18da30a41e1846318e1277e02a80810f2e427c025806d0d6a0dd4035863518fa45e461d46b58b26166c63e436980aa065c04087970c6a012c0dd8079000a1ad44ef80f100da01ac5bc8409213e18d402a8c7d1876166c1b449df800a06ec02586b500aa065c04087970c6a15f407388610b46244e0f485cc90c30db48ad92711e6d1ad600c801b0afa176c2ce85670b9218b426782f705fa135435a8757236a197242dd0a3200a426a3d6c535086d0a461f38af4845f002c0dd830105ee08bc2d187ad10b60904148485b80161f1e06f804a8f5b06ec11785a30016012c00980050afa176c43090b8845f1f1c117800b009600440098005037615f4489800b18d231f43d691408f8f08bc00581bb032e00140d480530f8e3aac42d87ad24e2277c3cb86350fda06bc2cd8cc293bf00a40404915899e0bdc3af875890b7002c0258011002615f448947c7845e002c0258011002600140dd857d032e1f1c3e2885b1227176c2ce856710c321842ed8011002621de17784c70c5a1ace35989f490b706a4014800b0f5a070402981a901021e5c31a87ed10ee2de23e2c00b009615f43e247c78016012c2be86ff0f8b0fec3878d130aaa02ec30546ff8dfe0e441d18cb28dff1f1c646422f8016012c0dd800510b61f1489a80530b42011c0228029001600140cb90b70dfe08bc604808118661e643cb8203201a18d48d787ed07ce21a4610422fa16e014c0238029032e001404087990f2e403431a87ed122608bc8518c5119ea0f9c619820310d1244e0238197000a14f42bd81af18b6089400880130afa0bbc26385db0ace18bc55788618c0e032430446ff8dfe3032351c4d5001616840098005099e1a8a42dc1bb0016216c00288610b42004c26784d50d4707a411b91590d46121c80e486d8016411a430c00b2269216e0dd800b009601145ee47c58b42002c2be8151099e13541dc9059210a172437c82c30e1e04c424346ff8282380464a41bb80f200140dd86ff0f8a0e741d783a91066277c5598c8d10b6002c022914e90b70d7c0cb8005029e054c09580cd18ca038410182170b222fb4623885b005e1ffc42647c58dfe06ec64c83a301da335a37fc1970dfe3264018886118ea245465d87c50b36014c040891310da1e5a3e2c6ff10c231d402981bb193200c40cb80050f8a020462987990b0a085c0d3900d050a442468349158dfe218463a8053037632640188197000a053c0a98915001601bc3e28bfb0102314c3cc8797042e403431a80cd21f62dfe1f390dc922b0d7c37f81bb02a2054c48a8c53127705f40238026922b218437f8c75032e014c64c803101021e64806857b10dd218637f81bb12760d7c095886100a22452430c6ff0376326449d835f0256011c629857b10c124ee002814f02a632ec49d8c53042e011c06683fb19ae037c553c40b17f524ee64c857b00aa2186018819723551f1664c857b0062065c0a78153010230cc3cc8203201a470406646ff8376001437f8029006200bc01687c48dff192c37f81bb000a218449d8aa717a224ec1af836d025601146488c0d0282338a553c1bb0dfe21841af8b7f0256011493e493b832e013403a806f010231948b18bec90c3192c37f81bb032e0014180814f05ee054c5e18bcd00160134037823b10c20fec05780cd0406085c0408c3312762a9a430c86118d92f365e1864b0dfe06ec0028bcd17a32f8c636805317a12f8e18082f7015e038411d4bd18b222f42430cbf5101e21825e8c197000a0c0417b80af24d208ea5e6cbc316ff192c0dd8197179a49c45bf804f01022a9e3cb8635080e2a9a5e6c0cf16fd2f0e0dd86ff06be04ac02380450b5e01d42b6864b032e00148338bc31812305432083fb1842176c942925517c63064027929b18663094101905717a12f0e0cb86ff037615b432590630b5e01d4040804f02822f0c9428b7f8c82) (ReplayFast.packedGroup 6 0x1afc1464ba586462e925dac07110e91bfe37f8fc097630f541e5806920412eb60fc832300063f2c10c4ba584362e7613b8306972b19b443187ee971304640b54b878c56159a362c6c50acd2e0e21e845296ff1e4c1a44b7b8706041c32f845896f30ca40658fe496bb13441fe4b3186460464065816a95eb17c490346bf85f6088235bc6b70d7e159a559c1f904352abe38b907090b713dc42d429f871e0a7a553c30f247d27d619d8e90837715ac0dd412b8af204aa4efc41f2459179618985e493b300f489f471980b243ea2ecc7190bb121b618b886c90670ce441946b586361ad24e5c03d235d25be0308f36929f161c924494d874e455249dc03b221124860ea903282730d7c09c46778b0a19da3b5c3210ed5244e27e921c840f07c4103491180ea398a43bc4df08561472436c4e7248d21862718313093a146c804923890b7309c2c281a5109f045c0b548338a1237c2407c50f06861d5a3e2c5050a351eb628084e30a351e9621387a48f530bd4174821a8f4b125428f47458a3641bc3a2435186820d423cdd0810a391bfe17d82eb0322086a04bc23d0482025c7af46b589d20572355c6050e751a8e35c912a8cef011c10b81a68bab160c950429f8b1e00c42b6829f21ae1264866886e853f00c4833429d853e0b7c14e440780a6101a2a3d00d23c1151624f849d09322d72267c15102a624ea23ec4790da10ee62ed83698b4e18b217ec5330ed906ee2c686db0b7504ae137818c815f1a0439c4003800a0c0417b80af06d20bf45bd83b9172a11f40dd8b910b42000c11d840d0c462e92001c003015e0da423e81bb17220d7c351812a83770da405783b9172a0bf40dd447d86d202bc1dc8b950c962e721dcc36907710bf605782fd06d3000c1b480a900d203bc1fdc3fb196e32cc1cf8c8c87f70fec64a839319210fee1c6838b19a50da60cb80a9010a133a07ac57b07f5000e00180f500d202a2148c0c30c0d000e057800301ea0ef45ce83b70d55000e0578003000a0a445ce83690d6a2e1a1b4c0af0006037c057800501ea0a445ce8369172a000c5bd847d1a1e151223ec8491706015c0028b8d007a15ec1af8197040602ec84d812b0f862e2431a90fb0fda16645d28bad08fa1752148c0af00060a440768832852302bc00180f5000a0a445ce80df10da2dec00180ed172a0d7c180815105ee054c0958b890476089c4a6802708fa15162068ba4852302bc00180ed0d5503d60578291000603b414880af0d5603d2148c0a901de03d4148864b19650a460cb829101ea03bc267838f072a3242267c083142103d607a80af173a03bc07a8cbb015e2e7466b84cf01510a465ec8290899f018c55343fb807a216a148c0af00062e441dc829117290ee6057836981da000a148c40b01be2dea0ddc40b16f503d605781bb07920f0c002829101ea176c2ce836924d50e1e2cd80610c6a3dfa1b4c0af07920bf606f8002852300142be822f8b4607a48ca41bb800a15f405781bb0b4617342e481eb207106ee002857d045e065c18082f7047a06ec005804d0522018c938808314110a460578197000a053c0a98003174a2e243f68b8d01ea1f441fd904b019a080c10b8b87038300f42bd909a837702bc002804b037600fc3e280f483770014025857d015e24448ae8c110c0e0fec02580e901eb2e448758b94815f001405781bb01ea168c1c4857d122503d600281bb015e03d475583890afa0704117c59d0e1e17220e0c0af01ea3aac05780f50dfe02bc07a8005037608bc148819703820bf41c88c6900a61fb43e887a507121eb407380ed07ce2fc43878bc5252617440f7854485fb039c646841117d90a4693f8cc281eb06ec05780f5009601cc002857d0b420e242e484cf09aa1c3c37c848706fd03d606f800506be08bc09581bb06020bdc11d8677015e03b485b902701ea0e8c2068bec81eb420c67540af845e00140dd81970602054417b8153070e070407a835f02560ee48cd823b015e49c44a68027009a03b493880810f2e18d43d482910fda2efc8cb8be88523136426784c709aa2f548cb904e81eb00140dd822f070e070407a857d032e3234148804b0036006402680810f321e5c806863505fa01b463487ed1986176c2ce862d0ace18c41b482250c0e2dfc0d742fd81ea00140dd822f070e32341488bc50382065c025804d01021e5c3d48bf105fa0244661822b01a90a460cb8005029e054c1fd80e1019a2fc410b804f052231221c3c54701ea00140dd83870f360794624822f032e32345da82908f370e1c00281bb0d6a151c07a8c6900a60e1c00281bb032e312401780810f2e18d43f68cc30bb6167406f926a852300bc0408799201a053c0a98c33052246ba2a3c38701be0d7c117812b0a8e014c0278be88a8f0bdc1af822f02560c0411d815302a21e6c013817d12220e1c0dd85a1032e18c42a3479b870e06ec002835f045e04ac0cb830105ee0134037823b0cee151c35ac1ef184d1ace0188faa8cef168431145478a8e190c6488b790062203a2a3c14f02a6316c650802f186602041018799019a40348d8438780f2012c5d8819701ea012c84e804d0032006c00281bb0afa01e45e2802b01021e5c31a80f100da31a43f68cc30bb6167433b40f5837603d4015802d070e33e48f18bb8870f001411780f5038200bc0188547070e)))) (q (q (ReplayFast.packedGroup 6 0x332638cc7102b947062828501152546ee7f891f6870b01cc1c251b78b5e159a8d8c49d09362d8a8d7c3270e79449e8938838a35b07340ec8d72a34705f48d151ab89fa1cf25c4c32517113ae621f8eb8908f098442351a587523c728cbd1971e560e447a551a38302086a8ccd1971b060e3c6c85197873a0ea478851958bd2000a6f1c20b0412378a8c7c30b14611a2e193868b0e791d162828744a30b13e41fe517f817a009a75cc25f1d7145f62c280f8a2f30a1422d49ff89c2138c26f89fe908f19f44235171893a125424d8b5e851711541458452888f1134223516985d21d6a8b1c7b910d92e7679e8f6b073a366a579c3ef15e509f613e8b9ca1b71c7412e90daa2bb127424d8ac8a2b7138426f8a8896a7138426f8b52a2b30c940a78bdd9fce2f741834f018456089c780515583aa25ba8a7c8eb118a47dc483514d9042147a8a5c49d0dcd2d5e24a849d16ad1b4e2b185590da5382e33a8e0aa29301c424250d9a40243642004809898e20240cb509d89ea421c39c440f86361ee47da86b5081e028484e51418c8e1b9a89fc4e70bc944ee2748e11106d433632f90cc85430c1c150823a9a07340c53151378afa3fea89ac5870d2144ae15f82c504d1447e2c281a6856313dc22a41018562040288ec5110eb144360c18023003204cc15b50ff84d20c1a87dc511242d0406080865904d143be0a689c2909f13d422942e586520b92062c4f70652031442743dda40243641ee8d1ca1d70c8405750dd861209ca868c18504e112ee187872a845b222411684bb1b71195e2d58656a19b041c13950c39f6a2bd25b4cffb0bb618ba57bcaf716d217d45814af78be22bda355c32b0d5503260c980c8a1770cac18350b98432176c85bc5850c0d42ce04d83e4a163061484ec5e904392f1624c8bc49d330c4c0868e990bc9032606482188cb7196c22182689c0f381c39b5099866a419a846c1b506823fe2673c33519cd420e6d38e5902763a1a133c71f04ce0c1a819c30920b908b612d822c9f7f3efc1c18107206541c618a8af4a0cf31c42f240af89ea02ba592c61b0c3e2c92317c54b0c5d409e0949026845b1c5c34d822ca0c718d44b7505d866a0d2282cc48f18e9415e3fa88891f4d19fe27c867ea0a3194c36748098bd2483a33fc5ff0cfe1cd23a1c3430e8519a627c873b0e7217e42ff88088cc7198c3348548a08f16842b350398eca1d5a819c65f1919328665087baa06316640d74fc59f8a3eea014c0290c21409e19c86a921a220ca3dac7b50fc921fe2c1887ea033161480c42ad855a08ea80fc263060d40760fc8fe50436011c2c081a4a033010c0d250058afe11627f7c57f0b96155c3484fcb8b0208727e2c7c1110e3f6a342c6850cea2e1a7ddc4e90bc93eae2d1806c9eff1fdc6144ec1863613a43dc8fb51d813d7e020811c9e6f17a410d4ec18d6a3fbc3954ebb8672417a74cc7bb0fc609c2748c57f0d21398e05084009cc313a4708c8850f221792705c6850acd1cb6274831b0e5a1ad2703c21f0436380602391688ce30d8c229466b8c36142c34c88890e8114fe338853f0cd537c619a905e970f18a45c34d538b5218b2694c3270d1a13d439e411b8236408a68ec4f31a2f1014268845a9a1f0e244e54d0b8aae172a683c37707a52d5624b8b549a0704a45464cff8aba15543694cf9894610ec8114cf58b061822679c5ad0da5339e606874699c706040bf823c99b714443ad4cd79fe6068a665c5850c11331e21d84a3198713cc2294cbf8afa172c65dc5550c1132de6548071047532ce2798c8c97771c7c5dd4ca9848208ec2d4880a994b13cc82846838d061d74489429b8d3e0a6a650c7b3028d262e4c5898d004d325634384f71929327643d872a99330d0c8ff413780e604da64ac119191908b619b88890fce08b413c4c8d894a3eda644d1f90f6d32167dd838299031e44449472d8f821cb263ec33b153131e626984c508a931d608f814698e33f5c1a44c6d80c6019c11d4c698e360c8c5d2821b098e0a1439e4c49864609dc6244c658ab2157c3164c5f86363efa62ecdb303b635b262dc5db1749315e19c91f898a70e3c6c74c519afa07546d94c39814230e2602c31b09d23012625c13d1aa51cb6443872c9893084c1834c47911220ca621c2fb04312cc627b8b309877172c852859f0ea930e63c886b4986b090411d85a91863019c4054bd9868a2f625c4c4f7171130be27283ed0e5530a619883488d93041c3644c2583fa086a610c2fb0519306e18787288e871b2c3ad422d845a1d0a60cc19104393056315906897b318ac3148bd89823142c7484c0d96fe2252604c18317b930163958ff10d692f5639081fd060d0b960658bd4845b0b9411682989803054412f8fc097f713a418d815b1fe20e0a3c2c6510db61e125fcc169019647325fac10f022a009a5f8c65f0dc52fb627983fc97d30c8c17d827b04312f9e2a59170978b04a40a342ed85f60bb41808bc48cbb098432e47858f0a24ea5f2c049034524fe49f89410acd2bde2f98af693f7139427489fa97c71aec8584bdd84be009a5ecc3231f823f9c130856696bb13cc5ae845297ab13ec0b54bd1984e0a32364c65f05191b1636486c4979b08f40368240978b3f9c705830697870cc4531406d80da202a5dfc19103e92eee13083069773153c2a586d28d7f) (q (ReplayFast.packedGroup 6 0xb409b8591039615b410b8bab0ad64a242dd8b93071219042a08ba68ad71b6436d8baf0ad62eca2f1c5ab08f21b322b5c71f0e361c743208ba70ede0afc42f4217805a04dc2c881ed03961c7c38d8285226a215495b402d826e00b43e8900d1ffe04dc016863510a2178c1ce81cb0c8e1f5c87b805324ea1c8438d856b0cee06ec5ed82171a3119de09b802d0c6a21440e585e3073a435c36c80530c82191c3eb90f724ea205c860845f0e3a30745ef86d10b4a0aec953867717ad2f7e390871b012a2f7c10bc21719953076390871d0c5a4b0c69545e3805a18d442887d1201a04dc0e585e31ffe15ac8298c1d194e1b7c64b5053a50a0ec41d48c969fff1c7c38d8285226a1c046588cab8ada3072607c64119c1178e01687d721ee04dc0e58c0f0bc60ebc1d48c928bc7178c616c64b1925178e02985e2981f215401687d721ee1f448068053026e1c8438d8c0f07120edc64792750c8e00c45508bc719820f9c2c282170c1d303e2b58c0f183b0ea48ab4c0f991e2fbe2a08b638c82328a016c053026e072c016838907520e743f68c8f0a82328a42ac71f0e360a143839134805b04dc0e5871f0e3600b414291350e0232c4018886e805b04dc60e885521ee2d8c02981cb026e215487b8851213e1fb4490859108e60a3c203822519462fbc6559101185a01ac9558c8f2182117c8298081005a303a655cca30e421c749548caa983b15ac0e580530fda1644239828f080e08942dd86d9183a06ec7ff803124f21e6480691569fff1c7c38e8cab10be328a60ec71d0c66349a437c56d0e3e1c6c14291350db221bc7ff92848fb30a1489a4137983a1f640f781ed173e31dc02981cb0e420c0c17c871d193600c409b823b17fa18dc2c490ac826f039c09b4e0590321e7c93c4c1d8fb207bc0f68b9f18ee014c0e58d050fda1f5c87b8c9b16c700c493c413783de336409b86431a0904de0f787d9026e31dc390871d06d22d8a36ac3530da92d8e0f781ed039632f460e92c316c530760f781ed039616945b1cd0d197a166c5cf8cd900a61c7464d83cf006249e4702879716c618d484f84730d5243023ecc1ef03da2e7c63b830305f20e2464d92a507460e9c66c8cf10a8208f4682822918ee0be438e82ff070204e461b82b71a1a0a5430d8b0e8a831c8418182f90e3a169c71c823b0c6d04de0f78c7703da04dc61b8541193630745cf454183de07b45cf805303961c8438f817d193600c404087990f2e403431a87ed1a0a150465e835f0fb1150642c813f1a1a1bec678413785860b240f78c7703da2e7c0e58c9b00621504844813724f20d7c0f68b9f00a6072c390871f02fa1e643cb900d0c6a1fb468287d98b4e159c2b49156826f0e8c1d38cd919e211ec3ec81370a96003c0d35089839607b40f782c3173e15041af8c9b006231dc02987210e3e05f40ca85670b4e34143f687d721ee49e460ec3a71a221c346784541973e326c0188c77197a4a942cd90890a822ff438c87d721ee49e22a0c59b0062014c38e806b24f21e643cb900d0c6a427c0d790c1044a117c88990531a1a30742a0893b19e21c1c684508998ee014c8448d04a5871c7c38e86cd0d9e117c147900aa5831a6469952bf8a723352805d00b2181411e390871f06be411a95ec229162b186c58a52bb87de428a95cc7210e3a0da295bc6d9211e2e6a95accf1201a2532959c3a9191d4ac666892af99620e445d952ada55a2e6c65c8391192d4ab69568b8f0736323a956c38d074e2e4a955c7210e3a169c31b52a98b4a18da953c6411a294a9665e8c9b07222e7a2b5c56d0ad6329a3ffc59b039a1c643ff81c0a547082c84d5291802a0f926e5c20b1b954a3e29491c2a51b10ac2f88542a51315b41c790d6a50f16742d481f484f709ec07e52858b2216ea85ac4f3216a116a156c2fb0559493619a84e124994a0e30e8aaea5030c642f9854297b31c745ec527d863e3b028f9c32709de47ca81cc33f2071063e2bd818e9c030a14700527ba4f649f46cc527f8e324a4c3e9c7a70fa549ce9398f491e360e7c7a9527d9e360e9c7a9527ba4f636bc1c88f30a4f70e341cd8d8ca4e749cc798838b1ee549ce1b6839324e549d60159274a4f3014c93ac1d3010143062cd90c0a4e73ca41c68f48a4e30dac7f081b2a4df13cc2024c0d981a47aa936c4eb08a5130e26884c308a549ae275845324d3132429d526781de49960748400a4c7030c10e52618bea2aaa92ec43309da446429d525b86421cda7dbc4eb09423eda35fc32303221afa928c4e90a2e401c1c1503da482181c390903ca04f096c813524f8a0a0c3c19a8b7f0a39493618787c516ff2dfc422524b8f1e20fa924c49d0a3d45361a4914d0ff943ae3b490eaa48f0d143aa52438b420dfa2f3c5f90bcd48fe2ff86890e7948e61848348a45b1d841114c118a02124c28d429f80aa0a7a4fdc4e113f504ae19d8c10807300e4095521d862648e290dc301000617a4177821ea0ab00bc0004ce380c2415204bcce3012d449602b9124a3a30c3c8e847f186721fc2702c0611c09150e2708542a40f0c945fa8c09051931c61868c70a40b076c0e68ef684cf054413351278a0a449c28d520188f60e125ced197173a47fe6c183a11b512bfe24e849515fd47e624e8a2ea3b70c5c0ae51d3865e0c1a8e7ca5b106629da8e6c0150016) (ReplayFast.packedGroup 6 0x34046138585179e01ac2b3803718ee16242d38d05045215040778b9e8a83074c02991a0860b1c8438e8369060911f68828540860b05f4182847d00d6161488283bb0da911f60ea81df01de2e2a182cb6306be018c003872109ae0c1426684c502fa11f49538641184e16145eb806b0cae00dc63f8d2b10de06ec693447d90a218d4429900d06be018c003872109ae0c1426684c502fa190468a8c270b0a2f5c0358657006e31fc6959101187a0e0467b8801221211f217ec7210e3604dc381819f196a0a7c556419f85fa16443ec8855102e33644e78ce5161e018c0038c270b0a077c0ea8b9718de010c8c18621033e33a43c28c16961f215417e8cdd102e2ab63238cd8939f077c83b8b96902f0bf409b8581048a160442a859105fa1c8438f84c509a605f440b85670b4631bc0e989cf172d205e003801322d60c0c17884c509a6087c8f1881690ab1c8438e885524ee0bf409b86db155a19246804aad85fa04dc36d88550b22001c18182f10e3a2c3455680a1043e2c3c0218cd6961f191436a4b0d8e420c0c17c871d0c5a18cc2d4823a955b164400387eb155a2c340ef80dd17152c360ea8590955b07545e048558c860bf409b86db0c92345240bce0108b51e1613587848fb30bf409b87210e36205c64d85810fb2205c64d82fd19261c8438e863b24ee328a40bc2fd18591f663038c9e8b230bf42c881370e421c6c3ec90b7193d1f6617e85910c92324a381d0b719b9164638180070b22475426984c508a60bf409b80630e361c748f187d907d22b1425784ab0c8a1db468847d9800e478c31085850faf192c68047038b220bf438191e319b11c0e17e81370db6191c66e46df806e4aea36dc7210e3642da2c8c4c509a6116c2b5c85518f10bf617e848f000e164417e848f0ad51b560ef8ba28cef1c3436a46378e3e1c742d682a90d9d0bf617e847b8e361c741a985390ee50bf617e847b1a2234b465886370c8e348a31bc56d00c6001c390871b0e3a309c2c2860719962f841f38203006e428c40188070c6a1e9c9498c070fd618cc645822522a9188602491b885fb190423d8cf11a221c3417e45e39a221b6c69842fd8e361c7417e447b88f60f0c2ddc56b000e16468ea8c7888fb349c8ea8c2288f7039c07680070b0245b423d8bd708222eda23dc0070b0245b417c8303048211ec03184d705e2133426284d30b22087c8b5800b23be11f48278ca31d4634522c8c02b000e16048b682f906060904031872109ae1334262871b09a609142e68ccb0f9e0f9c2c4820308fa31fc82781d324fd11f62088beb03a608a4558447b81de11ea118c30305e208c223dc007098a134c23d847d1796174223ec4c509a62ecc384845288f7001c8ea870318f10916390871b0c0d04de00384d7098a0ffc61383fc80c7018c09b92ad048a001c1c485d10e124ac2122c24500c604dc952424580c609141ce838f171d091609b806325662e4a118c0eb043d018e0778231026e0be4181806300ce08ec38e8633048a32d43218cc4848b0be4181823b0e3a18cc1228bf70c86300a122c71d0c6610442058ce084630e2423e41ed83da08c465c838b19a908c61cf838d196907b66478c930726325a0cfc00706060bc40cf81a50b0a087a09bc137053e326c09b838903da319c03a836716c507b60d48bee826f0d7c390830309ae1c7c18284cd05f2131438e82ff02fa0d5c09b856d075211ec03586570ace16242d381ed009a01cc037806906fa2e1415b824516fa2e2c5d78ba7052a08c40bd8b0d161e06cc31086a121c907b609b83a902fa11ec0358389074a0e8423e8b8b0e3e1c841af85670b4e133426284d7060a195c5d78b971736001c17c82ff07022e1415b8295174e2e2c18182f9047a07540f6447d800e463223dc137074a0ea41c485870b0a152c2b6835710ae4604026807300ea01a45c28b8b17362e8c5d58b7d0b2215045d385d7046211ec10b8bae88f705ec32882950a92459c0d942ab800e023a09bc007053e04dc5cf838900d2463214fc17d0b02411a09bc3a707460e24003830305f2336467882171a1a0e0461b813708ba31dc14a85411a0a08f40e981ed84522ab209bc21705f20bfc88282b680d71c8438f835f236d001e0f08006805b1c7c38e85ad0d99001e0f681cb026e001c5c58c67005a31ac14f8c7300d6321c37d871b0e3a192c63782fd191501ae14f8c7310aa320c1d4806a805b0ea40168c7310aa320c10b8c8700d701ac0dd42178e3e1c7437d85e2805b0d7c39084d7060a1334262817d042e321c32b85850059085e1d4856d253601ae429900d195500b63238c7a800f07b40168b8f005a07b409b821710a218d44908b7d0396001c5c980610fda2e9c155896f044a11ec2d28baf22022e14035909f10a640342b6838f225a338c5cd80fb10aa2e0423e8baa88f71c8438e8636800f0aac01681ed026e085c42886350b22072c23d85bb255608945c78007035d16ee01681ed174e190409b447b805a07b409b821710a218d44908b7d00de072c1c48e39174e1fb402e8b850b762e6c23d90408b770e945c7456b898a134c229447d871e24ea155c21710a218d40f6802d026e072c36c856b17561b6c36f8baf173611f414782ab21da2e1223ec71f0e3a11f442f8b9322a22e9a10bc1ed005a085c5c7456b8e3e1c6c3ec421783da))) (q (ReplayFast.packedGroup 6 0xd5604988f882130d8c811872d0971024e32284e91f5e042404988e310761ee47da86b5157602842f4814388621002084c143021220ec122c7b91f6a1ad41f78aba821319142748fae812719142748093161e147427f844c8127225c0a1864511c613a40a6871506aa20e441d883d202220ac3dc8fb50f1a317c35a8383157600ec122857706e6205c4018807131e123c25187a70cc2262408485010d3a02cc0488093082a105c25e863908ce1b9a226c35f06c6147c28e848f0a0214144c48bc91329050e22681430c8a0ad447184e906e620ec7d7874a897313cc338444d8286191415a88e306be0d8c7948f0f089a12bc78e83cb0de23c9c2308997090614444d38c650c363c8a226c1430c8a238c274865706e712bc40b41438c8a0ad42748361028611341b986b50f7a1ee43e0881f1076221c28e8abb097217a41f98bed161d0dce32282b50286113405086db10e20d7c78788e309d20d54281851d10761ee47da8c5f07062aec41a81070066197c2b886610bd2100444b895d102e128c4c4810906e20dcc35f893d014617bc8f646bf880232446498f290d7e247c1a982d312d63f0c125895290e313a44c78aad08011b6e32282b5158a050a226c645056a050c471872310e22ac45b180a108621ddc5628645161e1b6c4c7883b0a063ed440b92811fb61134227893d12ba49f435f8953049a247a5b1c645056a050c27486b50f72195a587d249131d2b1618d84e9251a2bd42f884b9233d2ac632284e9155b17a455d888510423eba36dc6db020e317c3dc87c11076221c28f8383091e197c33846db86c61b6c442882124a6147a36dc3630db60e0a438c645056a050c47184e90e46157c2a884310c0e3ce43238f350786205c32bc83b1f5d0ad615a85390a5e195a15acf29192632444964143856a1914471835f13461d2c1e683cb102e01e42d887b110e2050a294c10718bd0ad632288e30a520ad43a5c31b09d2009400d8013004210c48de898a856b238c25186450a520d7c2b18f291e1e1d2c5588e1d08223c8c15a8aad1e4d2ac66488c93004a0d848ee90af1ce6392c09d80e31b012ab61af8f0f132e009400d8aac8e970d7c7878997004a006c3a58f27155b11ac0998e728e9715642b1874b0d9914a62948aa18a6e3ca2322c8e30c8a109c25588f8939f0c6c57a469d814617bc3bc877b024e0dcc34e846e8dab263427986d49337140c28d41439336041c62f814302961f0408f8499110e265c1c192450cbe12fc338499b86be0d8c22c84550cbe12fc37086e90d26126424189968c8b106c1af83cb079a15642a88645127702342e54645884e106c1af83cb0e06106c391855f0aa2009400d801300421914303898b0fb217c43858f38925b149c2988fcc90df127424a899a90ab0c6c3dc8fb5185e1ad240bc7b91f6a2dec62f47d987d60fa460247859fe22aea381c36309d61c0c22a872d8cbe041c5fd470386c649b2375c71d0a1e3f3236fc3630f723ed462f8383020e1b6e32f845a8a5314cc29486568dab0d8491783ff0bd219de0508c048caf32b465885251f9919161b0836309e6114c5f683ff0cbe17a4050872c8c770d7c1d6839b1e1d18be2688bec8b771c14348459181de03a44968dde85470a8c89745738a964a622b5c0670ef9150602a802f17510f1e81b834123bd0c1618c85f309c21caa17ec6eb0b061cbc86a42ab841200d41f6818b21264a4a14fc3eb0b7109162b986de8463176c3178606833f20ec7d8413786363f6455d40e582aa05d2035c5370ced018e640812a800f001c03180750b5e0a7c072807900d6106c882902109460f52031c137000e0a7c072806b00c6191464d8c77006215cc1f48305214504de1188007053e3404325806a800f039403c806b083604dc0cf8063000e323c1228cbd079e0bf46608c27178e0fac15542fd833e323c1228cbd00d6106c0728079079e04dc031800707d20aae0ef8ac4848b03940cf8c8f00f201ac20d813700c6001c390871f02fa16041188cc107d218ec662859d0ace25ec8528cd10e120f32072c19f01ca0a7c035841b026e192436d8cc081cb03940cf806b197a08c43228cc0846301ac20d81370db50396035841b026e039411886db174508c62dd80690086001c11840e580c603941228c9b01c62ff40748ea3179d0916322806a84630efc04740e580d619145cf406b833e0bf403585e9078e03941188cbd048a2e7a118c29f172608c410340e5878e0bf4035819f00c6001c0728c8f197a0d5c2b9858123c60aac6098cc91276200c2a0929719a115062c4859d0b3e168c6628ccd18d6175c328817b0ef5039617e83c70a820a7c95c8d051936018c003830305f20aac0728d0918ee08f402982290fda2ac43e883b72569150614f81d301ca31da1e3c2fd0c8e01aa155c00723aa15aa122c04300d20eec15540e5800e133426985af08ba01d48e382a9207e40841db848680d7067c0358c8f1982001c1e38b9322fa080c6138bc7006e091465e80630db60f9c55088070f4e4a4c0728bf2878f001c6138bc7006e091465e80630e421c743208cc50db6354c1f38c6b15420c163569278848b16140318245060a2e4c1e38c6b08621f3a1e3c7210e3a074c02992790f2e18d43f6927719890c1600383c70ba21c2c668406b80c6001c390871f02fa0d7c14f83051936) (q (ReplayFast.packedGroup 6 0x14bc6c9437382ca0dcc2af855106be0ed420e838d092212e4322898d0c0e26942f88d94883b12e41c4841d06e610da322c363109d0ed62a885590712195c1af91991b5217242af83630972114c25f84f50c0e36ac32283b48caf05942af855106be0d8c1c686570972114c27a8607076a365232bc5510ab20e241af8165071a0e946c985c906c6114c25f86458df2120a0b2c5590712360c1af8d7f073236140b2852fa36a49ea1dac9890be2267a0b2c52f071215442ac8d8306be35fc1cc8d850b9a17241da83730abe0094009836321d612e422c84530c0e05946c380ed023a34d4135820d0936225a297c5510ab20e246c1835f1afe0e646c285c924f60dcc1da86f9236a362c230849b06be0d8c4b9899704a6120c4a085110ee603fc21b437386be4ab41b983b50a5e0e341cd8b8d056914be1b983b506be4ab42978b91056914be1b983b506be4ab475582b486e70d7c9568373083a0ad61b08363056910761af841d1b0636441c58d9a883b0d7c20e839707463c4220ec35f1e3a0e4479e437386be3aac5cc41ed89da48ba019c35500660426084835f06c20d8c0f686710a6e148c296838b199e334426d41ed82120d7c0f6837307f6106c29c8657071a333a0f6c10906be07b420d85390c8a0e34668437386be0d841b1892d24e60ad6297852509b504261af836106c60ad420d810924e614c429381ed07f6136a084c5370a4614b46588cad1f9900ce1aa835f02120dcc01983b5083a18ec1cf83ab03e63c4a31dc3b506be3c3c1d281f31e7d10761aa83b507260e341cc81f31e3d0ed631d835f10a900ce1b9835507121c8c2ac855106be0ed401983a30fb20e2c1d0841d0d9e366442e8d928d9f0e841c581cb0abe15441af80e901c61b540f881e31c5237647ad8eed081a00dc7ab86cf040608343048f548d9f089c02c855906be158c93f92930b321e8c7ac86350e921bcc0d6828f0d9d1b561c583a10daa0d7c75788711d6d1b5607180e907420e2c0e5835f007a15ec0f98e291bb202441048591a18a462220ec3b506aa00cc1d0838b07460dcc1af8d91031707cc7a54033876a0dcc084835506be00cc0c58f3d07220e3c6cd8f6b03e207ac0008ef501c616443ff8e2a831704241aa83890aa20d7c0c580e9048a488c20e83911b4e1c2484b8da101be15de2088d3e883b028435a87c1110e2aec1aa8389021215441af8f490e12425c31e8f42848b0ea4629418b82120dcc1aa855f0ab215441af85630daa062c3e08887157647dc2f483ef127e37541c8838f043a34dc0f88de083170dcc27481550bca258416281748067072c28f883b0f723ed41228c5f0d6a0e0c55d8033014215dc2f4840106d620343c4818b00023eec4ae8191041a24f21dac109083a3ca41af8f0f1e3a0d541c48551076a03a406f8d811c3a0e7478f8709212e104479143b582121074794835f1e1e3c741aa83890ab215441da8d81073a217478f43b5883a042403c83550e063c8448f83b50f79247e084841d0e063c841aa80791b9e08341b984e90bca225c28f883f076b206c1da48978abe15642a88563127e30644b043b58c8e0ed2381c7230abe15442f4860715760f9c44288210a3e1b5220ec10906aa1c8c2af855106be0d8438188971e260ebc6bf80e9083a422c303441d82120d54200841c912f1c0c1af83551e2221c478d470386aa0e5c3818d8d01c6102c711470386aa0e541cb87031b0a038c2058e208e070d541b9870310e315441c4855910bb1c242e4441d804a006c0098021083a108c4c54703872a0e5c6c181f31e550dce1aa83890036004c047810906aa0d7c381837310ab1b7c6bf83931b011b7e1cf838d1b1d0dce1c485590aa20d7c1b98d9b1b02369c6c7838f0dbd0dce1c485590aa20d7c42a838b074236446cc83731b2521561c485590aa20d7c6c68d831afe0e541b98d848e0704241aa83890ab215441af88550e0620ec31d851f07460e5c1d78f1b1e220dcc789463b874e18ea381c3550f723ed438186b5157602842f4840100fe247a42ac35500fe2492381c355071215642a8835f10aa091431d8f291e1e0e7478e86dfa4460dce38485ce82130d5438180ef021224941b9807f00260094010801b131624941c487230abe15642a885cd0c0e17c42db8db086e71c0c08483550e4613cc36f885d124a106c2af855106c203b407384050bd218242db864d049a0954309895721a625ca084c0ef0e060d541c487230abe15642a8801b06c20dcc4d18fc512c203b4438865f070622143c88953131a13cc084840524ae18245df8fd5112d254e2af85590aa2158c1f3886d127e181c60c4897857640ba438c55f0ab21544012801b0026158c01088711316225c442879118be21b4083893f064606446108fd2912f157c2ac85510ac62aec8fb85e9183224fa438c36106c613cc22d8405020e17a43c2c78518bd0dce381889710e2317c3e088870706197c18d8155004a006c0098363004209ac08e845b09e60dca44bc703021a21c61648960902f46ec436470386aa0e2421b870310763ed455d85e901da1d2e1b0926e8e07106c1aa849b0a3d1b6e41d851e8d7f13a48cf8aba8d3b1e3c32646718a6a14dc291852d19d633b47e6465799a614e467d4645a57e33f21aac8e306aa12ac38146398c361932226c4f308620ffa1b9caf51315) (ReplayFast.packedGroup 6 0x19c43ec855f0ab2260c318834511f210c45c0849317260cac5c781f9060e09641e183c50a5e08e40708219030a2f6c5df889f1d3223425edc551002631240d2452f98ca1c742af85590c620d1419581f9060e154400d8013047614bc89980ed043114be0fc80250ac60d442978268971f07e418385590aa2009400d80130ac6087c10d80e1047644cc0da819104d1260e33887d918ca23e44ae871d092612cc2888fcd09e610da049c8af0126260a4c7c0a1200525f627786ea92d31d8435549258ab2154400d8013009603c410c81e3226519c633884928db7001c10d45f78db617da454c55f0aa2182c69488a890ab0c9c8f8475186c20d8c8578447131d124e3a88b93092605944b48493056a10dc4be849301de4a742d882b511f2138c42a841b0c263ec441d883f0f721e3c32685e9179224945c74bc9862e08340ae4b8f856a23e449b8bdf1f5925f624980ef0ea2106c15a88f902ca184c4578431253a2e0445885b11f6220fc3c7864d0bd217d44518925865624924b4c43111c521562af85590c5a25a43b08751004a004c42a898892d31d445c949258926157c2ac80ed124924ee4d7803311711d462af85590ea218b2478c50512191d460b682b50ea221be47c895d0e9a25843bb4751856a23e44ae849306be0d8c07380ed0ea221bc2888bc909051d4638e81650abe154471a8f311bd63a8c7c78751171e2584303475186be3d4c012801b0a221d440998f971d1611ac4784493856a23e42ac855106be31944ae893b056a23e4632871d02ca109c249897d12d205b4457803313061d8467584f51f9925f66328165056a23e4213849312ba26045ed883b0f72154438e855f068e2fac457814f1f9a2e3c4b0816912f6181c3bb89531f01124e15a88f912ba05944c085110e9a25f42498f7297d70ad447c816500663eb44c18bdf820e26225edc42724912f5e1b084fb01960ffa49dc3cd12760f2a5e5c4f90c112b1627d8ac497930ad447c895d06be009400d836310de1214365813097830c3c57a495d979225745e0875d17962f025e7c30918512f2e28a8bcb02e92f264ae82c317912f2e19680ae9793237c12a88be978f241c4688033062a227c94688eb06c2030427d840507fe17a420d854291af232c12788de897312e446b4bc1884e140c48384e10a3a21143c988d71282237a4aec2c7004a05b4009811d178240e425f836312ba11525e0c013004a047437d86ef08b12ede1948b6297570d7c5d59223071e2ebe1ce8d8097570d7c78782451e7d2ea61a38174974f207c41f4ba386de104a5cdcb9b093a146a5cdc30f16fd2e668b1883a935722d401989aa92b726044578b9912b52406281889f120223445ccc49d0a312576012801306c60b1c38386fb023a116c25f903891532574498886d11512e4e5c2889e8da7144436945198a322e46804921c971f053c27d8fcc971b13cc22d4b858066241a5c0c4e309be22c25bec42107b2346a5bdc00722652d8e05f8fe4961f16c43744ac581820ffa558c42123e92ab60608b88934f13ec060816a934b02fc7e9498d866a2632158c3630561268e196816a933f0d147fc4997817e2e224cac3630d1a263e27a845a931b0c2482b905c93170d8430280c3200526261b1897389ea11524b0c71b029e13f47e649579fae056a4a9cf2907de379a2fbc8b1116e157c2a880130042033430788a323ee17dc4428f391be620841f5851e92830c3c614493f9e16074c6dd46db806626442af855100260084066860f128e02b44368dd31be61ee41f486da9273107c425492da012147a492cfe50c61247e41d899a8dab042425586d49143079c4054897866a1d12438d06f0a2d0f46287910a86e707c40d242b5856a0dcc1e8485d862642621e8c3d10ab215441af85c90b9610d43ed4855908604723ffc7ff0822102470a47ff9df2102c70b435589de143c3af853a856b0d5438e801b056a0d54287910b07a215642a8835f0ec617242e587db811a0f323d1c14f09e21baa1aac16511c61ffc0b283d10f460d7c1e687a30abe15643168355132226bc210861b19c2337c3ed435586aa05cc42785c702de22b412a88a0909f15442ac893a8fff05943d181ed0aa2157c30484ed06c2030c1ff47db925a3e0a3d1c55f0aa21e8c21986068f47006c3d182b588060ad23d1c00706060bc40b98435043625a4129893887a30d7c3d1929f07a11f6600d84028f7b143424147a382ca238a36ac983006622ba367c42112f519162f885f3127918ee0ed81cd1df9173e286848484af082412b828883170cf485441658daa18ec367818b02ca0e2432285590aa2173a31dc18b02ca0e2400d8013071a0e7c36a863b011d173e0f9870b0b9d1b3e36a86ce8aeb15d495146cf86be49ca322c35f0c8a3c4c1d58f0e8c8b0e641c98f1e8317062c36a86cf02ca07cc322477381c638aa381c20b03811bce0748dd683170d7c78886cf02ca1b5479e83a103151b56077816484af1f6c12b46cf82ca0e2400d8013011d195e1048de88c8b191478e838f1ed519161ca838b1e5514be0768fd2897304a4478416586be059424883890aa215642e4870b24f512468cb839b07620e9c789441d8a22136a1dac38d073236121b9c6810c89063e01e818e82cb0e242ac835f06e605948cc852f1b5105961b9816506be0e242ac838d074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c26f816d1162262c45b41e583ca1d840b68b9283cb216c0b988f912ba07940b682b912010d8e30d8f8c86bf138c10342d7893a12e2103c33b2505071619e8ff881c302fc10c403390e235c200dc7611009004e0b988f90036106c0b682070066138c1fe8839107622243dc8013243a24c442189950ec2041c4a4815b05ae417a009c17311f2081c271801b083605b401990eb07fa20ec3dc84f50aa20d7c0098363062e476c0ad80a1020e116c4c48995091e069c07081c50a0a124c218874b12b61cbc07782091ada3adc1c88ea8892700cc271831702b6041c4c4848f097222a20e2c41b09250386190801b02e6024c3b0900f100a071407043fd8036106c0b98faf11f100ce271855f0aa21824019894707fa1ee441d92490a3a26ac282895d135d0ff643691db132202843a5420782da006c20d817311f2024c4518207115e05941fe88b912ba22d425992490a2220ec4028fb50ec20c1445b43fd82e623e40b68207115e126c451801b08361414940851f116e20fc41e832121d61e3c3c688b50b660ff42f4863887fb13d439e83618cbe1ba2103c16d1146006c20d817311f2009400981c50a064a0445b90eb09ea34a445a920f023a49243b09231107222e433588b283cb024c19f87590da6008619f87548037231442d802109e600841b083fd0bee081c1c483e701260d7c07480df079e006c2bb8f431e4638bc6d0824900b600c404087990f2e403431a89cb12de00040f28ef880370d7c10383cf0ab2154400d80130396068c2e586cf0582202a2bbc67103ca000438485770002015482a808108221e6470e900d13951c261af8f0f1b1e38944e5803d009e46a2338c35f0ce23c3c6c78ee91c4a00c42ca805924f208a48c8467181261c242bb80310ce11c262088e1c8ce30154040861f0ffe418c3cb420791c600840b988f9012615642a881650ce205b410385c912ba1c2442784f920f624ea427c0210ce2081c0b2855f0aa20d841fe86090642213a103c2071755213e2ac8551114e1722338c02101d217de1b083ff0ce21002103c173085a23e2010c17311f2008432280210ab2154410385cd040e00842ac855105961722103c55f0aa2182c10380930ea1081e2fb8647040d17de01085590aa217dc87585c8840f024c31e8f76804315441af801310b6081c1e78021000202340d140218abe1544305885b109e0d4c010484f840e157c2a8860b10b6024c2fb87519efa19047ba420790b621bc3a882070e1622b2103c85b10de1d441af83cd040e00042af85510c161da4010475186be213c1e64021802600848fd8f81019a254c3a88de6915b157c2a8860b115921be0b6886e915b17dc7c0486f891e216c0b988f90a3e20ec3dc88eb113e21b4462485b82e6109c47c47d981be09023d1c78b0e551d46107893c8db70c0c36d46eb872a0ebc6bf46cfa35a0002322c41f084625ea296c41f11d514ae76881d51d3d146619c8aae897324b490e44939172258c281851882bb36343ec8d988127057447c8427012507b61b08ac482bb024c20d8c6502ba13b40f691950dd5057624984ab0126109436780938a561d440498c650926004c1b0802102ba1e8c25c852d019a10cc6ff44b989de25f4177900e82bb1d4425c80930926123c47c8645118a147c41d8b930f72094c1b088ad10b60c5c271898f02b91916249852b0ea2024c1b0864509f603042024645a3f623e4247851f10763ed48a7452b8ea212e40498c6509261d34322852b11f2257427a877690b722b449b886d12d5191638e8fcd000a191447585f51189191600d83610c891d460498c650e3a17a4338885b0e9a1d4242dc0930abe1544304860b0926216c196891308a2269a42dc0930abe154430485e918ca216c47c800312f9216e25c911a8fb30e3c6d9475180063f32338c55f0aa22f2c305452d8e3a143c296855f0aa218241b08fcd080a17dc00244b982da319425c87611725191620183fc8bef19144a385f5132112e625c8c650e3a124c2fb875109ea465490745f78126157c2a8860902da124c247867109d613cc2fb88f88ce319c40b988f88ce3024c25c8c650e3a3f340b68493091e006c1b0840317da19c225ccc650a1e23e43a684bf02da024c249848f097219c62af85510c16483c2fb44b98abe1564632850f11f22574249851109660e24012801b02661d34049855106be004c1b0843121162fb40748609079e210c2e582bf034e08bc0e58001097239cc73c857b2246200c1c38e688973144425c40e18a2212ca049c09302da0382297c3870f861c0a070c09301c23194194814f0e3a157c2ac85630c620d140fc83070a5e02fc0b58b890432039c11d8fe504f606d442d452f8652053c2af855109f613f43038b8e81c3319404987a310de0ca4249855f0ab218c407084bf16c60ca45eb855f0aa2181c4898451078b02fc0b540e18abe156463280930c622f5c194814f0e3a15441b189610c0e2fe47f240938ce205d41e281f918ca0d14070867111f21c74249848f0c2615441af80930a5e0f3c3ec80df045e08ea3ecc5b1063e087c2f4851f24961932297c0e3063e07e42974093863e07e41a288f912ba1c742ac85510b92024c5d580e30a5f03a4492823a8127257438e80250ac62604049876119d63dec18385b5225624721e2c55f0ab218c2070cc650e3a) (ReplayFast.packedGroup 6 0x1c0434840f5898a134c92040dd842e00b4003864b0002076c6078c93000e0004390871b0e3a03745cb83a901ea080c3068b6919ea0f9c1128ce51396200c806863510a6101c0dd8ce90dea0a7a07ac3a9000e000401e87210e361c7407a884d07ce1f0c3e5904b0462181c31a904d10a608942c1840719ca25340dd8cd50e1a0a7a06ec0dd000e0c0c26b82f1098a1c6c17c40dd81ba2c3217cc3ff0b15085e02f82170c8e192466c429f99d218dc6374221873e01ac67842178fae3372107c20d177907760e681d91715017e02f802c83a3187c30d8b1e81d7187c58a405f8e361c7438583530edd00b60758d11005a08840e5800718c6131426981cd1916168c17f402d81d6344410b8cd1005a017c387855f19f906c60f985d080bf00b40758d110ba203ac688821719a207cc957402d81d6344410b8cd10e3a017c22f820f0362322c0f4802d159a4b0456441b18026085c66880eb1a22017c10787210e3e1c740d88d2d0b3a07442b381dd1309083e37c870f1a66118467e41dd88be1c7c38e86cd258225fa0e8c59d000e318c390857d196214bc69141b18c2606a418182f90e3a08f495e405f81d6344410b8cd103a206c4696859300be20648b381dd22a2322a0eec4cd09a6077202fd0c106ea322c02f8237188106c600981d101d6344410b8cd1000e318c390871f099a134c2ce81b11236159c2b48cb10c7220448608c8b03bb08dc24686f90c6d06c600381b118c507460758d11042e33440038c63158e06c60f481f319162ecc860802f1c0903ae2c6821719a203ac67e83990b1e001c631871f099a1c7426981b1191616a40e8888b0552460c37786d7176634c422f81dd20d6444443541d180261c8410b8cd101d633f40d88c8b0b5205fc1cc85b1099a134c699848308c21b745af8e0b0e2106c61cc800718c615bc0e88061036234cc94d9111225906c6030800718c607441cc858f0ade169496186d9250a06c4428828f213e14b2075c21719a2151c07586fb0c6e322c1c0821719a24b0c2d2858c81d7085c66880eb17660e740038c63005e34cc1c0858f0ade16c41ac81790e361c7414f8c8b041e435c2f18551051e0e1c626900b1a461f448b386990d2a412c2a48b650bde21322a8c21719a20e740038c63005e163c2b7871d0aa216e434f856320d6428484d45b9a0161a645a34563840616c42f186d9073a001c631802f0b1e15bc1ac81790e361a7c34b906b1022412c8b2818d0bde09ac43f8d228aa31c6c38e8b650d362d121c3c00718c61c8438d8cf504062764658429f842e3344009839d000e318c2b785b10e3e083c86b85e30c82191c69685d51a45083e1ce800718c60154017917681d70e042a880eb03ce0a9c87190f481d7085c6688c8b0702001c631872106060bc42b186411a5a32c414f8ced01d62f8410c820f0b720a241f387c30ae60e1a2b1c2170a8e33422a8cd33042e334426684d31882123423585511916151c42c4551842e33440f38ac70a8f0e3c6584381800e076c6314217800e318c10b83811a2207442b14381842e08840e584c509a6168417fd0f108b5085e10b8cfd1962151c17f8bb30aa219141c08c408c8b19140038c63007a464a322c00718c615ec3cc8639a01a448a2a8c2ff1766151c0038c631962085c67e85511a22212462080511866082c691821719fa1c3c2d08fdc8aa3192c67642ff85fe18e4688429f800e318c14f85508a8f32c42a38d1107522ecc31cc7330b1b19046964547800e318c658857b007a085c67e85a10e1e0bfc5d983a319da344c69187030f9641341b583ef01da2f8217fc5a1042e33f426284d300d207cc3be90f308b5085e10b8d33099a0be417f84d3091e32c42a38c41090e11944888c8b056e0a545a183a5074e344407b8bb28a8f085c6998547236634422a3c00718c632c42c686dd074a423c2a38852842f16ac10b8ebd1765085e1598c41042e04fc67e4563a20a322a2afc38d196115460748be08a5b169438f871d10be1b5c22f837507321be468845138a961b32110c1cb000e318c0ec81cd176615ac645420f9962348c0038c630606135c17884c517c20884202820f15e50ff621d84a108a50fb619f8cda87d3004c05b917e86c7004c2c292a0856b003c87041ed83da0ad46ef83e91ba10ad61f683ef1e3907b67b68de907d63cb20b2c30d1851042627187c521020792049c4270a3d009619a84270c362aba009c01311be04240b2871d029e004c04980250ac6235c12a8253068a22fc46280bf065207e48468b8921fd0596084801302ea0ad42a886d48213004c46f810902ca128447c8013091e128c0ba81ed0a3e21143c9890d066a49341a4830906160d8c46841ed883607b432243639712046405f8995128d0ac684083fc82cb004c15a81750562046447c850302ca237c48688e311a20cd41b183090a5a23ac1a484df0f350426486850b0abe144c47c84ab0212238a289c01311be243424783350a1614540ba851312c2241c2fbc4e1061e15de5bf851a8abf004c15a88f902ea144c158896102322f1a2acc33b0c4e449a2a8c093122a25f2249c50f0ea50ff6213851c86c710c40f641e5861a4172009c16d113e2e1442d83fd02e623e40f288f10a3a20e480888890026024c4c5890d11d627d446590d3019e0d8a0f2c1e507fb004c0b988f909c2)) (q (ReplayFast.packedGroup 6 0x5fe2ad801f02fe06040be88db063e14a40c5455b803e06040be80e1113606040c1817d0ab61c6c19588512346086447385e90142139c00191d318e1156e0be818101c2006448188f5081e13a40cf4553868a0c1a294c0df0431038619480e0852315842a9818102fa086414891a2806b00d42c844d989ce31c213fc1cd03b63c1a0bbc287059d02a618684e702b5017e5d4801980be128413f805f0152132415e84c90a1a0064275843b0d0e323481584868153017c2a9801100461594054889b00be240c26c8333065e004400c884f0e3a05dc7f38755118d1366186834910de1fdc32f87b909b11426906853a84ff017c44d852909920b2435d86ef04fe0954493427f84fe0954494427f8a1209fc7db45299206017c44d85530022008c2b280a9061a060c0be855b0d9605dc3df834910de1fdc32f87b90a520a322adc9090a1205de13f82811f6d02a6348811d1f6d017e44d8903015205dc274830d0ab6221c02f87288ab71f044268c5e82ef06040be81770d6a02847e8871282ef1f044438abb0bd206040be8fb30e2502a60bb850f0ec612b405487590ac2156c0bf818109d6496429d40a9868a0ba41a384ad0ec6143c0c0817d221603b410c80a887a31d8c1e84509866a14220bbc17709920af444d830d11da213c48483490fea222441988d28a130c340c1817d09d221bc36486b682ef226c1868177113e242419a8667113226a44cc85090d16079409b886f0fea15c4444874723d6175c35286a11729199e48483350cce1b144ce466792120cd42b2855b0d9a0c340bf818302fa13a4369886f0d6e197c333810712be0a34174910c913f226c484833503ca1fd4444889f1f4e399c4b2489f933220cc4b34895a00e3042445c7b9243921fe2708c1a90df32141a4486b893a48aa084c49d0211217e24c869f0dc51f5e6d78e8b027639723dfc33111a5007e00f871384a623022ddc50d094214ea26ccc5f020e3eda00fc01f11b51316410899a880714143a3431981c607d213cd21d1149059e0b38306840b13f44d141dd86324a32054c0a91256094c4a540a98492093c49a401f803e0cf44638249118101ae11582291c31017e47e86671199007e00f805f00d605b40118011023a154c2b2871b0d221314269845a80d7007c165835300d602a4487406b803e0d4c02f84c905960b0403580a982fe05f464581cd18c501ae389871b0e3a05f448b89271252248c48c831509c2096c19c8b7718c6081410582791939017e16382c500be156c2a985ca80bf007c38d85610aa61824162806b02fe05f407488bb00be077462a406b80d6230200fc181030602a41908307000617a43eb8011003e006402580cd09b2100c8c240a98b76060400c8183069e02a418345bb869e0d4c42f855302fe06042b2818302fa0c1c92f886b117607d416285bb02fa3184697820b0f7d21ae16588ba90bf000c1a78fe690b73a6c0ea8ec690b313a4429ce1115752146302832b2345213e19a8908899313240b7889b109b043446644c982de226c0b984c9119a236c18989030d16317c48487b90ec6183c3fb8c2911a5132625684c8902320444268e4f07463922426c391072e392a408cd4b1a920e2c6a64735885e14ea264c76709de004401187350a761324340922121911cd6340876709de15842a98735238a10cc30547ff8626419a3ebc14f0e360cb47f347bf928624bc33389448f5b151c83047a388423e323cdc5a11f8d1d560a88153004e1f1c91d452d848214b411d449188421afa1dac491173a1b7c1da8d7e8e9713ac80b84ab09a21152399c1e318611c262d38435207d179e10085e68d731ae431592468df7125428d46dd86e61d5a36bc6c70d860bfa36ac4950f591b4e19a86c59f4e1efc0f240c7865a13f408b80c686c707e4812823b1fca0d8c10c46b7861a255c0f246a38f723ed47df4697974e0fc234ac5110ea51a2e19a8685861213a483346718f723ed462f8fc90e5119ae19387388cd3143c277875706e61d62239c23709020f2a0e7c02f039e014c69284728427084c10a83068c9f074c3f646458c9e1be45dc40b3841a02ca31cc68d202918de8be840086e7169480785db06e5183e35e880e8bdf01bc82045e38a1a03ca04cc5dd01320f92009c013240d1756009868a8b73004c604459380262f722c6c01322b1162e009909c8ad7004c5fa45678026382a2b1c0130cd1157e0098b868aa3004c342454980262f62176c01305d9151e00986c4812f004c04b452f80261a8a267c013099d14b600992a089af004c35b44cd802640a2245c01323cd11ee0099130880f004c24543878026431a1c0c013210d0dce009907885ff004c2b340278026009a17cc04306e50a7e27085050f4508c6825886681f703ec80d4221910a1e4490e4217912a083e3c98c2883771bf474840f58b4607ac618405f800e076c0ea8c44805b017c23d802c81bb40ac15d861080d7001c035820f18b101ae105820917a5017e02f800701ba315466c8c9b0af601ac10180f5173e0e8c0ec8c330a82014c65e910518ed03d618182f1000e03a410c406b80be037464d8cd9005a088402f80dd005a03d4035800718aa07645cf81cb039a31dc2b58c7881eb017c06e8c9b000e31542bd803d042e00b4390871f098a1c6c269806b01ea183c1f389cb101a1e240c6826b08a6) (q (ReplayFast.packedGroup 6 0xd5e054870709c6266c054835711ba1c1c271883b108a1ee43c9816511aa179412a88cf057622f21abc8b906ae1c1c45a849d11610d5e38380a909c60d741ad8357120a1c540a685031c1d0d5e054870709c605341ae835b113a22e41ab818309fe383a45cc8951215227644a870721d6227424e89ac913b13d4383829111690d5e1ab8761195d225638380a909c60d741ad9235033d216e3438cc684cb09942af465d86421d8439c44418882197216dc43b247902a605482db11ed0f1619483c4905307f40fd8d1e8d7f20a43fa42db85b6227216ec42705b90dce3a483728d2f15fc2be86c885b7225416d88b90d7e2414196817f0d0241fc2f4849b092a261c4d08cc71326140c34b46bf9172225442d86be8d2f0d5c1ad84df08561a5c43b485ba1d6216a45fc4311177130c1ff46bf82da1afc4bc48b985b622de24e88fe916b12544774895912a138438a82db06ba0d6c213849d092a242c47f88ef192a05f446788dd0a06147441c8845097a1e4c170923885bb3ec441282dc916305f447f489582da216e35f88dc905322246f8460f861222da16dc0a905b623da1acc1190c1d0b6e16d84df11d222741ac890502da20a21fbc6c907ee03c2414c8dd065a030412782531192230c411c6051fc90b6e44e816d05b6237240dc7fd1042024a386c50312710d6638384e102da237418785030e190b6e28182da85bb0d641ad850308250b6e1ae835b0a361c3441c82dd05b612f235fc4270d7d1fee270889510691e8630291868e1b0d741ad857705c20b8c707418389ea060a383c0a911ed0ece383870d0e7102a645883b3015223821d9c357084a1e843fd85391e3a127c1d947fb876610943d0849f06ae3cc23d0c5350a6e1e823dfc50d0f7d1e861ab8f2887670ecc47f47678d1a03fa1d9c4ad076613ac14a8766876710cc1d94767921602a447084250d7f142c1ac835b10510ece1d988e88923139c3ff43f38cbe1b221d9c3b302de22721d9c0a909220fcc27380a906ae0d6435f89051216238419a87ff119e47cc47f85b3093e0ecc0f243f387e602a4248c42911c10fce1f98345049e23221f9c6bf09ce0d5c1ad890500321244195876710460fcc05688c28ecf0c343c987c110da30a449946bf86ae0d6c35f449188f6094c46143b38ff6206c1d940a9892210d4458834702de2274485830d066a1d9c47f86d303ca23bc3fb87b909d616ec3b788b511d2139c05487ff020e216c467476791621244485816f113a0c3425584350f42241427787670a7613fc45bc61b19cd1e86458849112160cd40b7889d029a13a428587a0892310d40b784ab113a0d54482835706b6229c47485f1092122d69188cc7020e1cbc731815691670b6414d48a7914e197c5ae84c30bd219dc84548b182e62372457c65f0e5617a45ae485b8d1a3eda414cdf10c3620a239ac4ed0e691afe2f886be8f431c541ae835b0f424744449863d0e8d0a5628787630a75073e14a81ce8c7718ec42d4211842209f2456cd290d1a2f42455c8ab1e6a0e447ad48ab87520e7478d48a98636150a453c4f317f60e0c08388851872432a452c5f905fd228e030838d225a44848f0489f89ea0a420c0c33f064213e40c0469d8d3a220a3a9c76309251bc6113805903591b162cf86f10b91078e0f186c4802300443a9436380220d8a352c0110d4906060088180830700440c1429180220a42197c011065d1eb600887ac8daf004436b437380220dca00cc01100310fa600883e88027004400945d5802217522c5c0110b1515ae008856a8acf00442b345638022158a2afc0110abd154600885508a8f00442a3452f802214ba26bc01109ad133600884cc89170044245447b802211ea203c011080d0e06008838085ff004417f40278022009a44dc2130345017602e9152913307646be485183a635b2427c22305a500d60488034909b0c8c86d47bf887612842434755832a2aca3a9c56709ee1334646471389f21cf2377d14324261d4a36fc1990b711b76781872f1e091b6e89287c28d930cb48d546c5808645ea35bc53307863ff2352c1510916486a350c4950d23109c25c466989d2199e5c88fb08c9f17c46024363868207e411d81bd0e360cac1b1848b02a2407a1b1c32b0e360d040fc921b20b60d8a31cc5110d761d741a287568427001c109460f89ea18e22f1c3a70dbd09161d08244855b0bcc15645bb89d616ea2c8c0530c9d0ff625085e281f713ac1fe4045808a03ea2b2c4f9247d0bb617a82ec8ac31d8c307409987f2026217cc58105f1156e17886da8993001c63142a186820a82181c007189109f6003827c85db0c0c176432f8a221b5c3ab42918a22060e190833f03031d8436e801a82ff1d74057417d867e1d94784406b89c2286a02fc7770445007e21f845480331d7c3344011803e06040c18011063e468c2f4800300320d2c13c402380d638f41138f0c80330c7c1484011803e00648d1832b0652017c0be821d0142468c19488ab065625dc35a87c1110e06047d988cd09d220d44ba83830cbe103c41d84c912e222ac0088023023a1b544b684a508b100660bf801f030205f42f488db0ab60ba419782190142006442880e1049e254426c88a48ab717a400181810306006413cc71b217500661488323119a093c0be818101c2006444d895912aa2aec442879104f1) (ReplayFast.packedGroup 6 0x38f46fa8dbf076e0f0c0278f671f3e163c1ba81df10321e7c8e5497189463dca4b6c35301e525ae52184df040e2a724b3c50310ed259630f861b148d258e44f80f292c31d8432c8bf124b5238e185830f15f522fe00588e2915b13cc45f4327864e22b244dc5851135242e324890a92070c4c481495f8a060d6a4aec1f906a11a8e18d86a290df0c344374109950e26fc0848a8a92b70ccc51e49598666290a4aac333066a291a482c4e117350ba624e857683cb127489340f3884e03cc174895503ca24124abc5f1097524164828a47249e29120f2c95505d203cc51e8a4709be0cd4282851d108a1e4c91c8a3503ca0d644da41e583ca291a4aaca3905d3093c174494d953a253454f42e985d2137c53642e981e6489428e8839111204ac53b40f381e60ba43a1c24f14790ba6079895505d22914187856b8a064a32174c2e90ad6290a174c75d1e120ba40bf456b8a221274924825304aa20e441e8a1f14121ecc2b582e105c60cc451b87430d96184c195901109be0aec28183d9146a104c25e84b906da10e44da848d09fa02fc08f8fbd02d515ae1298a1f065649244228793107a1e3412a8a09093a14444a59239061a28d44da819109fa02fc1bc80e102d60bd40fe856b0eb6020c943863092ab093c07948b59462253451745d383f607f41f245a994ea29cc924883b1f6a273c2d4812e81e703cc244cb530a0629b42448a748b53265c4dd44898a3a20ec7da881d0be2273c45a89df1376292c1f9c0a1171103ce0798a3886f31a4c36386c30dc619641f940f381e6043e1248a2481e729b428880f30e86184c36588db0656140c26f851d107220f480887b3021e13f405f816b020e0a662818a7307b21274209814706da047c919410f8a06147441d87b9021e04564dd85e51495043e15d824d141d03ce536850309be147441c90110c3e174c067850309be147441c8a5b20220f6430f841306da0cac288911b09fa02fc0b5810f14e61aec3ae80f308a2244a087c0bf065613f40b581070a06137c28e883920220f6430f841306da174c41e87b30fce12740a3814b023e01e405f83370a2a093411380f1141e10dc0878a4b04b60a6434984a30911043e05f832b09fa05ac0a78511022a043c5f48c191fa617ec30082f5070e1b5c2d4837892a72814583881716d9254671882271df52536187894b893a45324a4c30b1851251e28f831b218620ea4a2c49d0067141401949438be22c220d3c1a70092011c10244d389a6107249ec4a3220524ee30d851892731684241493786364a3249ac13b03be3a32499d2050001073e2cc81ce9263077c0e98f06925f077c0ec8ed0925b191c7c0492b8936127458945d38a063e32146c5830519156e725813b1ce5099e2ad8ba4819318cc38e833f01920b440fe8c5a84870cfc19740c98c662e8412140b983f203240fc85d3036e157c13380b8925314443a4848c91c7003c0c988e28e631cc42fd8d1e84fb09f410c441d8e3a1072493c43b12e524962be8fca91df12fc88c46238c4623ba491c5110e85121624289e0923b07ec04f48ef91de18c248dca45146a4844521448593c620d44ee41c9839212121bcc37900ed246610f89070c0d245e1d389d890eb144443a81c7229124560fc831f1f424002487c54b1c11243626a84d28ea31d44485c63d0c8e3dda3e6c1510f991d3e3a7821c9213394c6cd813b1cfd241e10f85850431237677d81d31b4d196e46288dc89a7134c32d8306920b138426f8b169207096c086827292030ec41d28d8091ff1ecc63a48fd8876129480948f98a2217ec30085490dae41a22d5c5ab0b3e0f4a34ac6d70d29044e089902291ef1a3c66148f58876120c039910291e30cd41988a68882b140c1ec841f08291cb6663872d19f1236e288875d193102e646d80b9004d23be0fe821e8aa71c740fc855291db441477a48eb8a061e8a134c54b0a9e1534134909091d316642bd81ce8b531d6c13c85a903f218c2473c549012d17862f090b28eb32e843ac412f949629d441a8a72825b04bc096802691c709a42ab880a91c3186c3d148df84ba0ada46ec6030bfa0bfa46dc8db004d1c4614387109157488c1228baf1e1d16f62de85c105fd0576455815c91b70e1c84a4443803a110c68f48d784c609e246ad23914a90a5e3ba8912835706ac14b48d386f20f3244cc8991d3d234690e8b388ad7053c2b58be903f609e2467c42f09560f32057c32b015d233629792469197098c01348c9904a1e8a1abc43f06ad231e27184df13f1196630085fb05fd0abe157865919e520c62a78dc88f071e0c41847ef89c2147480391f68cdb10bc2558b5c8ae315c433688630fdd231638f905a918737c45494663866a2a4a054c0a90cc5002605480088f0f02a43c3477981521de2418c0a91061230605491648fdf02a43f7477b81521dea3c1c0a90f051dfe054877e917b0ccc51f48b9a0420f3a312c5b30dcd165e31287410b2e104a45bd0072491227644e8a00916b0c5494648b186622982457c8af0e51227641a89e680330cac00c489583f242341a88613019e1e8a3eac6ab0faa03fa3c5c62719cd1c1e3c5883486bb123c453435b884e4a0210bc30f042e36e21abc11120450b765cc887681531c1c1ab88b506ae1c1c45b88951216144435d8895121602a438384e305ba184c30f90691191)))) (q (q (ReplayFast.packedGroup 6 0x232e57a8315057a292a08bc03300361d5441d8fb5103a16a44388a250bea277c12880a1141e081415d8107141e29cc24e883d0f6614540a58079022d182e3bc8796822f06d41a081171196447c0fa869710d2182c100823c919747ec36487750cf21a242af89228b5310ac26f8a750b5247dc51248c9822e0444445c0d701b2009a1b0c5e90c8e0d843644875904a21c61a0814f03f20d8c13c884b818a035c06c88ca904b0ca40fc80bf018a03847f289071f36181c2ed908c900b0d040a7832903f202fc5db88c5120e14b23aac01b223519ee187830d138d189e1a28511242e18a419787570d8618ac38d81f90656121432c87551c0d12e650c89b105ae282a242c32b068a07e46008485098e000c90d85e901763ecc39e8097033619ec2af4485868a07e447c918b1f6602ec0cd88e6809f013c8fb91f885bb29d44258a24803705b400d41dd9d76283200dc01b02fa077416e90eb153d0b7616e83b78a0a43ac1db44418f7212121dbc877058e20ec4458a5685bb43ac4e3401b83ba00cc00d89c5138e0b7444f89c885bb127421584df0a0a251428b89b91072404416e83631366094415f89b085bb033c470401b867a137c16e801b088212e424e842b249220ec41e87b90f1a0edc43684850a221d843ab82c50d26451450344b98a06189a220ca9b146210ac402886c80370b7419e831f03f2110438d84b9093a10ac924883d0f1a006c311879e8973227c54e444183f20c7c16e84df153e013c54d851108563ec425c883b107e20f41628fb50f1e1e344ba85b5241611048a548058f7220ec92442dd89be1414402861d104a189c24e922b05ba288a412c71b0a0a0cf426f831f03f2209424e922b10c2188c524482589be2994215893a8c3b137c533861d1535201628284df033a189c24e851b10761ee415c84848c4f0b74517426385ba28c20cec33d09be0c7c0fc82b90c4e0d8c06780d90d4a09e4462825904c6122c0ce8219037e06140e28613100a1274464851a900b3a6452a462794ae218454d4623980231a42f4860100062eb45dd848b01b214b200dc33d0a221d8400d87570c561a4c361896088831a4c32f90690882184c2af864d03363cda242c5e510da2882110ca491ae229520eec1dd02fa08844e48505251a0b1c242422182fa1c8c16389370a0a15bc1108a5883bb00cc0ee8623093a189c402870d1365201624e842b128d189e38e833d063e1d0441d881d1f6a3b0490889b70be2277c0508bac8c47188c4e28817145d077601984df03ba1274313883b1f6a20148fb89cf136520167da9211063e3b044e489b724560ae44dc41dd8c46254c282893703ba276a3a0c49d0c4f10ac28f46238a060c7c43b883b1d82271230ec42b1289137628288710e81081e04381f481e743ac4ff40eb8d1e1162019c033147a03ac01980f3040e1374545829122b5081e075803301e6081c0be8a8a840f03cc019820701d600cc0798a89113e2a2a103ca871f62257c41d8a291f6a4844527824d14260644207820681d700cc51e861d006603cc2b584e101d518760198a3d0256224c41084270a3e1274543456b8676189c2a0c427155d079630e81e4884721844df420782da26fa075d0eb151103263138423155d00ce2158032809f127454d403381e605b4019804f148a26d418d856a806703cc0b680f3006605f402784df1f5e137c41d8fb5040e25ea019c0f302da013c019849d153627142f88503115100ce40280eb009e03cc28180330a3e20ec7da896b063a0cfc2888839202210ec2518875019209241ec861f0f4628c42098f0106da120c36387490a82188a064c51f10763ed44b591f7139e17c44d980030191201602780f3100a144449186cb0c2620940b6896c904b123c21d848306da140c1ec8877104a104a4b6c0f3009e147c41d8fb5057225ae25c848515e9201626f816d0066081c4b540c98a220d4c16280c9100925ae24e8a9c81d703ac37780f3009e03ac28f883b1f6a29144e7816d13691bbe24d8a3a81d703cc075817d09be1bbc103895189362a02377c0f301d6013c28f883b0dde05b47da817d12f51bbe26f82068adf2a7c8388a588a83037c0768950890b0c6c4b540eb92f225fc079833f12da14443ab8693100a184c24280eb0dde147c41d8fb50a2a013c0b6854112ea10dc4a880e311b9150628f883d0f1a20fc3c78a0912e21b9c32685f1164d03ae07984df12da088c075897c890b25e4079897f0a2225b44028613067e05b43ab851f10763ed441c9011009e0b1424289771ee611e41248f490a82254406788ea8a83072c0f081e903ce00047bd8da70ade0e742a0497f81e625f6027816d0067147c41d8fb509be00cc4bdc9c9139e2a7a4bcc49d093629f24bbc515086d25d650d89cf136125ce0788077091525c62db85b5162525ae18a89b68973295c25c89c692c717c42fa8a30925717c42fa8ae4890b137c24284b9139e2c2a40cc9b5097228d2075c92b23620cec557849b01d506762458659043e08740fe8387033a0bfa3cfc9c9097229620e4c1c90905013e027896301e6145421b879f0c660d4c83d479f809e258c28a843701e6109c31983531f06187c52343b7946621b44e44033840e290c4da803305ae28dc15c8a34809f10ac07990eb12c625b44b5849d08be25c431980ed01de039c4b283891f2a) (ReplayFast.packedGroup 6 0xa8c21588dd033a26c2125c4df092a140428d883b1f6a10ac4b5412f8a0607e418f82c10e3a137c43b8839107640443dc8fb50496107c44a860b0ade0b5c55e812f1675182e18f82c103f21c7444e8a0313a204be1b187611012038c07382a311b900ae07980070ed205b453783290056292c0bf84df0a02125428d883b1f6a049e8388a74805702fc26f8501092a146c41e878d0f6620ec40e8839202204bc1028107028e052c5398a3911b2049c091842b0a020f6430f824d0f46104c068846b06de1b8c32f86c90bd2277c015860b239504be28084950a3620ec7da812e8ed3001c26f8717022a0b043b441158a02125428d883b0f7204523b4c41f092a206415f824d09711d564e285e514a91c5e4b3883b0f72294490e89c08adf137c49b889c8a2f27c42f28b2c84972344500422389ee116a079c0f30a2e088c26f8007049615bc5498501092a146c4228793146625245344663892a15da2b7c99711e2137c2b78501092a15dc1848a588adf15bc59e424b800e088c28b80f3049618e61298a328adf470431c424b8ade0aec4258a47049628722b7c66309be140424a851b10763ed438b88710add1c5e33184df0a02125428d88450f262964386c9552471198e05f91c10cc618e45c48b3c8c73134c91c427b8f7209ea30ec323017e28dc506819110c916a624a85588a2f088c26f802489a71ff44108876890b1aa441641c5837e0712111c0f304460ede0b68a7686b3311c41c42238446001c28284df085629bc24a8517107220ec444901106b1088e0b680f38a2a03cc0ba800704460eda220c35310850ede09a8a93092a10ac3cf82c714d204a43688a9d0d3e0a5e1a98e96833b0b040ce4223952610ac24a82b90f3d03ce003851502ea03cc26f8505092a146c41d883920222224215835881e7270428280f30446127443b883b1f6a273c14b40f38a0a137c43b883b0f720ae407943598e2e0f6430d8feb20be104c23382e10f01088e26f82230e462704530922b052f0edc547422389be146c41d8fb51382273c5484177939e299a079c5e514a102ae04280f08067110441d4009a1d605d2003c0090eaa1da4019861d0156001c31c8be30c52029a003c0330c3a1d54004800710e203cc18480090c3a02ac64a8a4e81e71fbc1a487f511122a2c75d8a5e800f07e405f8329043e17a400387ef154e2a22055c7550c3a03cc00480330a2a088c0558a8702ee0a5c185830906b22b6214bc7ef0d8505de19684fd0e36053c0fc80bf0442087c10285fb02ee14441a28627090a134c36b87cd121a0f948348015026224a449e836682ef02fc1028177052d02ae0048755044603cc01985150b522a2c05582530e191fbe1988a5e8b532a2427085a884471d5430e80090066088c3bcc8710ed3094c51442238eaa1874004877911c6109c00480f30eaa14543bb82230ed22a2a3bcc033000f053c14c80071f8620923b4c33512962a1a3aac0f3001229b23a0c7cd02391cce2f28b2a8e1b2be457d8ae30a060cc448246c3884e252a084c10914d91876079911a83071da442a40f38012060c0be8a8b02da060c0798009084e3ec430d883b0a321ee452f86078572122218ed0070609060e0b684270c0e00cc0048a8b137e2a1c92485110a0620ec211831d0c3a060c544461d9f6a20dc7608a288c0f00240b68505137e108c27182b90b532a1c4358a5e891326fc2f28a4e8847293c2118a86882b3aec57044078f72067a13dc83b12cd045e282833505d102ae3bb90fb0c52029c0ba404f945e28c441a8a2080370d0485e400992ce002408b8755006621143c9801b009e2f8c31c842b0c52029c28180aa814f0ca405f8fe50442181a027c8450f2620e444488f1247232546f88a58803721143c9883b1f6a20e44448009022e1d5400d8033014e013c13d837906b22f3c614830b14410de61298a2284f70cb427e83450a221c740a781f9017e3f9424285530c4e17ec14c822109a62434102872f0dae0f9413d9069002a035c2ab902b04761ccc261892924aa03c2027c3450a2214543bb90fb0eae1b0c203804f04430ca40fc80bf120d029e21588f1044248e4053422186b2088214cc1f901c1088647884df129a255c30e40ab815625048c78c288157288c3f78a66809f013c20f80ab066230a418588b48157288c3868a66814f088452c400992ce002408b801b14b600cc41c88890856029c31c8488814f3aec53b40098066006c3aa811700121d04539400994b620ec7da85a9085629cc41c88891ae229dc41e878d0f662074808849d11b2137c11283d9053228942fa825107e2277c05080a701560814083814702960494090877900121e5c873808101aa0e4420a42998a2229cc24e80bf06f2081483481070c260a6208bc9670eaa137c019883b108a3ed43c9811712ae0954475892310e2236c1298a0714660aec47349238586286a475c117108a1e4c41d8fb509be255c41e878d0f6620743f0883920221d54019893b10e2094c12a842b09be28bc50391f90a060f64012836107ea0fc451980a11246081415d8613020e2884475841302960c2491c805b072230cc16f82709277212c47cc2531461239e8198a20919728bc4828a3090970d040a7832903f202fc0708fe5100a212c109411790763ed43aa801b022e232c53a84fd08762386252868108a5)) (q (ReplayFast.packedGroup 6 0xce1578127006609741578127029e042438e802b000e2a0c5368a8922b6098c41d8fb5060a093c5148fc314790abe093802b000e0abc12e8a83092a293c536881b24721de44ad42afa2b6001c0158127150605b4131883b1f6a2a241828a6d1452093c4128a3c824f145409382b902e9049e01589bf09c600ac003812709c6199c59941ab93fe001c0158a83024f098c41d87b9091104260158a8b021200ac00382ae822f125428283390d5206ac25b8744821304241708117005629b4019802b149e1414307411785c6045c170802b057a0b5c4df8a6d10ba293a08bc2e1021200ac00385150eea210c08b84e313de27f44c689e4822f098c08b9009024d0b8e170802b000e2d3c463802485c300ac003825d055f2a0c01584950a0a0abc25b81ab14bd0abe131835914bd09760b6802b04ba0abc16bc4e3137d0abe131883b0f72181a084d15b0056042412e849504c62a2441d8fb502da29b419a84bb0c7a449a084c9ff005609741318839107622243dc88330912297c15c82bd021109760158007150506ae41981290909045e08b849504c6225c42286990f2640cc59b411796662d9c1848116833b127438341278e6627ba079c10d1941013e12d8126809304a452d402b800e03cc015825d009e012426f819d04c620ec7da82dd035623e20cec4df12ce20ec7da895705ba2a42024c25d009e00ac079800705ae067405f8329029e137c1578501092a146c41d8fb5049e0b842a980a705323f9431491e90bd2012406c80d709761b7c52b8bcf14cd0b864ab8a44855f02fc19484df0a0621dc41d8fb5049e0abc7f285e909762a42024c71d06861af440280d900910abe4ab8b1c84c7140437d411984a60954503404f84ba013c01580f309be001c08c8501092a146c41c88450fce1e4c157835104c60de401584df000e03cc12e804f0232140424a851b108a1e4c41d881d10720abc1a8883d0f1a1ecc3f0842b04a60f6412a836107ea0fc450380a1040a041c0a5814705762884184923905be0b841718271064e12f21e1c253143d0d461298a2e855f001c079802b04ba013c08c84df0a02125428d8839108a1e4c41d87e10fce0cb40a782af049e0d441318a3704aa07e42a980e104b202fc30e8185040a2924083830904e10d46015825d10e2137c28084950a3620e4215824f108a1e4c41e878d0f6620ec40e87e104aa28241b082bb07b245844ef8a35017e0c2491c820505be0b841718107097a052c0a38271064f11a43128ab8855f137c28d88450f2620e480882551432093c52181f9112a299419889a511a9046608c817784a628aa08cc503065a053c05f8877040a21143c9811910e2154c4588be92472294208cc24f147d013e0158253055e0974015800715fe137c51585010a3620ec7da804f119628c417082e310fe0f6432f8781023205da157c2af0056137c24a85010a3620ec7da825d068e03cc00385150eee093c193884b014e18a467f9246809341a425f81f9065202fc14c80d702d601243e68026864f265c48d42af84ba00ac07980070a060ca40a783470e3a14543bb824f064e07e405385530c52267c1579246864f2c7445e890516350b5e28184d284f709545554263866222cc614425d80560d1c88d41ab89be255a08ac3531d0d00ce12e811917120aec193402b822a00cc015911b000e29bc24a84df0a02146c41d881d144a17d41f989de822b03cc019802b035604bc0b684df092a140428d883b1f6a045449b8262835700ac003816d0a0621dc41d87b9138221b4515403381e600ac019816d035609ec16b82dd865a05fa16bc4df0a02125428d883b103a20f43d982d7068a13f41968a73144a17d412889df141e0284102810711922f140a38a5b023e06d41a8823f05f60dcc15b42d7821e28e213dc1ab005600cc0b68501092a109c16e424b871247220d5c03302da001c53740338a2a05d401580f3000e06ac875871709be1254280851b107a1e3441d87b9006609ec3aa885f0cbe13d432e40338e2e00cc15f89b30856094425c422383b23b32019c4df092a1404019851a8357001c1258716822b26cc8fb89c6805704544cb802a82ef10e41114127866e06aa015c02b022a446c0b68127000e04d422082c509be1254280851b107a1ecc41d8fb50a2a05dc0948147029225d421583531d0e3a2c49a83c3086d05de26f84950a02146c41d8fb502ee26e2093c0f3000e049c097c7611085049e4e08a910856273c44287911042317c924851f020e2a3c2479236822b00ac003812f022a29bc26f8501092a146c41e87b310763ed405f8a5b0252292c0938fbd040906763ae80ae825f00ac0ce816d025e137c28084950a3620ec3dc81f9063e03cc003813504961d84215827b025230fc743855301da039c8008219031622fc0f08f9a825f001c097419d82da00ac26f800701e604bc24a85010a3620f43c687b310761ee441c87e7063e0cfc28a819d0ec204d4215881904f604a419b8e8b02923a1c03c90eb026a09ec0948c3f05a21d5442f869f0536197c14e825909660f0c39b81a9042607d213dc9b90bca29220cec007049604be0b68716805700ac4cb911b057200ae0158875000e04bc08ac19d09be04520cec4df04f6145a097c02b01e6001c09780f30a0207e418f871d04961c8c1b1876101b21f1c07180e7057e) (q (ReplayFast.packedGroup 6 0xc76270826310763ed418e8305145d0c762708263107a1e3441d8fb5092a2ab418e8a2313661a7c8a08aba863b138418e8262825f04bc2354291932e05d20c1c325134d00ae1f3802a800f0a142158007058a093450a400788560a14148817d000e060c230816d06be15ac00389c908da216c4a8446d89e61a8c48f446186be001c230849b10b629fa1afcc9508710a46215828505220d7c00384f308d61cb44bc84270a3e20ec3dc8fb518be0e0c083865f202911ae12682c514350d7e0b6824d058a26c2148c249000e13e4148816d0ece109c4d9835f146511862ac8a9e83930c1450d41c7838e072221cc4e109c6271a207c9b3060a271a087c24f021d0a1651a8285058e10aa142c42b148606ac24e816d136a138c21c849d067e024c0b689b508c229144af8a1f0186486c41d840f06060a141418d1c88c305b44da84e3093a04bc21cca4724560ae451b442b80122ab488d418389f2060a0f2c33b03c9105e2688b8c880f03bc20043f389c6101a1edc431114d0dc6186878a8627138427189ea85c33ed445742978d0e32ca13cc50106620c3c270866284e714442528be30d7618ac47a801084bb0bb411e425b895e422c1ef840119ea22b2107c20f045b08b448082e2845b0e7c1d583ad1b09083e8ff8d9a83ef0ca40ba413380e604ca0bfca2d0856294a091c00d041d03860448085004d02a67c3864b1edd006e0bf801b01520d4c35540d3887215145b840a982fe006c061860506563f941f9403396aa2d2a00dc01b02fe0cac38d8033015207e419e8622815300cc00d82c51482093450b407d87b62c441268ac2806705d400d899702fd006e07090eb14a601f400d80e102da270c0198a6306720a5c542403381c200cc19e817f03f205b45ba8b6b16920974273825b01522dca03ec01b006605fc070816d0ec2189c4e18a63152a0974546401b806605fc0fc822506561c6c1b180d90d4a006c0bf80e102da00cc19e81f906c60364352827904b20cac170848b043206144e18a8509ce3a62019c0e121d6294c03e80e102da00cc4e18a41152a298c189822d0f6e44fc5424033953201f4070816d113e340c4e18a53150a139c0198a9509322a3203eca53150a03840b6807d1386139c2f287b71112290454c8c7d20bd0346005811c815317943dd87e3021a0c4c0bf832b0e363a6413981850cbe086427a80bb0e82405203ec0e102da48b415f89c314a6043454284e70bca29044798a17152a2a343db87bb07b2108430f85b50932141c80881f70f661e3420b84130066052c06980d106e21184091807d0f0e02a2070ca7102ea0fcc0bf887114c6294c0bf80bf03f203840c28205020e0c2412d82710fc23dfa04ec4db0e620272230c46108d6051a20fc43b11ea416424643f394e2093c520425d825209721f8c65f0e250bee25788ac84bb043424c8bc50d3e141c019825d0f5d05fe0bf8a2c852f139c64485e482ff0bec1f882c707e205fc54c82fb152a05b44e1841f08da298c34d83f30da2340c09a829687e7298c30d8ebb11221e3c3468d29198e17a41f98a7a88db0bec15c83f185f643ac529831102fe2a6454a846f21de270c086846d14c6142c75d888d0fc20fc21f9c42507e511be0b682fa82ff05fc09782fb85f629c20bfca2d08de0bec2368a5309f229c40b683210522197432f89c314c6043448187b502fd11b623680e5057e094450b446f88da107e20f8a8488db0bec538816d138502a605486e488d31a346634439892e12645b0442b830e285a1b9c4f906e6179c2a34423868a1d7433f84230ac60bac215855f0bce0bfa215c75d0ce641ca211c5550c56233217dc253145905fe5318a8d178a05fc54a401b9482006c52942f3a2de0ada0d3c32d09fa47f40d3426185e6066e17d82610a59025e19581f904363f941a2871d1802066c04b862b0c52152426385d4883f02b451643db84aa093c55a41f787b6185c2f681f70bb10fd637484650dc10fce2d9864c87e31fc412d9202876713ac22b4361863619c2157c2af06fd0d6689c823e84eb3f3c13a40ad89ce17d4056886d1aaa2ac2193c5470eb50ba619586010afe1cf216bc2d71edd0b8e78f8f6b074e3672157c5ef055d0b860fc834111ad0b5e2f18f22855f169c882823e851b0f542d083cc841f002c06d41d78e9e0bec14641498ec64862079c6bb0ea500ce07985e480130424004814903ae06ac019802b000e2a0c24a85010d060abc52f8a6d171202fc543869f05ae12dc2368a29105e0c2c10742d7866215dc1858a2884bb12dc3ca41d7a23606ae0048149025e04220a4c0330056001c0a48a830a02125453687ef0bee2a220a4c149058e00220a4c0330056001c0a48a8322b606aa0a4c16d029106ae2808a89150e29b418787ef05d105264ff8007005600cc5418263107a1e343d9883b1f6a1ee441c882b0fce125428082af14be239454489bf150e0c6c62f872915761a7c08586610cca0a74237914b0292166c030839d03ae02043cc85eb118100260d58033021200ac003813500120cb427e816d04ba1d745418495055e0ecc745425d805600cc0038a83149e29b43f7923914be2a1c3fa825b0fce0a6a004c007005614540048a830a02108a0d5c1ab0066001c0158a83149e05b453687ef04b90abe0948a5e84bb1254280830922b615da093c4e10975) (ReplayFast.packedGroup 6 0x70c1898a57033e3b044db4181818606040fc831f043e17f448380bd067e1d94165852f0eae245425f84cb00160ffc0738ca88387024c0278009018607e418f821f0bd20714270831503850716004816d012625a427e4181867e06ac31581c4812705b40358093136e00241c181810a22024c0358a51009e00241c183210ec2108c39d809309f219742fc806b092a1b5441e878d07022952049c38300120604288816d02522704004804f084604a43b083210e7617e427c865d02da1254049883d0f1a27141c0c65f0ec21b8c34992470c560e021c1c38302fa0fcc26f850700d6257c56d450787e605b403584df0626098c41d8fb5060a288226fc50707e70fcc27086691f6205b426f4383884e0e0c035816d0a2e14ac924883b1f6a0c1428e89d48a5701ac4af8ade8a3b01ac924883b1f6a20dc51045178706141e0358a56822716cc0894383884e05b41f984e10a0614745c8838289fb04a44e343838a0e4a044ed427d84fa28820d5c1f9063e400490d865a809f013c3b081ab050a002400386ab049228820d5c04f02da06ac3b086ab070626d412489b28707013c875804f03561a840c084ff0a222184547404f800e05b402789b709fa05f452b8a51070606aa27ec16d0626295c52a81ab093a0c6c281842712be3ec42a19251144220ec2f4865f01861ee462f81071a390e0e36a883b09e61ee47da8c5f0d6a0e0c55d81070142197c2f48d16809f05b402784fd0a2e05f44e0451789fa0fcc0b684270a0e271227ec66907e7145c094c3f32439013e29584e104c605b435084fd136a20e43f386a105960b044d889b90252013a27ec52b02da13f2295c6a10a2f05b44e34507916e484227ec6a10ff6271226ec0e31b81134e0568a24895f113425783df0ace130a25bc3330bed1216061860506563f9222dc4950a02146c42287930e1a29da197ca75131a2a6a192ca45178228f2130d0fb0c520cba04bc71d068a08e46008097111617a4300826100063f020dbc0d9036d08b6247822c847302ec192400784d6001a0b5c32909ee05aa05cc2390171110e0a88442882f142c2cb44159bc600021eec94f07b9101e203820d1b95101e32b8ec887e31404537435f8666291215bc5f316dd0a4619691fb0bf2162a141c95f153509f64af8a5684af0e8c6cb40c986760322121c10f078508be1a182b68447315c43d41dd884e186c26e41db860a2d620e4c41515e1066e37485e907e105761988a6682b3250c57e41139792193205ec71d068a300419180c3017a486c2a940bd864607e406180b7064a087c483819b004d01ae28a826b000e01ac0048291064607e419e80c3243609f2035c009155a14540ba82c700d6002203bc43f022501ae0e4851509e62ab40ba82c500d6174403b848f22e2457408d843b051611ac8bd827e80ef09ac00381c90a2a2ab40ba82c500d6174403b84b31f1202f46d780ef0c963dca05ec1df14220e741578f5280ef09ac00381c90a2a2ab40ba82c500d6174415c833d068e210c112807701c603a40778637186a080405e827f03b610b450840bd81d230c42a58609080d01de21d826b000e072428a8aad02ea0b1403585d1067a13cc03b911d0a2218a43ab82430d1e23dc22d8479050605742358a1080ef01ac0e48515155a05d416282b909e6109c21d85d10a3e20e441d8fb500ee02f4005815908d6068c2c382832029056644481dc817b11742e8880b0a9602f42358be522f102f62e8884302ba095a03bc51f1072222423081dc80d709ac0038515155a05d415c82c5016e10c414381351d720384035848f051a0f542e5857f0afa2d72035c26b000e072428a8aad02ea0ae419e8287026a3ae442180b701c2134c1f4804d017a10c41c482c507ce01ac67d8daf1e62121411186b280d709ac00381c9108614545568175067a0a1c05b82b9026a3ae40708431058a01dc25b83cf22721184035407784d6001c0e48515155a05d415c833d050e04d475c8843016e038426983e901be0284218835f00ee0f3c117857f0afa2fb420b8107087247040ac851b09bf20ec7da840e82b3138c913815889a710c4845840101e20f7c304857d01b2152c45c40b18fa602c2055c4310155131e00081d91b4d12ee06c87c683931454556928a816f07fc06b83e1016e027a0cdc0d9033501ae281806b0a3620ec7da81c8897314843164287998e0a1c67c4485a42a121225bcc3b0c8a46742be88ef0ead07260e48a0683bb077450e427f84fe14aa246c5f1156112262578cc2836f020c0db8076890b13cc13b8283113618bc22d446f9ee63a1c2318f4888db40ec7e3446b925e3172230c93118a1110611f823b0b3a0bb2111c2231b5d0c5e18b84e302b510ae2df85c505fd0d7e89c835f047d095e56589cd106e2a8a0edc0011e52379c7bd81db04ad0d7e11d8ff51fe6169c1764337a1d206ca192c1f906464a5218ece351ea6102c7b9412f81c20f3208dc43b0235001e2158285000e0b1c097429b860a288a097c2b9025e125422f8515026a1b4414d84410eda11ac270855914d204a434f8e968537299408b8a9c825f04bc15c84e104c620ec7da87b900120c74598829b138a2aec62f86b5070617a408380a105b3197c68e429b89c2098c41e878d10763ed441c87e7092a093414d82c514190a6e19b869f05361b9c16c86470e55))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc027802b00d6017a03fc093018a004408480c1000e00ac035807f0bd202c42708a56818b001c035802b009e094c0088109090a2882058c04f005601ac3e2883b1f6a049c52b4093805601ac031c01114b1013e035816d149600ae0158093000e0044084802b009e13ec54f806304a60464519850312a20ccc47885f680c7013c008802b153e018c0888a92809f0044084802b068e013c03180938d7e40ca031c0110c7100ae0b6802a809b33e48668cc6805700ac18a806301261c8c2828011021202c4026849b01820314087895f15cd031600881090182001c03f85e9084e150a026c0630056024c18a80b109c21c8c28280110212001c28d829f107220ec2f488891f6a1ca432f80c1084e0314026807f25020722026c4fb0666031c21d804c818f076c57540c58056018c2828011021213ec00391cf06b60ccc51240b18022042400380c1018a0a7c2f485f315de01fe1948fe4805700ac03f8a750022042427d806b14de10ec47082ce809b1294229402b80fe00440848007005629d406080b7065a031c2b282050d0241fc26685f909ae383417f8a6f094a04b41be86c0805700ac0088109000e14543ba80c514ea030405b828f02aa0894148891323f608142c481bf0cbe114446484cd009a02c2062c0110212127424d8b5702322d32058cf311bd61b7471a8091006e02c40d9407f80c6409c52d84950022042406280c114ea1a0410281070586283c17d8a6b085a01fc836851e818b018c813849500d600ac0088109000e089428a8775065e244c8fd86ab05220cb40d3865f0b1206fc05b80c1134e1334228804d1bd63b3436e8f31006e15ec938406380220eda027c0110a2a1f52003c0110012001c1428a470a0a013c4da84e3243a21843dc8a430fee20ec386851b1472123c37790eb07b62912027c011000e291c282828502da28e41848ce700222592003c0070012013c062816309c2018c4db85a914a21cb40644163818a013c282800700c626dc52b84e302c60dc45254163a1d6079452a4063818a013c282816300c60c243c54163818a013c19d801112ca058c20184e30872224c21390eb104249244e24163809e0cec00889650a81018e4dd8063243903260648a4c818b05b400380c5049e292a062c04f0a0a0044062816d001204ac21388931042147c24a849b14de046453540c586122594673404f800e00240088a590a06013c54f84e1018a2724350921d15261ee4396883b12a2146a062c011009e2a7c2708503000e2964004816d14ee116c25b8a9302322542027c0110a06001c52c81631392138c0628861009d058e008816d049e29da08cc0c10862070a062c0070022296453b89550ffd024e27085050339013e8758a9c809304b4243401180d6024c008827d0012030c008809300920c4c0278a57061e26dc21385031f62150c41d85e90f723ed47d6887f020e0b62024c0930092004400480b904f9024e0248009090a013c008805f84a62882027c011009e292a024c011050a093c008804f000e292a008c09300be058c004804904d6004406281190172257c51541198a06138445e82b124710316024816300be1384088827904c620ec7da829b0586046205cc34509f6030419483c5018a0a640fc8fe511923e6c11d80b923d1058e004804905ba0044548805f00920b743d288450f262f3c12a892314cd051e0b183068223138428083090012125413182e5019617dc41d810705be1f847da827121621caa02fc0490012017c008c6bb0a22053c38e843b194a129424183df07c223d400884cd0b4e45a44d3410f8862096a02fc05f009e043c088895f15d5044602784e104c620ec7da83051449043e02f804f07e229bc027800901820c5419484fb09c2098c41c883b20223ed439585e91fca28e42f48009009e109c30f9187080a10c41eb8ba314d5017e02482dd0389012602f8009021e04440248147090a0d420a3c95924721fdc3dc921d1389044602f804900120cb406089a7021e0d4418481070c0a03fc411865f12b2087491c818504e9043e1c080498a2a013c0ba805f065a00244d38049021e0c2408881070aca031c0a380b71192009c213832d093a00244a5851f06620de441e88ff033d051e0278242821f0c24083849d001203fc3d0865f0836252c117851e8093017c1968009134e04440838565018e03040a7849d009e1c74213851f107a1ecc0a3814b023e01e40248a6f0a2232941ef83e10dae009c47a841f127a11441be885707ed01261968009134e041c24e804f084e147c41e87b3028e047c3c681110aca031c0248265021e28e405b88c9033e009a132c0ff0f42197c21883f50b6629aa117c83b05be1f8486e41c3889a0f841ab419f86e606f47f48265045d017e0e1819f009e1454141838106920cc402f8a648693002418a84e106921fdc7da87290a06197c2fb8cc712f10a0e0e1819f062a024c004838107e60a0c27083828507138441d8fb50e5617a41418b79145d0fce270895906921ff4410838384c62a3a1c0c04f14e5070e0e1819f833e2a6a1abccf909460d5c07088d30999067e0e28093033e002418484fb084e252c198825314ce28c4199c3c5119220120cfc1c5148a0c240cf41c5809e29d20e1c4e1093a48442628884833f0ccc3614093a236013e027800902da024c18f80bd12d2) (ReplayFast.packedGroup 6 0xc7c0fc818b1ff2037c2d29001120e06ac887401182e6006c008811082ab3f14526402189de006a008c021068e0ae415f82c10e461db40df815502c6061c0d0823502fe08f42f4926707ba004211ec785021a08b20bfc1550e4605fc1488858840b1c8c15f82c105ce3fbc1e483db08b20a4413e40118582055439182bf02c61db4235913d0afa004476c863d1dad06860d0823f01c6076e2308293036722640e688508343445c7f981a104fd061e15c81550e460afc0df816305821db41a08187047a445c0d941878572055439182bf037e058c160876d069e09046fb8ff303b608140d0818718c109061a784bb01c60a8c5d981d9099106fe16087230eda0afc1a081f9063e069c352819d03b6090411e80df037e0a8c483807e83b70d0488b8ff3036606fc03f82a2836708ec071846080430d4c1a381550e460afc16082b90042058c10281db227606ca102cfc5040900860fc831f0682069c35288c50e3a0084150855f01be241a1a3c17302da096a102c251040907960f2926115a107962f985f11549069e1a090a682c706540cf81632276069a0bfc1c9040a07940bf42f386820bca1a1c5951ac50cee2ff88a483af0c8c10e81d704310cce2f8867683cb205c0f243318d3a2aea197c5cb051a1742196ce8d1b6604ec72f43279b4e102c6a143218c3e09e218cc3430a8e237c16a431785a6213416a431586860c9a182c2b521e9091618288ab048a1baa189ce811cf60e2c73a43118be22df44e743098c362ca2182c8ab060a0e8c1c58d92860b36141cb8f1283f70c04414409f83f602d404f83e312310bd6275850f01e61aec14a88f50e120ff20fec50f05ea07e40fe87591f4909f6083878484eb0cd4606424989de19aa0dac6871f6d066e0cd825504a206d2107c20f049e09d2093c12704fa093c0da41278492094c09342fb849a09240cf4223844620da0e2c01b0389061e0d9818703b50bc62a58cba856f40d425c415982b217d415b42ed92c628a42f98a8885d7348439240ab803605b4055811104b617a427482eb058e214c11642eb83f20c7c0618219243602ac00d833d060605b4171c25b045a04447e282148337066c129819e85c3006c3bb40d386460c1c2c986df0176034a16ec5f10f090b666c38d9f07163652158c90b0ea2190c3258f98853f044412d89cf0485034e1758c42817302f405c4007800e034a019c00700650a6e0038b2480fb001c03e401b800e006a14cc0071a050a460038af6850b001c63e4283800e2f0a13ec00715a909e60038a4084eb001c5914271800e2a32132c00711e5098e0038a7a84b7001c4e14243800e2a12117c00714c508b60038a52842b001c54a420f800e2d6a103c00716a108160038adc83cb001c59a41dd800e2cba0edc007167d07260038b40838b001c58141c3800e28b20dac00715d906ce0038b00834f001c55f419f800e2aa20cec007142d066e0038ac2832b001c5694185800e27ca0bfc00713d1058e00389d2825b001c5674129800e2c62093c0071621044e0038b208223001c54b410f800e2a62045c95d01ce049c04681b5211a0444093808b02120b0c194831f05e2486c0fc895d0bc20d04087819503de05d4089876f025216ec236412989560f4a089c11302e9022e0c9808b021d049e088908d024e167449282c30b91049e088908d021225740da8127042a0c62093c111043a06548468109024e04a4194831f05e2486c0fc8fd312ba17844458175025a044e314855f0a8e044c407412d858642347fa876f226a10fc275926b0a46136a094d08d0222064c10e81b5221e15f4103410f821e0872093c0e712b904667258e55071e393a08bcfc50d162a72089c5310a4e1114445411181be2572087d10f0afa07d2084c1f921723f92024c6cb009103261c38fd2818f1b1c60a40c588aa0f3421f813281630bb412040938afa443a03fc71f0e420bfa035c4b1086a0f42031c3451f49017e2c086f6809f16040f885cc8057001c82f8a98804b083c116802505c60e8c7954025875e4692008c00702fd0026538800780d600ac0048011000e0094027850500be295c18d806311520a7c20d835c80c717a42f980ab1441017e008804f000e009401584e300121214510805f084e186c7d88519107620fc52487b90f1e0b0418b8a55020e33e40898a4c80bf00ac00884e314a2125408b8a490582295434c81dc809f00440314025802200ac03184e3004a292a015c02b136e0046094805f009e126c03f831509c20024247802b000e00442828093084e257c012854313ae02c44f64093862a1384049800880231384004802b0022024c4fb40b18bd202aa049cfb108620b8441d407f8056271a02fc07f21d604a4027802b093a2712027c05f0a0a013c02f809300fe1414004802b000e271c21c8315053e146c2f4883b1f6a103c055c0c32001024e02f807f064243ac049800700121214282802b138226cc4e28311084e186c28f8839107620fc41e88890fc21e3c3c6874705be01344de85b303361932049c05f00fe43ac01589c5084e1a6428f8839107a22243c688410c82452a03fc02b2235017e348801100562722027c4e31722146a015c011021201ac015805f092a126c027807f000e0044084806b0056017c24d80c1016e13ec1e288c9099a02ac526407f84a62b6c08c8ad680bf)) (q (ReplayFast.packedGroup 6 0x79c92189728247037c0f7821c816b008404c823d0036071c01282e90476072c028816f0656080c39181a103c2478c0f481e70032490c7fb8ea1016a10fc225897302a2048c2bc811d04d606243e488630a7e19bc24f8651026236b205ac0210132114c34680250036071c174823b23c605bc19580b501e2064c4328217023902d63d080210132114c01282e90036071c11d823d03ce17242aa81e1248600641fd832b0e3602d41f284db0466149c80742338132009401082e9038e08ec11e81e70b9216747fb81e923c6068402882030e5e08ca11ec679170508ee197802483c306840108099004a0ba411d801a80a3008404c802505d2006c0f081a100a208ee2dd80fb0f7e19e487e81e70d8901460f081a10132009410191e30002014411a8d8104760e2492185e28477000400c89d9079a44e43674235827e076448b8e7280a300946cd8f1d1cfe01440ec8c3307120e449218f3c834306843d0802100360cac38d850d01f610ec0b3868d03f6011410f41a1803602640e3816f0ee20ad409a80730c220f3415d81a083c3008404c802505d2006c0e38459124e115408c872f03c2031400c91b3212e0b5c408863d0135078648481e1027a05046ac42338c8636fc79d8fa91db23a544748f0c81370f3400c82d902823cb47b6838b1e990266010801b06561c6c04d80f10a6e148c80787390bd20264001844681b716bc2d180ca8137026c06c80d700361e840e38021094212ac15780cb05d217242aa83e50a461a94010801b06561c6c22382328137006c25084ab0bde008400d832b04761a9438d80db013614dc29182348477008406582e9003612ac0e385c90aaa1e84195871b002a0f9406f85370a46486c11ac4470e7108ce29b8738842f007400b80da824702ec09141938326048e4328122840305cc00d41e7865607bc21585fb184907867298e41027e35320e3d1d90035009601283d50031069e73f86431d11068600c85d10049060e214801883033cac7b5838b1e95059e07d872f0b75059689c8fc7047505161b7801880db059c10a81cb067e1c7400d816900221ae40b2845d101630c40368017001605c418f8181204a24540768145203a032a0a2c14504d2443a0b2c1690396006c0b2817184a2070a0b2c18b0302037c0b24169849a09e20b3c2c7042905960fc833d063e40040088109121e2f320aac1551b8e082c6ed415584120834758415182aa05446c483971e4905567a282571e2d05461c583911b4504de21d8b8c82630e5c1d18f18819b0f4c1da801881970f3c12280198196006453540cb82e6098a063c43b207900661278a3b04a60334540826302de0d1413180c70032289a063c0cb0fee29fc4de830d04c630a40638a5c819729fc1a2871d144e025c0fc8fb517821f843dc8a7901962932066c0cd023f0c347f140cd819a098a05ec335061e1a1409b886f042e09d405e8ce68233130493441038a1a1422069c0d30231019609a82b500ca0b0c04740d381a639441c58e4c81a70e54069410183423a04739838f1cf1034e1d08e48819b05bc4de40cb861e3eec4de814f05ca0ca40658107060e086412c90d0818f00b40b789bd04a6289c066888d049e095451d8a11068207e44ae81a701ae034c6f88155018e2a02066c16f137a1ee47dd8a4d0576095450840c78ac229f2009c0cd046e0f5400940718c963e72009c0cd046e04048828013054e01c423b81a9023e040c349847f04c6297414e87e90ff213ac29d835302ca29aa009c2a700e2054440581e1018e11dc87181310206007423f8263137a05c4278853b0dea0b3c828801282a3033423b8237054e01c468385af0b5a0ed4081c1310206120c2868262819b0a9c0f390e308e643d2063c477054e01c42888151018e228406641518a2201c40e381030261040688283b4819b0404153807108ee0d140b3871d21c640ac098801d02a2040c06682330b2616341408fb702e9033638e83451802007428880cd02ea060c2c680f1040205a422140cd81e205bc06684ed08a9059e28882a7067e0b145da80c723ad040623b81670a220a9c19f8bb50e3a01c41a9834f242e1d5c11a862902021b5c18390e306c9059e23b82a7059e144438e8071205a04c40a88103038e0d140a48be302ea479411a816701e1081e1a291ee840b1d24423855e817b19442eb86a70ae101be0378ece812f1c7411c8345017a025c600888b204a18a40538205138e02f404b834504721c74600888b204a18a40538205137e02f404b834504721c74600888b204a18a4053832303b605cc1028109014226ec272848d0fe62f02102c1db02e608e438e83451802222c0fc8097017a0c8c04f80d3034e409408480a1040a29d4544815d09b108160ed817304721c741a28c01111607e404b80bd0646027c06981a7204a042405084e9040a29b43f78c70840b02f41918097068a08e438e8c0111164094199810883b708e438e83451802222c04b80bd0646409408480a10c52029c0ed8111048627ec18841db84721c741a28c011116025c05e90250c52029c12d40d38d4a034a0dfc3450abe09720d5c4f3040d068618983a1072a39c2008c173002105fe2a785128023006c1a98011055205fc0b682bf030e0ae4154801b0342058c0ed9129040a09fa0d0c01b02c609444d94187803604420bfc011067a) (q (ReplayFast.packedGroup 6 0x7041158de5239a39120e0c57f0afa006c139907d0a9614cc1bf8ff30c7a3e4c0918f6482f315fc2be801b04e641f42c0854b0c7a09f40bc80010a660dfc7f98ecb02463aca0bcc5990036152c2b4817903821f0c31a805d0ef61944114853306fe3fcc7c888a31ec508a67428385045109f62a5837f1fe609f2003c007035615f42e2827f050207cc92182430a6a0a0e7a081331b3d0a062e292430b86001c16783ef0bea0a3c2e281e903e606ac2c081cb0502028c4b14281800207043e186350502037c1418133189a35ca141ce250de23ba2140cd3702663752121c2431b2a048c6d5427f83e617142e1877707ce12cc21b8124800f0f9c0d585c50b860afc09a81730966001c14c84371cfd09f66bc81331de109d62bf80fa84e71d7c83e42719d6a04cc6b542658afe17142a5826483c307847c04269a20a35d2132c0fb06fd06ae2e281aa84c71a3422941d19c9e09bc7a241458266064c7a140d183563e0c0e8861f028a0c247a480d124863dea0bfcf9f1f5205fc7fb425984b204040a78d8c84b336640c98f1a845308a47a28da302663c9212bcdbb1ec204cc79c4243803204cc7a6423d8002415401e8d80845308a478b814f1b1108a60c98228842b0c3418589b283c314dc7b641a19eda3d049008e82824b04947988f73032636ba092c1251e5206146c64125813200646d3410b804a3b540f040a381da2492015c8890055007e117825b0036044414c801f021e3aec44687b91f6a3eec62f829f045a041c14b823c803f08bc092812104ca096c00d811109d20a6403582e3042a095c12c82430e5a06840d5801f038617cc3c28c0505d60cc408580a30cca198430a86190f05007e04b801f04bb09e4127800884b317c440b842103860cc404b832084af006c06885b50e5a067412185f1102e193c3c281c30142041c0c881d6847b006c10a810f06721a6c11e80d119f20a7c7f6802a847b00ac446888f0f721e3462f813d0dcd03f62ae80fd17a903fe0668539047a03fc0b2817d1f1109266d381331e9101c6324807081ff36647a48f5b0a6a03fc7a942458ada00dc60f42419b1a048c6cc423d9b5e36cc0a88d98847738b40da8e1c8467373c6f081b51bbd08ae7938f4702663692114cd970202368a10fc00d121d086608c85ce842f0d4c3bb41c781a2071c55b4201840208ac1138e6c840337e41148dfa83ff3d040918f2083f717cc0e141e781a2071c50c4155882a101c0a3815483c318ec49980d301323b840e68ea681030e2404041dd8712428a0edc38906e900661d38018838f16dc00c41b9875200620dac3a5003106ae21280188343127c00c4193874600620c4c3a1003101ee03d8018830b0eb400c4181892e00620bec39d003105961cd801882a30e6400c414f872e00620a4c3950031051e1c9801882670e4400c4131871e0062091c38d003104061c5801881ff0ec400c40f3875e0062069c3ab003103462d98018819340ec0b240498a220122053c00d014d031607784dc817713d411e40b580b20d0a02fc5a300bd02be124801a815300848d7409d89d20d8204dc9c102de09c2041c01701a101ae041806a81330e7c00c406b80d605f404c8be3030e026c04e81dd030a0434252855108761e1422985f10355027604e82c304aa067204ec17d00d6026c0c38009045a0a0c342825a8137026404d8be30c52144435d84a5220623d47dc82728137026404d84a5029e2f8c31483450a221aec38e8551220610ec13984f7055a07fc0a38456813702645f1862901ae09ca04cc099049e09e204cc17d001101ae64a817d02ea1aec3b184a9036a1c4403580f30b3a05241649146810712a417a401f803e0146162819c803f076c0b4400d803e03bc006401d8e0a06c2006c01b003e0084195879d0036007c29280830d1a014400d801f086605bc010871b08aa02642f485fb0006136c1f2800d003a047204cc0210036007c19580988107007c00d80210656020c04cc539201d020e26a8201003e006c39780ed0132020c23d81fd062e3f4c16740998e5e02ba041c01b003e014439780e70caa196410084350032210c21d843f08960b3c16a8363037218cc041849f092e008c58d40838fae04cc93d4051803614d400f400f801e005c047401f8656008400d80510a6e1ce43558523003e03a490d871b010608642e9844681070cac010801b00a214dc39c9077003d014600f80510c0a03fc83b926280a3014404c801b0a4e007c074802106561c6c21d81fb02ce087a028c01b0132149c00f80e90136014404e8041015202d404180c8816b006c0b981c714e6095450c40a9803e027402080510d1a03a404c801b0a4e026c07181c7098624740708027003242ac041849f0b6617440c0409d80a21a3422c4051803e03a404c801b0a4e026c1aa81c702de0cac7af805108b21a24397821d043e069404183868137486c010832b0e36007421f809c8133006c00f80210a76143404c808d003242ac9394099803605cc0e3808790860b52028c0bb010e022402182b50432006485585d103f2034c0808633027a2594054401f838e006c0108099004a0ba411d80b508b2115408c872f0246006c0108099016a115422c81190e5e007c493805101e2122c09880c500e600644088649013504c60108099016a007c493823d038e0094174823b03d2) (ReplayFast.packedGroup 6 0x142e181e9026e152c81f806100ba00c41b58803101a18d43c487190b32025409c8ec9007220540c68e5b1bd209ac0b0808280bb359c6ad8dab007a04e404a805d20ea1f42030c54f0ad200646b38d771ab600f41b588030c6a02d4378805d1b6a0a3c04a90cf1b7500ee09b8125000e07cc2c085c30ad2072c01d807b1ada0014076820b006a34e201dc03b024a00c40a28029109204dc092800703d216042e1807b1d3e3994113806101da200c6e68091224900ee00385c300f6056409281f30b0215a40e5803b1ad9056609285810b8a00647668145824a00c40d64137824a001c014919b0b8a170c09b8019028a01ec71a41458b8617140038029028a04dc0f48849233616042b4807b0a6a12cc7098e191bfa11e410581cf1c7d05168cd857d00f638ea09bc125000e00a48cd81f30b0215f42b481cb1a7600ec6a041258b86001c014807b0396466c13285810afa15a479c8ea91c46082c00d80ed124a374c14883e7006901ee1a9853905c100a601480070a72006c01485c3042d00a62e185c50afe15f42c08007005201ec0f981cb04ae3c6c6c68ea9005e15d43e180e70c6a30ac711407b83d23b8c77381e91db607cc6b781651dbe18f409b8ee48053001c0f4857d0afe17142e18029026601ec0928eef0c7a3bc409b8ef2824b0514002802900f600c42e28133000e16042be857f0b8615a40e5813710fa049209bcec30a661d343a4843700361ddc16282bf02da1adc91990e30c2204da0a2c0290062171409985810afa072c0ac87d10b223d740a2815f8f9641340304159805200c48068060828b1c0c31e8eb2824b3adc3818f6080f717140148133003207a40f985810afa170c0e582431dd63ab438180530f8618d42c88f4f1ea63b0c5f38749044a40c47a8402983e616040148d61039615f46ca87030f96413401e80618ad2057a014c1e903e616042be85c50ad2072c091802900c2357c6bb803b807a05e2014c8030076001c2c0857d0b8a170c2b48005005200f41b54029900607cc6b38d650c7a35a47618535096635b400d84490eee0dac49482c502da00a2030c1cb0b0207cc030863512de1fb41128be71ad200f40f9857d0ad2072c5f381791b6900ee0f481f30b0215f42bf85c50396049401d807b04e2365c6bd8db70aea42fc3e1863512de1fb41128be71b7904966a58d471a8a353c030803d0aea1f0c31a896f0fda08945f38d5080f701ec0f985810afa35840ac8d9480f700ec0f481f30b0215a40e5800506d6200c40686350f1200e46af806112de1fb41128be71ad1001e0f481f3035616042be85c50396000411e807b028a15d43e18635000d01ee092807b035607cc424817f0ab636020bfc12506da01ec24781ab0afa17142a5817f0382068409d8e56838306ac2c081f3047a00040d6c569039605e20bfc12500f616040d581f3000215f42bf8d9f1b4635340acc20b04de00140c741258b0206ac0f9823d000207a42be85c50b86153c2b481cb02b204946cf81798aea1f2c826815f800a0daa092c1590146006477a8f6d0aea1f0c31a85911ede38e471586f10e320a3c2cc8f71219e04920acc0a31e3a3c846c08edd0aea082c3e186350b223c8c71c8e1d0e32166479382b30469028e0518f1d1b02059478740a3814600640998f3c8147363c0918d9a80f7028c2c081ab0002072c0f9823d0b8a15f40a285750f8618d403d414585063c8203dc1e903e606ac2e281cb000f001c2e185c5035607cc0f481cb00f6057c2c8814517ce08940d781ad0b320a3c0ac822a82bf3b740998ee882b3153c2c8814517ce433c112896f1e9105160a28f22800f36046c78d73000e25bc1128be68147113c4248581035607cc11e800103d215f42e285c30396028c1f3924302721efc2b48159041607820acd09b0f9641341b58d811dba39cc0e78f268147171401680a30b0206ac000857d05de0c040018c910436082c0028a28814717142a6854b0145018e921847508e204e48cd81e900c608fc21b8ec300360d143ab8777058a05b40418b8c80c714cc11f83690272018a051d243207e4a448e14007800e363c6b991511b41001e09981450b223ba2002c00502be001c16282bb0afe15f405485c5035607041f785f114ea05744b1857f0afa02a453a8925017e13644e3400582be001c00285390b8615f42c0857f01520aec2e285b102f23fcc05185f50be20f9c4958b0502b203ec30d869b02fd05e6054896303fa3eca002c15f07ce171401681f30a7215f4002854d0a96095c6dd9243207e006400a8f8f07ca4a3a0afc5c30b8a001c162802d0afe15f405483e7035616043bb843707ce3e0467585f10522083c3d486fe800f17140f981ab0b0215f42bf85c302f20004003801b02be08a422c826d050607442f881c884db006c4248217210508a600d822882bf001c00d81ab02f215fc2e1815f0453085c7c2415f8b8615f40d581790b020004003810700360f9c0f085f105220724136815e83c3006c10b8f8082bf006c1f38925017e028412d84e702be1f04443829e800f09d400341d183a209bc0998d4c82f30f9c003857f01f6171421b400783d207cc0d5857d0afe17142e1854b0396001c00d907d02f20704299837f048507060f98d9f003207820bcc54b0a9e15fc2be801b04e61b3434b800d07ce0fbc2fa85ed02f2)))) (q (q (ReplayFast.packedGroup 6 0x5460b280d302a105960b2814701323c4a0b2cf1f02463cfa0a8c16102a206d47874153816a054c7ef40c78226031a0b1c113012a018449c40c781fa031a0b0c1611e3a3c440a48f2a82c3058479e81311ed5058608081891e95014e00081011d590026029800882bf19b40044159843200220a6ce03001105160b3800882830ecc004413b8e6a002208cc1190011040e081800882732a84004413789260022099c295001104b63df8008825716ec00441298e96002207dc0fb0011049e1aa8008824b49ac004411da4ba002208ac76b0011044e286800882231284004410f895a0022084c4ab001103fe253800881fb13ac00440e78a1e002206cc4350011035e219800881ab10bc00440c98ec60022060c53b001102fe29c80088173149c00440b78a4a002205ac4ed001102ae10f857280e301c44968f7a814f148c004409f840e002203fcfc706b100be68786ad005d01f60b9800880f70024276859d0d5e1484318406d801213b42ce82b680a31ef4004403382de0022015c5f114d9007e3eb801f1896357200fc141027e390a00dc5370011005e29a800880230024066841b01fd002e4678009802e05b412d800b002e0044004801b022208b40558e61053d002e13c818700160a14008822d002e05b412d800b1f7600ac3db401780f6002e004800b003e0b0400b8174803f007c00d801105c5007e0b6800b0012005e425825c8017004400582cf002204ac005c00b00d60a6409a801705961d94746864b022a03bc0288d5c802f0044166800904ba07e40358345019204d40db86a502ea0d140048011065202fc05c80a701fa05aa008c009132e05d400882c502d20672008c0090646006c00880b701ae027a008c017058a002404b801b002e0b1c3b6816d0022007c19e81f9001600cc06c8c6d196e3574746805183be0672019c009002e0cf4008823903f20c8c35285b91952099c1098528802f01f4004c0330182002400d81c305c609440284009802e0024165806c806705b4060401784a6070a005c03303d2005c03f82c100fe005c0b682c70016006c0b88162801700cc2d1880b00163eac6ab807f002e006c18f82c721a6245480e80c3012501fe00b83530066168c883805f002e006c03f831f043605b40fc8d5705720b8a03fc0330b46005c02f8095220e475c00d82fb00fe0ae407a816d04b602d4148801f1d2502d600d84310286028405a8c05022102d605a8649098d01fe168801104f101f604b807a802f005c03e807b012e066a00bc19b00fa01fc01985a3210a005a03fc2cd006606f435281f905aa168c2e0807f03ee0a8a04ac5d1000a1722019c09501aa00cc0ba807b01ce01f2019c10901aa00cc07480e303160b1c1a982f9043a1abc087410981aa00cc074892501c6025485285cb0aaa042408987ad06a60b82089c23f00360472084c0d5006603a449280950b96167c2aa80e3214a08fc2e883c901de006c0898109023b1db40874113847e0a6409a81a7040204a424c8112821f008c13c41098d2a0fb417040e581d2050a06ac06d012b07cc019406d82e20672019c06d012a066c04a806d00fa01b40ba80330682039c00b8ebf1ff1025604a82c30065025604a806d0183070c1298008812b01b40ba8033017e249404a834101ce005c7fc80d521490256036825c806701b404a803302ea0b3c4cb8126806701b403d806b012a0a6409a807d0b8e00cc385870f1d1500ce0198181049e04a204ac06d00f6025412d80e701ca03042be811c818301ec03581350532006c084829101821c2c6e2820d038504263858e9281cf006c00b80b9133e088488740e585c201ec0728125000a066a072c2e100f60a6409a819b000a07bc08e8e651d2607ec10581c4812b0394036c095069604b408486d9021e1d9403680e6821300440b6825b003608bc09981c3063e3fe40c580ab01be0422099c01b04460442096c09505820254099806b0eca0a6409a8e6f025a3572099c09506a60a6c3198f0d1b7e04b60e980e78596067204ac353069604b40d98169039616042e58557214a006c2208ff901ce037c04a8401052224fa096c051025705b400d82e2824b0d14130411d80360bc441881be81ab3afc84640b5803606542f885f3025a498c0cf40a58e1606ca04ac01b197d01ee0048187061e3f8c0874063830a051c04c8d7e80c317440028ff680530964014405b86362bd4441878f103e21ec80888890be21c54273814d07b2108430d850b0c9e3fac20b812b0f46458425e864d08260294098846700b603548b981da80bb39f42328f6880a710bc27683c90a7603a42659016802f2edc0ba4007802e3cc40038dae807700ec0ff8099028e3c5201dcf6d1e5a04047a6403983a6014c8df8590805f00bc5ff402984923ca200bc24102ca006478d400782663d4a002c03b026e049401481e903e616042be85c50b86072c8d9800500c200e401485c52366152c81f92430afa00ec092800703d207cc2c0857f0b8615342b481cb1aee3bfc7358e9d006204e423a806302762f9c723801704d6057c0c640178016005c2be857f023a03ec34b834d1e1500e60e585c30b8a15fc2be858103e607a40038029024a04dc01d91b3000a01842b4805d00723e2c7478ed302720254474820901da37ba01cc125039615a42e2857d0b0207cc014803b2366) (q (ReplayFast.packedGroup 6 0x188406a810f004e253c86c82f1003602ba013c1cb184e11341f084d10bd2065c03e82d505a6066418182a521be009a023c62101aa050c5f6862f008e133c1f081a50346009c13b8211020a0256152813480e7072c04380d5012a026417f8585028601cc1df808f81fe44e40474095816a025204cc0d5016a16842c082ff012b0f7c2908c272115023e00d8460810f072c03cc011001d01ce074802480df043c099403d983e00f40188d6c80bb01747a940678a9e342a032c0eb0409018e2be80e48043001c0954015802a167404a8109002a0034434806303d200142ce8021000e049c03281130c5a3fd431982db05ee12ec2204065800e0054006886900c6167403280950fb648a403780f100664732031c59d022a018a032c11503e6018e82180a905a90056385801480b326c450d8a13102e281a00ac10f000e0052027ca7513763014015c02b14e9010e21e8653028101066c680f31e6900fe74381891d1900ee09b8e7c806b0f7c1f082ff06fa009a016c11301fe0302011c01b0046006c027810103123d6a011c13900823dea00cc02d0032008c0a78db2805b3dec7a4817d1b4d008e0a480188023006c03e810f010e0424087800700fa00b401a801b002200fc200908b09a200ec01180670efa2e3408881e3018a0f7c1f38cf50406013c021818e809f04e478d81491e69008e084810f000e01f4169803b02220c1403c803f0022422c1ef84010066123c01183190c06160c2c290b5018a041c0a587b10f72013c10a805302ae317c104827a80a7094c4d9404f94ea317c4dd402382120444087807d003600b401d80e3006a008c16983050c663b141794023800e08fc01181c702d23dec0808f348077001c016801b021200a2016c0110036001c08881090bde00ec07840118222042402780072486004402780070212006c08880a7007e490c0a88073005a03a42f483f9000642bc841832d02c206246c6404f806a03a400380ca808709ac16a404182623d2201fc01b021e042401f85d1000e079c7bd403f821200fc12a8183142500fe03e8109030629b201dc06902a100d608781090ba100763248da680333d6c0798d988023313c158400f803a004400780070032038c35880c6803b006400886b1003a003c003806301c638940918e1c803b004400780070132061400e8063234e34f200ec1470132004400780e30d62386a008c00f000e0094008801d0132034c0718e20803b00440038025001e038c11d4011800e00940078773000e009400780e31c66062470f400f8032001c00880a300d20074007840d06ce3e1c0c48f2e80230064358801d001e00442058f108023001c00c803b009e007400780110202014c0e680350de500ee00e800f0b4216743218f4f02023cba00ec019001e001c00e8f730e1606c200ec007001e00640518ebd000e3dac2d386411edd003e0078019800e009403185a1012a1c2c00ac7050249003e0038015003200ec020800f0246007401f8000801f001c725813d1ce607cc00781b080831ac401d403f83e2010c35890f51c9e04f473c401d802a00ec00882270246016400381cd01d200fc2c485a1035e00746ea403f802a006401d803f027a001c04a86b11cf207cc007c70b001e019201fc0070d62393a01dc019002a001c051803f00d204f476a8001008206d401d82b31d01010600880071e3e248407487d1046208ca01dc007002a028c0348ed5000200440d4810b044e01640da8f790b3203a40d78233003b1f4482582888033001c0208019014601a4047801d0066037200ec007002a006405180690022007478f89210fa203a476a904b0466219c000401d8082001c00a8019014601a404781cb0022089c0da8e8101d23b54119800101221b6c1444015802a0066003801d03621c2c092401581a6026400380a300d210341b38f328023001c00a803b003202fc04c80d3028e3b840088eda817f001c00c8edd036a048c77b8ee90023168400880f6803302fc76e80191ae502fe04c81851add00ee003803b01ae4414051403f9c9606d472a403b800e009403180db012a00ec4884015800e00544768015007e062405f91051df902fe00a803f03261ac413440358af6082401a403f802a441476f403b846e1be43858102802b001c051806301b203b476f87cf0b4607ac00a8ea50b9a421403e803f124a100401d81ed02aa02fc5748255055503b606c800700c6028c08080d71dd50366003806301463bd406bc5a303d600542e680412009031e70f8e27020238aa05fcddf1ba204046eb40b7816e048419b40b782f61dfc3d5401580ce45d2007c11300c6003c08c815919de120a008c12b236a03ea003c0d9002e02dc00880072092490c07d88f508761bb40b1400781de02fc00b80d9000d0046008803301de02dc00b80fd01da035c06c9105018e313c23e8367087600540a688130106136c14582630006486c92f81f503c9031e05b80bf002e03f406b80d902ca059c00180ab207e0dfc00a80c70876487c38d84da82d33d6c3208f6682cf05a40b2816682d305947ce41678c823e8a0b2c6470c7a3e7a008c0d9002e03bc00841379cee040474340d1812a168c2ce823f026e03420b0c079210603cc19641518256410201ac3eb0069028e0a8816080c7028c03180a302ca360c0808d9082cb028c0a781931e21) (ReplayFast.packedGroup 6 0x4c00385830016023450d8011001e19d40338bb0801700240848013000e002c14680250f3603c40618a311ff6091c03f8a44802b0024084845f002617a4019800707b6005432f87271102221c3c68793128209544dc89b1058602344e2802509322c3a00ac0090212004c05a8033000e22ec07480c300160a3401289b3226e091c03f89b48007000c00b8009002a0a1c54840158012003423481768007005c00985e9000602d40198009000e042400c801b0172020c00a8a910e361cbc02388ba802b00cc00d8083003202e40048109002601f4003814501f610ec00a867b14ae160c17e8051090e0db41bb902b0c220114044908b01e212bc1eb85dd019e1dbc18a8613003e48e416f804d0fbe1f9480887910039007e3fa87f720221ee400ec419096a179200dc0190012042400980070252408c22c80e9087a1cbc0dd80248033002408480b50066001c000802d00e6020c9144017802e0c3c00985e90066002408483db138226dc07d865f0e4e220444387e30f26013416f9238802f1c8c00985e9000602d403e80330012001c08483db00ee2704089804901f6046c47e843b0ede160c33e871d083a00d40a9812e802700240848012802b00cc4e3800d00a5004e0038009028603a4012828d023a18bc05a85210066057c81186fd208610ac33e8653008a020c0969228801f155c00880aa8013003c00d80168003000400381190046000400780130012001c1e0802f01d2005401480310816007a00ac0070002003c00983c11ee611bc00a4013800e0004007801300320f2a009c00700423dec0008f73005e007472c801309023ca477d88011fc22482009c00700423dec7a4858f000203a46f3802f0122004c77d81d510f10086003800101c6008400e8119029900be071802f006e38da017c007000203a40718dc31c62003c1e08e2307d600ba01bc00701c6192c718400181c600e400b83c901120214046800701d2012c01d8f7b1e5238c46f3803707ce0fbc7c08001101a0912000c0071ef6459c3c4892110ce3bec000858501562dea01bc091006e15b400381dd100e20343d38789252602cc43382031f024824000403b8816192c71b4039802e0efc1e480071e92192c7ad402f805e0f2400b402f800e038c18e800f000e002408c8031004700740a6401f9e9237741f58f1a803b04ac8224015805e04fc09e8159002e005404d825504a62854515808d001a00743c28a90802b00bc09f8039002e007c6d38f4901c638c42088f830796379c00b80091e5200c400a83ef01263e0200fc01700fa0564017813f00762b0400f802300121084018401f80720334078801f1b32478c20481b30fd636fa01dc159002e01f40468da70842002c5a7403981d2037c1938d9880630564541802f08c6126402e86f9150d00a600c80e30639008e07180218c96006471b840b1eb5006600b83bb078203a400c8de70c9637b200cc01707760f0401780e300323dec79a8e37006e0fac048802300423c1a011c057044e02dc29e8c0b03b9006600b83bb011a01f400c864b0c823e0a010d183020644e200cc06907820eec03885a720420ee4035884e802f006400b8069000e054200cc00f021e001c00b80210046038c03080d0802f003c00b8029006216c400c812b06fd00c60148031037203cc79440318b6200642d38da70c7e36fa014c0291b4e096401480311b6500a601c80291ef500e601c8029806200a201cc193008100be01780071d0d00be0178e76806304ac921402f883601d401f83e7007600246ae80310072072c2e3803d077a39f402a8409005e020474a8e650f2e017c31a8e6f12de089403d403980ea00fc3248e93016a106c01c8e95222a01bc75f403980ea00fc01d80091aba00c40248409007201b473e403b80ea106c0c9803b0d623572039c1090232408a01fc073007e003c03c83c100e901e603980e31bfa102c73e403f80e6106c03c803f0d6200ea03cc3c900e901ce6ae81930c923a4c01e807300eb192c7464073877a39f42048e95002a024a01ecd5d0062064c20d8025003e478c73287dd0af607646e280df1bfa092c3cc900d007901b689c8e6e80c7043c007808d0b8e001c0124049822603fc09d404781fa0fa41fc915e8047008c0514027953a23ec08b80bd14aa0aec5324011810e0044013800a8023072c0038079004e004402483ca8023072c00890f9001d004600880630396001c074840121160f2405a84cb01820f7c2de807b06a601d483288ba8023021c01381cb000e011c00883ca808f001c036804701c608fc07a85a3068202c2036c57d24c9011e2af806c804f021c01380470b4e01240e5844d09960f7c2a5813b01aa0d4c03a814309a202d4039872f117501d6064831505a501ce3b78701091101260e58010808f021c01381430396011c06a833b095e01241df80ff1f8e03c2024c44d07c2132c26880d50396009409d8bb106a61dbc16980890091011e2d0844d02860f7c2de9106804f021c01380e9011e021c01380e901aa0092013c087077a1684358802701aa02d40e5804705fe14842ef85db0b9601cc03a873f078e1f62039c6b10149011e2bf857d02bd009e0e5808701320354039854b06ee0dec31080470bd2309c0cb844d09a20f84013802501f2038480c825f020a025418140278396152c1bb837b008e))) (q (ReplayFast.packedGroup 4 0x4004810900fa0014003800b0ede046407e809d04aa00b444688c3018213fc01982ed0c1a01647c78499004d002e001800b00c6095450d400b80060004005806304aa284a005c9cf05ba221c086879304aa25040058a490586282a005c063057a2832002c003001623e400481090002002c176800701fa039c060800300661e14083810d04aa093c02c83c3000a019451080ad149d0016004808d000204243068007013e0ac42d58043000a07a40df400b8012042400380fd0266000c000800b150e2a247e28a4f012e1d0a005c003061a0004273800b020e0b740ad800f0f721f0452b87f7110e025c43983248017000c005800f14ae025c1278a44801f0004248815d06be09540458a1a8017000c00085f1139e30143c28887014204343c982551282093c0058a0b1492022c51a400b8002075c04b81911411000e000807d006626ec536800314ea00ac0278785102e0284083810d144a292c0eb8191141e002c04b824d1471002e001807d006626ec0008a7514da016c53b400380fa00045368033137600342694001800601f40008a750016002408483da8017000c03e80331375000e001800180260024003810901760cec146800101d21cbc45640038006005422f80090212004c05a8007001e22ec07480250afa002a007c0090212) (q (ReplayFast.packedGroup 2 0x47c0014005801204240038005024e003431c8002800b000c00480fd00fa001c002800b0ede00b40078a9f15361b4c548400f81fa001c004810900fa0014005876f018213fc08c802d0006000404e888d0fee209c46182551282093c00780111426016c50e40118002009c3698a8b14d22254523400f8006) (ReplayFast.packedGroup 1 0x10066000c00289bf000e003433d89c715ea221c3c982551282093c4d889b9011626d2003c003000a00cc0294005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37039 : (runProg 6 (evenMask 217) (s37039,get4 s37039 0) p37039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z5180,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u98 98),Z6154,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2778,(R Z7085 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R Z164 u8 8),Z3876,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1346 92),(R (R Z5276 u15 15) u79 79),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨(R u106 Z2984 106),Z7371,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4244 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1496 93),Z5500,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6656,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u92 Z3091 92),Z7614,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4580,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z5964,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6840 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,(R Z7811 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z5209 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6218,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u39 Z2801 39),(R Z7131 u98 98),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z247,Z4128,Z247,Z247⟩,⟨(R u92 Z1388 92),Z5313,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u106 Z2269 106),(R Z6554 u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3011,(R Z7522 u98 98),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z515 12),Z4292,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1530 93),Z5578,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6684,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7743 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z931,Z4691,Z931,Z931⟩,⟨Z1830,Z6010,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6859,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3366,Z7844,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R (R Z5230 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6292 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7180,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4194 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u92 Z1446 92),Z5367,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z7543,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z580 12),Z4352,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6743,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3232 u64 64),Z7771,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z981,(R (R Z5067 u15 15) u79 79),Z981,Z981⟩,⟨Z1854,Z6052,Z1854,Z1854⟩,⟨Z2668,Z6887,Z2668,Z2668⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R Z6398 u64 64),Z2197,Z2197⟩,⟨Z2947,Z7285,Z2947,Z2947⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4215 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1475 29),Z5443,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7591 u98 98),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4452,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5780,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3294,(R Z7790 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u92 Z1017 92),Z5112,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1906 109),(R Z6100 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7010,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1107 24),(R (R Z5194 u15 15) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1983 39),Z6178,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2782 u120 120),Z7089,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3880,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1350,(R (R Z5283 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2239,(R Z6446 u64 64),Z2239,Z2239⟩,⟨(R u106 Z2989 106),Z7379,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4250 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1501 29),Z5508,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6664,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3095,Z7625,Z3095,Z3095⟩⟩,⟨⟨Z905,Z4600,Z905,Z905⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨Z2575,(R Z6845 u98 98),Z2575,Z2575⟩,⟨Z3328,(R Z7822 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R u24 Z1155 24),(R (R Z5213 u15 15) u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2042 56),Z6242,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2828,Z7139,Z2828,Z2828⟩⟩,⟨⟨Z265,Z4140,Z265,Z265⟩,⟨(R u92 Z1395 92),Z5322,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2274,(R Z6562 u98 98),Z2274,Z2274⟩,⟨Z3018,(R (R Z7530 u64 64) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),Z4310,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1534 93),Z5585,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,⟨(R Z3181 u64 64),(R (R Z7747 u64 64) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨Z1834,Z6018,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6863,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3382,(R Z7851 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5235 u15 15) u79 79),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u106 Z2166 106),Z6366,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7248 u98 98),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z292,(R (R Z4199 u15 15) u79 79),Z292,Z292⟩,⟨(R u92 Z1454 92),Z5379,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z7547,Z3043,Z3043⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4368,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5701,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6754 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,(R Z7775 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z988,(R (R Z5072 u15 15) u79 79),Z988,Z988⟩,⟨Z1864,Z6070,Z1864,Z1864⟩,⟨(R Z2675 u120 120),Z6951,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,(R (R Z5257 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2205,Z6414,Z2205,Z2205⟩,⟨Z2961,Z7324,Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4219 u15 15) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1484 93),Z5455,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6624,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7597,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4516,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1736 u42 42),Z5809,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩,⟨Z3303,(R Z7796 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R u92 Z1024 92),Z5122,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1936,Z6118,Z1936,Z1936⟩,⟨Z2734,Z7017,Z2734,Z2734⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R Z5198 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u39 Z1996 39),Z6198,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2786 u120 120),Z7093,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R (R Z5301 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2247,(R Z6538 u98 98),Z2247,Z2247⟩,⟨Z2994,Z7390,Z2994,Z2994⟩⟩,⟨⟨(R u106 Z492 106),Z4256,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z6672 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3099,(R Z7734 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z920,Z4616,Z920,Z920⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6849,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z5220 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u72 Z2069 72),Z6262,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7151 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4156,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1402,Z5330,Z1402,Z1402⟩,⟨Z2285,(R (R Z6568 u64 64) u98 98),Z2285,Z2285⟩,⟨Z3024,Z7534,Z3024,Z3024⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4320,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),Z5608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2477 80),(R Z6708 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3198,(R (R Z7753 u64 64) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z960,(R (R Z5057 u15 15) u79 79),Z960,Z960⟩,⟨Z1838,(R Z6026 u64 64),Z1838,Z1838⟩,⟨Z2628,Z6869,Z2628,Z2628⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5241 u15 15) u79 79),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u106 Z2178 106),Z6374,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4204 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5388,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3048,(R Z7556 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 Z1645 92),Z5720,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2509 113),Z6760,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3254,Z7780,Z3254,Z3254⟩⟩,⟨⟨Z993,Z5082,Z993,Z993⟩,⟨(R Z1868 u98 98),Z6082,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2679 u120 120),(R Z6994 u98 98),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1328 u28 28),(R (R Z5263 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R Z2972 u42 42),(R Z7353 u98 98),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4232 u15 15) u79 79),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1488 93),Z5463,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6632,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3083,Z7601,Z3083,Z3083⟩⟩,⟨⟨(R u80 Z819 80),Z4534,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u39 Z1782 39),Z5854,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2527 49),Z6809,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3313,Z7801,Z3313,Z3313⟩⟩,⟨⟨Z1031,Z5142,Z1031,Z1031⟩,⟨Z1945,Z6134,Z1945,Z1945⟩,⟨(R u56 Z2748 56),Z7029,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R (R Z5205 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2003 39),Z6206,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7106 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3963,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1382 u28 28),(R (R Z5306 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6546 u98 98),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3005,Z7493,Z3005,Z3005⟩⟩,⟨⟨(R u106 Z504 106),Z4266,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1509 29),Z5572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),Z6680,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7739 u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z926,Z4682,Z926,Z926⟩,⟨Z1826,Z6002,Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R Z6855 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R Z5224 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨(R u56 Z2841 56),Z7165,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z283,Z4188,Z283,Z283⟩,⟨(R u92 Z1440 92),Z5339,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2303 45),Z6576,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3030,Z7539,Z3030,Z3030⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4332,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5640,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2481 80),(R Z6730 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3207,(R (R Z7762 u64 64) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z971,(R (R Z5061 u15 15) u79 79),Z971,Z971⟩,⟨Z1850,Z6034,Z1850,Z1850⟩,⟨Z2648,Z6876,Z2648,Z2648⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3801,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z5246 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6384,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u113 Z2934 113),(R Z7271 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4209 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R Z7563 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z693 u16 16),Z4414,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5741,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6771,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,Z7785,Z3261,Z3261⟩⟩,⟨⟨(R u24 Z1001 24),Z5093,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6090,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2705,Z7003,Z2705,Z2705⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u92 Z1336 92),(R (R Z5268 u15 15) u79 79),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨(R u106 Z2978 106),Z7362,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4236 u15 15) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1492 93),Z5478,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6646,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u92 Z3087 92),Z7608,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5954,Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6814,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z7806,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1070 93),Z5159,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,Z6142,Z1960,Z1960⟩,⟨Z2768,Z7055,Z2768,Z2768⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨Z1974,Z6156,Z1974,Z1974⟩,⟨Z2779,Z7086,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z173 72),Z3877,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 Z1347 92),(R (R Z5279 u15 15) u79 79),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨Z2985,Z7372,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4246 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6658,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3092,Z7615,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4584,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6841 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R Z7814 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2035 39),Z6220,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2803 39),(R (R Z7136 u64 64) u98 98),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z255,Z4132,Z255,Z255⟩,⟨(R u92 Z1391 92),Z5317,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u106 Z2270 106),(R Z6556 u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3015,(R Z7523 u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z516 12),Z4294,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1531 93),Z5579,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),(R Z6688 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3158,(R Z7744 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨Z1831,Z6012,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6860,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3372,(R Z7845 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R (R Z5232 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7187 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4195 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 Z1448 92),Z5368,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2315 109),Z6586,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z7544,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4358,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),Z5666,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),(R Z6747 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3233 u64 64),Z7772,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z984,(R (R Z5068 u15 15) u79 79),Z984,Z984⟩,⟨Z1861,(R Z6062 u98 98),Z1861,Z1861⟩,⟨Z2669,(R Z6900 u64 64),Z2669,Z2669⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z6400 u64 64),Z2198,Z2198⟩,⟨Z2950,Z7312,Z2950,Z2950⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4216 u15 15) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1476 29),Z5445,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6618,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7592 u98 98),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4468,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5787,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3296,Z7791,Z3296,Z3296⟩⟩,⟨⟨Z1018,Z5113,Z1018,Z1018⟩,⟨(R u109 Z1917 109),Z6102,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z7011,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1108 24),(R (R Z5195 u15 15) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1984 39),Z6182,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2783 u120 120),Z7090,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1353,(R (R Z5284 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2240,(R Z6448 u64 64),Z2240,Z2240⟩,⟨Z2990,(R Z7382 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4251 u15 15) u79 79),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1502 29),Z5519,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6666,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u92 Z3096 92),(R Z7626 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z906,Z4602,Z906,Z906⟩,⟨Z1819,Z5980,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R Z6846 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,Z7824,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1158 24),(R (R Z5216 u15 15) u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2044 56),(R Z6254 u98 98),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2831,Z7145,Z2831,Z2831⟩⟩,⟨⟨Z266,Z4146,Z266,Z266⟩,⟨(R u92 Z1396 92),Z5325,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u106 Z2279 106),(R Z6564 u98 98),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3020,Z7531,Z3020,Z3020⟩⟩,⟨⟨Z528,Z4314,Z528,Z528⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2473,Z6696,Z2473,Z2473⟩,⟨(R Z3182 u64 64),(R Z7748 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨Z1835,Z6020,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6864,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3384⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3771,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 Z1206 24),(R (R Z5236 u15 15) u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2172 106),Z6368,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7249 u98 98),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z293,(R (R Z4200 u15 15) u79 79),Z293,Z293⟩,⟨(R u92 Z1457 92),Z5380,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,Z7548,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4378,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5712,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2506 113),Z6755,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3243,Z7776,Z3243,Z3243⟩⟩,⟨⟨Z989,Z5074,Z989,Z989⟩,⟨(R Z1865 u98 98),Z6074,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2676 u120 120),Z6952,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5258 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨(R Z2969 u42 42),Z7327,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4220 u15 15) u79 79),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6626 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3079,Z7598,Z3079,Z3079⟩⟩,⟨⟨Z722,Z4520,Z722,Z722⟩,⟨(R Z1737 u42 42),Z5810,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3306,Z7797,Z3306,Z3306⟩⟩,⟨⟨Z1025,Z5125,Z1025,Z1025⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨(R u56 Z2736 56),(R Z7021 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5199 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u39 Z1998 39),Z6200,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,(R Z7094 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1377,(R (R Z5302 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2248,(R Z6540 u98 98),Z2248,Z2248⟩,⟨Z2999,(R Z7391 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z495 106),Z4258,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1506 29),Z5548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6674,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3105,(R Z7735 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z921,Z4619,Z921,Z921⟩,⟨Z1823,Z5996,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3339,Z7828,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1186,(R (R Z5221 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u72 Z2071 72),Z6266,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7152,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4168,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1404,Z5331,Z1404,Z1404⟩,⟨(R Z2293 u76 76),Z6570,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3025,Z7535,Z3025,Z3025⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4323,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),Z5619,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,(R Z6712 u64 64),Z2478,Z2478⟩,⟨Z3199,(R Z7755 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z962,(R (R Z5058 u15 15) u79 79),Z962,Z962⟩,⟨Z1839,(R Z6028 u64 64),Z1839,Z1839⟩,⟨(R u56 Z2645 56),(R Z6873 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5242 u15 15) u79 79),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6378,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u113 Z2921 113),Z7265,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4206 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5410,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 Z2323 109),Z6602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3049,Z7558,Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4388,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5723,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2510 113),(R Z6763 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3258,(R Z7781 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u24 Z995 24),Z5083,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1869,Z6084,Z1869,Z1869⟩,⟨(R Z2680 u120 120),(R (R Z7000 u64 64) u98 98),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1330 u28 28),(R (R Z5265 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2219,Z6424,Z2219,Z2219⟩,⟨Z2973,(R Z7354 u98 98),Z2973,Z2973⟩⟩,⟨⟨Z406,(R (R Z4233 u15 15) u79 79),Z406,Z406⟩,⟨(R u93 Z1489 93),Z5464,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6634,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3084,(R Z7604 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4536,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u39 Z1783 39),Z5856,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2528 49),Z6810,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3314 u120 120),(R Z7802 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u92 Z1035 92),Z5143,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1946,Z6136,Z1946,Z1946⟩,⟨(R u56 Z2749 56),(R Z7030 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R Z5206 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7128 u98 98),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4122 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1383 u28 28),(R (R Z5310 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6548 u98 98),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3006,Z7494,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z505 106),Z4274,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1510 29),Z5574,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6681,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7740 u64 64) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,Z4684,Z927,Z927⟩,⟨Z1827,Z6004,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6856,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),(R (R Z5225 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6278,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u56 Z2843 56),(R Z7166 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4190 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 Z1441 92),Z5343,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2305 45),Z6578,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3031,Z7540,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z567 12),Z4334,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),Z5641,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2482,Z6734,Z2482,Z2482⟩,⟨Z3208,(R (R Z7765 u64 64) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z972,(R (R Z5062 u15 15) u79 79),Z972,Z972⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨Z2652,(R Z6877 u64 64),Z2652,Z2652⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R Z5247 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6386,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u113 Z2939 113),Z7273,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4210 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1471 29),Z5437,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6610,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,(R Z7588 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z694 u16 16),Z4432,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,(R Z7786 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1002 24),Z5099,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1879 45),Z6092,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),Z7004,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3873,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1341,(R (R Z5272 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,⟨Z2979,Z7364,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4241 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z5479,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),(R Z6650 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u92 Z3088 92),(R Z7611 u64 64),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1801,Z5958,Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z7807 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1076 93),Z5160,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1966,Z6146,Z1966,Z1966⟩,⟨Z2769,Z7064,Z2769,Z2769⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1096 24),Z5191,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1975 u98 98),Z6162,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,Z7087,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z174 72),Z3878,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1348 92),(R (R Z5280 u15 15) u79 79),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨(R u106 Z2986 106),Z7374,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z455,(R (R Z4247 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1498 93),Z5506,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6660,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u92 Z3093 92),(R Z7617 u64 64),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z883,Z4586,Z883,Z883⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z6842 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,(R Z7816 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5211 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6226,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u39 Z2804 39),Z7137,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z256,Z4134,Z256,Z256⟩,⟨(R u92 Z1392 92),Z5318,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u106 Z2271 106),(R Z6558 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3016,(R Z7524 u98 98),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z520 12),Z4296,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1532 93),Z5580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2470 80),Z6690,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3179 u64 64),(R Z7745 u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨Z1832,Z6014,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6861,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3373,Z7846,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R Z5233 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z6352,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2852 56),Z7207,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z290,(R (R Z4196 u15 15) u79 79),Z290,Z290⟩,⟨(R u92 Z1450 92),Z5373,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2316 109),Z6588,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R Z7545 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4362,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1594 93),Z5670,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6750,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),Z7773,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z985,(R (R Z5070 u15 15) u79 79),Z985,Z985⟩,⟨Z1862,Z6066,Z1862,Z1862⟩,⟨Z2670,(R Z6931 u64 64),Z2670,Z2670⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R Z6410 u98 98),Z2199,Z2199⟩,⟨Z2957,(R Z7319 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4217 u15 15) u79 79),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1477 29),Z5452,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3076 u28 28),(R Z7593 u98 98),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u80 Z710 80),Z4490,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1734 u42 42),Z5788,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3297,Z7792,Z3297,Z3297⟩⟩,⟨⟨Z1019,Z5118,Z1019,Z1019⟩,⟨(R Z1920 u103 103),Z6106,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z7014,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1111 24),(R (R Z5196 u15 15) u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1987 39),(R Z6194 u98 98),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2784 u120 120),Z7091,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3882,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1358,(R (R Z5298 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2241,(R Z6534 u98 98),Z2241,Z2241⟩,⟨(R u106 Z2991 106),(R Z7387 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4252 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1503 29),Z5526,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6668,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u92 Z3097 92),(R Z7629 u64 64),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z907,Z4604,Z907,Z907⟩,⟨Z1820,(R Z5990 u98 98),Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R (R Z6847 u64 64) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,Z7825,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R (R Z5217 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u56 Z2047 56),(R Z6256 u98 98),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7146,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z267,Z4148,Z267,Z267⟩,⟨Z1400,Z5328,Z1400,Z1400⟩,⟨(R u106 Z2280 106),(R (R Z6566 u64 64) u98 98),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3022,Z7532,Z3022,Z3022⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨(R u93 Z1536 93),Z5602,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2474 80),(R Z6700 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3183,(R Z7749 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z957,Z4727,Z957,Z957⟩,⟨Z1836,Z6022,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6867,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5237 u15 15) u79 79),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u106 Z2174 106),Z6370,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7251 u98 98),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4202 u15 15) u79 79),Z298,Z298⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5381,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3046,(R Z7551 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u92 Z1639 92),Z5714,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2507 113),Z6756,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3245,Z7777,Z3245,Z3245⟩⟩,⟨⟨(R u24 Z990 24),Z5078,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1866 u98 98),Z6078,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2677 u120 120),(R Z6958 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1325,(R (R Z5259 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R Z2970 u42 42),Z7328,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4230 u15 15) u79 79),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6628 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,Z7599,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4530,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1765,Z5815,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3311 u120 120),Z7798,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u92 Z1029 92),Z5138,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1940,(R Z6130 u98 98),Z1940,Z1940⟩,⟨(R u56 Z2737 56),(R Z7026 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5202 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u39 Z1999 39),Z6202,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7099,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z218,Z3886,Z218,Z218⟩,⟨Z1380,(R (R Z5304 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R Z6542 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3002,(R Z7394 u64 64),Z3002,Z3002⟩⟩,⟨⟨Z502,Z4260,Z502,Z502⟩,⟨(R u29 Z1507 29),Z5550,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7736 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z922,Z4620,Z922,Z922⟩,⟨Z1824,Z5998,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3341,(R Z7829 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1187,(R (R Z5222 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u72 Z2074 72),Z6270,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7157 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4180,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1406,Z5335,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3026,Z7536,Z3026,Z3026⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4326,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z5620,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2479 80),(R Z6721 u98 98),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3205,(R (R Z7758 u64 64) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z967,(R (R Z5059 u15 15) u79 79),Z967,Z967⟩,⟨Z1844,Z6030,Z1844,Z1844⟩,⟨(R u56 Z2646 56),Z6874,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5244 u15 15) u79 79),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6380,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u113 Z2927 113),Z7266,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4207 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5426,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 Z2324 109),Z6604,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3050,Z7559,Z3050,Z3050⟩⟩,⟨⟨Z671,Z4402,Z671,Z671⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R u113 Z2511 113),Z6766,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3259,Z7782,Z3259,Z3259⟩⟩,⟨⟨(R u24 Z996 24),Z5089,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1870 u98 98),Z6086,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2681,Z7001,Z2681,Z2681⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1333 u28 28),(R (R Z5266 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2220,Z6426,Z2220,Z2220⟩,⟨(R u106 Z2975 106),(R Z7356 u98 98),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4234 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5467,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6638,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u92 Z3085 92),Z7605,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4542,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1789,Z5867,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6811,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3315 u120 120),Z7803,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z1038 u88 88),Z5148,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z6138,Z1948,Z1948⟩,⟨(R u56 Z2750 56),(R Z7033 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R Z5207 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2031 39),Z6212,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2796 56),(R Z7129 u98 98),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4123 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1384 u28 28),(R (R Z5311 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6550 u98 98),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3007,Z7496,Z3007,Z3007⟩⟩,⟨⟨(R Z506 u76 76),Z4276,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1527 93),Z5575,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6682,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7741 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z928,Z4686,Z928,Z928⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R Z7836 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),(R (R Z5226 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6280,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7169 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4191 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u92 Z1443 92),Z5346,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2312 45),Z6580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3032,Z7541,Z3032,Z3032⟩⟩,⟨⟨(R u12 Z569 12),Z4336,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1581 93),Z5642,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z6738 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,Z7769,Z3209,Z3209⟩⟩,⟨⟨Z979,(R (R Z5063 u15 15) u79 79),Z979,Z979⟩,⟨Z1852,Z6048,Z1852,Z1852⟩,⟨Z2662,Z6878,Z2662,Z2662⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3827,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6390,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2942,(R Z7277 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4211 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1472 29),Z5438,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,Z6612,Z2329,Z2329⟩,⟨Z3060,(R Z7589 u98 98),Z3060,Z3060⟩⟩,⟨⟨(R Z695 u16 16),Z4436,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6778 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3291,Z7787,Z3291,Z3291⟩⟩,⟨⟨Z1005,Z5102,Z1005,Z1005⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6094,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2713 113),(R Z7008 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3874,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u92 Z1344 92),(R (R Z5274 u15 15) u79 79),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2225,Z6434,Z2225,Z2225⟩,⟨(R u106 Z2982 106),(R Z7369 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),Z5480,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R Z6652 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3089,Z7612,Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,Z5960,Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1077 93),Z5162,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u98 98),Z6148,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2770,(R Z7067 u64 64),Z2770,Z2770⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1106 24),(R (R Z5193 u15 15) u79 79),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1976 u98 98),(R Z6168 u64 64),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2781 u120 120),Z7088,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z179 72),Z3879,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 Z1349 92),(R (R Z5282 u15 15) u79 79),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2238,Z6444,Z2238,Z2238⟩,⟨(R u106 Z2988 106),(R Z7376 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z459,(R (R Z4248 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1499 93),Z5507,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6662,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u92 Z3094 92),(R Z7622 u64 64),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z894,Z4587,Z894,Z894⟩,⟨(R Z1817 u103 103),Z5974,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6843 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3327,Z7819,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1154 24),(R (R Z5212 u15 15) u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6238,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u39 Z2807 39),Z7138,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z257,Z4136,Z257,Z257⟩,⟨(R u92 Z1394 92),Z5321,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2273,(R Z6560 u98 98),Z2273,Z2273⟩,⟨Z3017,(R Z7525 u98 98),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z521 12),Z4306,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1533 93),Z5584,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2471 80),Z6692,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3180 u64 64),(R Z7746 u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,Z4708,Z934,Z934⟩,⟨Z1833,Z6016,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6862 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3375,(R Z7848 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1203 24),(R (R Z5234 u15 15) u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2165 106),(R Z6362 u98 98),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7222,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z291,(R (R Z4198 u15 15) u79 79),Z291,Z291⟩,⟨(R u92 Z1452 92),Z5376,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2317 109),Z6590,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,Z7546,Z3042,Z3042⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4364,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨(R u49 Z2498 49),Z6751,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3235 u64 64),Z7774,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z986,(R (R Z5071 u15 15) u79 79),Z986,Z986⟩,⟨Z1863,Z6068,Z1863,Z1863⟩,⟨Z2674,Z6950,Z2674,Z2674⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,(R Z6412 u98 98),Z2203,Z2203⟩,⟨Z2959,Z7323,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4218 u15 15) u79 79),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1483 29),Z5454,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z6622,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7596 u64 64) u98 98),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4502,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1735,Z5804,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3302,(R Z7793 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u92 Z1023 92),Z5121,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨Z2731,(R Z7015 u64 64),Z2731,Z2731⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5197 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u39 Z1995 39),(R Z6196 u98 98),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2785,Z7092,Z2785,Z2785⟩⟩,⟨⟨(R Z191 u76 76),Z3883,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1360,(R (R Z5300 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2242,(R Z6536 u98 98),Z2242,Z2242⟩,⟨(R u106 Z2992 106),Z7389,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z491,Z4254,Z491,Z491⟩,⟨(R u29 Z1504 29),Z5531,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),(R Z6670 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u92 Z3098 92),(R Z7733 u98 98),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨Z1821,(R Z5992 u98 98),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6848,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R Z7826 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,(R (R Z5219 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2067,Z6258,Z2067,Z2067⟩,⟨(R Z2835 u120 120),Z7148,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z268 u8 8),Z4152,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1401,Z5329,Z1401,Z1401⟩,⟨(R u106 Z2282 106),(R (R Z6567 u64 64) u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3023,Z7533,Z3023,Z3023⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u80 Z2476 80),(R Z6706 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3195,(R Z7750 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z959,Z4732,Z959,Z959⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6868 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5238 u15 15) u79 79),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u106 Z2175 106),Z6372,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2893,Z7257,Z2893,Z2893⟩⟩,⟨⟨Z300,(R (R Z4203 u15 15) u79 79),Z300,Z300⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5385,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3047,Z7553,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4384,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5719,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2508 113),Z6759,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3246,Z7778,Z3246,Z3246⟩⟩,⟨⟨Z992,Z5079,Z992,Z992⟩,⟨(R Z1867 u98 98),Z6080,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2678,(R Z6993 u98 98),Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R (R Z5262 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2214,Z6420,Z2214,Z2214⟩,⟨(R Z2971 u42 42),(R Z7331 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4231 u15 15) u79 79),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1487 93),Z5461,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6630,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u92 Z3082 92),Z7600,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4532,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u39 Z1770 39),Z5816,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2526 49),(R Z6808 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3312 u120 120),Z7799,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u92 Z1030 92),Z5139,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1943,(R Z6132 u98 98),Z1943,Z1943⟩,⟨Z2743,Z7028,Z2743,Z2743⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5203 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u39 Z2001 39),Z6204,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2791 56),Z7103,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3938,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),(R (R Z5305 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2251 12),(R Z6544 u98 98),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3003,(R Z7397 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u106 Z503 106),Z4262,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1508 29),Z5557,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z6678,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7738 u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z923,Z4676,Z923,Z923⟩,⟨Z1825,Z6000,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6853,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3351,(R Z7832 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1192,(R (R Z5223 u15 15) u79 79),Z1192,Z1192⟩,⟨(R (R Z2077 u103 103) u120 120),Z6272,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2839 u103 103),(R Z7162 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4184,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1412,Z5337,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6574,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3029,(R Z7538 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z562 u76 76),Z4328,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),Z5622,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2480 80),Z6723,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3206,(R Z7761 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z968,(R (R Z5060 u15 15) u79 79),Z968,Z968⟩,⟨Z1849,Z6032,Z1849,Z1849⟩,⟨(R u56 Z2647 56),Z6875,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5245 u15 15) u79 79),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u106 Z2185 106),Z6382,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2933 113),Z7267,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4208 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5433,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,(R Z7560 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z692 u16 16),Z4404,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6770,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z7783,Z3260,Z3260⟩⟩,⟨⟨Z999,Z5092,Z999,Z999⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z7002,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u92 Z1335 92),(R (R Z5267 u15 15) u79 79),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2222,Z6428,Z2222,Z2222⟩,⟨Z2976,(R (R Z7361 u64 64) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4235 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z5476,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6640,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3086,Z7606,Z3086,Z3086⟩⟩,⟨⟨Z830,Z4546,Z830,Z830⟩,⟨Z1799,(R Z5950 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3316 u120 120),Z7804,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u29 Z1057 29),Z5156,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1953,Z6140,Z1953,Z1953⟩,⟨Z2754,Z7054,Z2754,Z2754⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2032 39),Z6214,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7130 u98 98),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z244,(R (R Z4124 u15 15) u79 79),Z244,Z244⟩,⟨(R Z1385 u28 28),(R (R Z5312 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2262 12),(R Z6552 u98 98),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3009,(R Z7500 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4280,Z512,Z512⟩,⟨(R u93 Z1528 93),Z5576,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6683,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7742 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z930,Z4688,Z930,Z930⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z6858,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R Z7839 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),(R (R Z5229 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6290 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u56 Z2846 56),(R Z7172 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4192 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u92 Z1444 92),Z5347,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2313 109),Z6582,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z7542,Z3034,Z3034⟩⟩,⟨⟨(R u12 Z574 12),Z4350,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1583 93),Z5644,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6740,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,Z7770,Z3211,Z3211⟩⟩,⟨⟨Z980,(R (R Z5064 u15 15) u79 79),Z980,Z980⟩,⟨Z1853,Z6050,Z1853,Z1853⟩,⟨Z2664,(R Z6880 u64 64),Z2664,Z2664⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4212 u15 15) u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1473 29),Z5440,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6614,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3066,(R Z7590 u98 98),Z3066,Z3066⟩⟩,⟨⟨Z696,Z4446,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5776,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3293,Z7789,Z3293,Z3293⟩⟩,⟨⟨(R u24 Z1008 24),Z5109,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1905 109),Z6096,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7009,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3875,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u92 Z1345 92),(R (R Z5275 u15 15) u79 79),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2234,Z6436,Z2234,Z2234⟩,⟨Z2983,Z7370,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4243 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),Z5496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,⟨Z3090,Z7613,Z3090,Z3090⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4578,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),Z5962,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6839 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3320,Z7810,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1082 93),Z5163,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u98 98),Z6150,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2777,Z7082,Z2777,Z2777⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37039 ok37039)
