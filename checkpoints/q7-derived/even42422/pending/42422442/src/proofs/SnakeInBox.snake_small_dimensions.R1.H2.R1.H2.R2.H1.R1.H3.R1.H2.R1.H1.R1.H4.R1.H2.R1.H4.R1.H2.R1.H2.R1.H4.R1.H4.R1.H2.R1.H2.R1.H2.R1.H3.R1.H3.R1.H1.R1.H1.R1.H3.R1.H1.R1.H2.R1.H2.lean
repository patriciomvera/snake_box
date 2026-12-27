import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s10987 : Store4 := (node (node (node (node (node (lf 155655) (lf 12027736550504451858438) (lf 3211591) (lf 1062963868517204048)) (node (lf 774704907479523460) (lf 14430134419) (lf 1736788) (lf 774704907479523460)) (node (lf 253979) (lf 17114587295) (lf 882795697320525860) (lf 253979)) (node (lf 8781505959783715651726) (lf 17114718439) (lf 114360215797796) (lf 8781505959783715651726))) (node (node (lf 13221568645) (lf 48933166948361) (lf 3211625) (lf 13221568645)) (node (lf 10671480967) (lf 65426780905495) (lf 882790748243132424) (lf 10671480967)) (node (lf 11611185285) (lf 7315726437) (lf 1130533261996294212) (lf 11611185285)) (node (lf 103366039732372) (lf 16577781975) (lf 108864805060676) (lf 103366039732372))) (node (node (lf 13355786375) (lf 936859236700815496) (lf 3383707) (lf 13355786375)) (node (lf 7674638247921714299016) (lf 1810635) (lf 1130512367516958732) (lf 7674638247921714299016)) (node (lf 401445) (lf 7449927751) (lf 90169080578056) (lf 401445)) (node (lf 1466523) (lf 9445881521099734106334) (lf 15570108504) (lf 1466523))) (node (node (lf 7453250302387237781643) (lf 1071978771065159822) (lf 94568603549726) (lf 7453250302387237781643)) (node (lf 1237015) (lf 123160135106716) (lf 16845766704) (lf 1237015)) (node (lf 130303739076749) (lf 128108541542600) (lf 1044909887320686600) (lf 130303739076749)) (node (lf 12819226783) (lf 3277077) (lf 9002803832771928522790) (lf 12819226783)))) (node (node (node (lf 1204357) (lf 1035945575462789254) (lf 3342663) (lf 1204357)) (node (lf 87420906365067) (lf 48933972254741) (lf 1835104) (lf 87420906365067)) (node (lf 1269899) (lf 193520556818512) (lf 137999850078246) (lf 1269899)) (node (lf 3288719377) (lf 1144045712696983726) (lf 108862791794726) (lf 3288719377))) (node (node (lf 11074183301) (lf 57729796874249) (lf 3285391) (lf 11074183301)) (node (lf 9346855575561) (lf 1108007568553951430) (lf 85221278679048) (lf 9346855575561)) (node (lf 11678310534) (lf 15906709733) (lf 138001997561926) (lf 11678310534)) (node (lf 1098981675118133396) (lf 17248985321) (lf 134153572876356) (lf 1098981675118133396))) (node (node (lf 13355901063) (lf 7315529797) (lf 94567664025616) (lf 13355901063)) (node (lf 10134659219) (lf 1827019) (lf 1130512367651176462) (lf 10134659219)) (node (lf 860197) (lf 16577798375) (lf 135249057988616) (lf 860197)) (node (lf 9224227824150015983770) (lf 17249067233) (lf 2097240) (lf 9224227824150015983770))) (node (node (lf 3020038157) (lf 6510223433) (lf 95669054717996) (lf 3020038157)) (node (lf 10671546503) (lf 8523604055) (lf 16845946950) (lf 10671546503)) (node (lf 8707709976289488486540) (lf 893035) (lf 96766955749396) (lf 8707709976289488486540)) (node (lf 5704851525) (lf 3522845) (lf 8707800042780114944038) (lf 5704851525)))) (node (node (node (lf 872488965) (lf 57729259987013) (lf 3318163) (lf 872488965)) (node (lf 96216999387271) (lf 990909030104334484) (lf 698136016694919176) (lf 96216999387271)) (node (lf 990895282651873428) (lf 140752589668560) (lf 1130512369932877872) (lf 990895282651873428)) (node (lf 97318457409680) (lf 2007269) (lf 17181229094) (lf 97318457409680))) (node (node (lf 4764803079) (lf 128107132035271) (lf 3219847) (lf 4764803079)) (node (lf 44533509398543) (lf 1108007568553853078) (lf 1130533257969762312) (lf 44533509398543)) (node (lf 126455515504774) (lf 15906676933) (lf 1130537660177088582) (lf 126455515504774)) (node (lf 1548459) (lf 17181868264) (lf 13288276038) (lf 1548459))) (node (node (lf 9731907719) (lf 14027415751) (lf 139647641436176) (lf 9731907719)) (node (lf 1220755) (lf 2056403) (lf 1130531059751780372) (lf 1220755)) (node (lf 860169) (lf 16040911015) (lf 7231916385199915925512) (lf 860169)) (node (lf 1548461) (lf 3449251) (lf 135255903092846) (lf 1548461))) (node (node (lf 95118293049483) (lf 15101206729) (lf 139649520484396) (lf 95118293049483)) (node (lf 10134659209) (lf 1843423) (lf 16846225512) (lf 10134659209)) (node (lf 61026184060967) (lf 130307833233580) (lf 135249863294996) (lf 61026184060967)) (node (lf 116561655931012) (lf 3522847) (lf 8560226106682844512324) (lf 116561655931012)))) (node (node (node (lf 4630683653) (lf 48933703852101) (lf 3514795) (lf 4630683653)) (node (lf 96217938911371) (lf 1761367) (lf 16845438984) (lf 96217938911371)) (node (lf 855771350710796430) (lf 1925349) (lf 1130517868833275972) (lf 855771350710796430)) (node (lf 1990835) (lf 17114783987) (lf 11811881008) (lf 1990835))) (node (node (lf 4765048839) (lf 114912455598217) (lf 3473789) (lf 4765048839)) (node (lf 97316510998665) (lf 1549287205854937160) (lf 1130484879725854732) (lf 97316510998665)) (node (lf 3288653833) (lf 15369543845) (lf 1130533264412213352) (lf 3288653833)) (node (lf 1564843) (lf 25502318652) (lf 13959364688) (lf 1564843))) (node (node (lf 13490069641) (lf 16040648847) (lf 116558702215196) (lf 13490069641)) (node (lf 1220741) (lf 9224371956932425629850) (lf 11007123492) (lf 1220741)) (node (lf 11745452171) (lf 1908841) (lf 882780299661443080) (lf 11745452171)) (node (lf 1040447) (lf 3260681) (lf 882795692824231972) (lf 1040447))) (node (node (lf 95118293049477) (lf 123159329702032) (lf 139649654702126) (lf 95118293049477)) (node (lf 10067542152) (lf 17114587351) (lf 16510050422) (lf 10067542152)) (node (lf 131403519221927) (lf 1957999) (lf 135249997512726) (lf 131403519221927)) (node (lf 1630279) (lf 3178821) (lf 140750642413636) (lf 1630279))))) (node (node (node (node (lf 1161938600137375748) (lf 14430052551) (lf 3227975) (lf 140751447720016)) (node (lf 1171471) (lf 1089988771796639890) (lf 139652204838996) (lf 1171471)) (node (lf 1286299) (lf 1843297) (lf 1044925283906158628) (lf 1286299)) (node (lf 8781505959233624260750) (lf 140203773452463) (lf 127554355527716) (lf 8781505959233624260750))) (node (node (lf 10000375941) (lf 57729259970569) (lf 3309929) (lf 10000375941)) (node (lf 11745222791) (lf 103367511432038939215151126) (lf 1130511267736879112) (lf 11745222791)) (node (lf 15369347237) (lf 7852597349) (lf 1130534361507938372) (lf 15369347237)) (node (lf 134153036513444) (lf 1144050111280365782) (lf 114362363281476) (lf 134153036513444))) (node (node (lf 10134610055) (lf 1044949476249747592) (lf 3441023) (lf 10134610055)) (node (lf 936845489248256136) (lf 2056413) (lf 1044920335097200652) (lf 936845489248256136)) (node (lf 3288637449) (lf 7986798663) (lf 91268592222216) (lf 3288637449)) (node (lf 2056371) (lf 9445881521099733975230) (lf 15838576728) (lf 2056371))) (node (node (lf 1155085) (lf 1071978771065127054) (lf 1294366) (lf 1155085)) (node (lf 5838725143) (lf 6510338135) (lf 13154607172) (lf 5838725143)) (node (lf 6936768500368374268044) (lf 7449976939) (lf 135249326424076) (lf 6936768500368374268044)) (node (lf 17114325167) (lf 3375389) (lf 7674728331454972461094) (lf 17114325167)))) (node (node (node (lf 1138823) (lf 1646665) (lf 3424599) (lf 1138823)) (node (lf 96216999387275) (lf 64327403610133) (lf 2080894) (lf 96216999387275)) (node (lf 1279038238836817932) (lf 141302345474257) (lf 1044926383417786406) (lf 1279038238836817932)) (node (lf 3288702993) (lf 7986913395) (lf 114360350015526) (lf 3288702993))) (node (node (lf 13221666949) (lf 57730333745161) (lf 3482023) (lf 13221666949)) (node (lf 26939175854093) (lf 999917328870719638) (lf 137997836812296) (lf 26939175854093)) (node (lf 15436464295) (lf 16443580645) (lf 1130531063107223622) (lf 15436464295)) (node (lf 134153036398740) (lf 17181884660) (lf 135253084520516) (lf 134153036398740))) (node (node (lf 13356032135) (lf 5436383245) (lf 94567664025616) (lf 13356032135)) (node (lf 7748434236364146507923) (lf 2056415) (lf 1130531059349127182) (lf 7748434236364146507923)) (node (lf 401417) (lf 15638257863) (lf 6125057697579801018376) (lf 401417)) (node (lf 4094009373) (lf 17249059040) (lf 135255500439656) (lf 4094009373))) (node (node (lf 3020136461) (lf 5436416017) (lf 1409068) (lf 3020136461)) (node (lf 14429708439) (lf 6376054815) (lf 16846028880) (lf 14429708439)) (node (lf 8707709974640019669132) (lf 893029) (lf 107762072190996) (lf 8707709974640019669132)) (node (lf 11953940565910847266820) (lf 3359007) (lf 1153051258790969392) (lf 11953940565910847266820)))) (node (node (node (lf 1409359877) (lf 48933703852103) (lf 3375457) (lf 1409359877)) (node (lf 96217938927759) (lf 1098999269653364884) (lf 698139315229851656) (lf 96217938927759)) (node (lf 1302559) (lf 140752589652176) (lf 138000521166896) (lf 1302559)) (node (lf 11879694480) (lf 2007253) (lf 107763951239216) (lf 11879694480))) (node (node (lf 2617368583) (lf 114912455614601) (lf 3375485) (lf 2617368583)) (node (lf 10035389090457605750796) (lf 53332287348821) (lf 1071941932593037320) (lf 10035389090457605750796)) (node (lf 3288653861) (lf 15906676901) (lf 138002668650576) (lf 3288653861)) (node (lf 1548443) (lf 2089211) (lf 127556637229126) (lf 1548443))) (node (node (lf 13490004103) (lf 16040730823) (lf 109960827043856) (lf 13490004103)) (node (lf 14295408787) (lf 1728667) (lf 1130533258775068692) (lf 14295408787)) (node (lf 3154485291) (lf 16577781959) (lf 792708307113869320) (lf 3154485291)) (node (lf 1548445) (lf 3514795) (lf 17181818990) (lf 1548445))) (node (node (lf 86321394720901) (lf 14027399313) (lf 109962840309806) (lf 86321394720901)) (node (lf 10067542152) (lf 17114603743) (lf 15838961772) (lf 10067542152)) (node (lf 61026184060943) (lf 130307833233580) (lf 6494001592850987663380) (lf 61026184060943)) (node (lf 125357748953220) (lf 3457325) (lf 8707800059272789360708) (lf 125357748953220)))) (node (node (node (lf 9463472261) (lf 57729796874309) (lf 3539297) (lf 9463472261)) (node (lf 10671480971) (lf 65426915254343) (lf 747682759421771784) (lf 10671480971)) (node (lf 999886538786652302) (lf 1990887) (lf 138001863344196) (lf 999886538786652302)) (node (lf 12013838485) (lf 16577880279) (lf 127555160834096) (lf 12013838485))) (node (node (lf 9597689991) (lf 128106595131529) (lf 3506557) (lf 9597689991)) (node (lf 114908697043081) (lf 1549291054346960968) (lf 738675560435449868) (lf 114908697043081)) (node (lf 7046832167) (lf 7449944167) (lf 1130537662458789992) (lf 7046832167)) (node (lf 1564827) (lf 25502253116) (lf 127557308317776) (lf 1564827))) (node (node (lf 900799099506311300) (lf 1071978771065159878) (lf 117658213859356) (lf 900799099506311300)) (node (lf 1745045) (lf 15101305045) (lf 16845668388) (lf 1745045)) (node (lf 90673421238059478307651596) (lf 1621353597059760200) (lf 8560172030501967134728) (lf 90673421238059478307651596)) (node (lf 4228243487) (lf 3326217) (lf 8707745998485074772004) (lf 4228243487))) (node (node (lf 702640716170477700) (lf 5839167571) (lf 7896161322331974303790) (lf 702640716170477700)) (node (lf 1228936) (lf 14967038111) (lf 16846340214) (lf 1228936)) (node (lf 131403384938639) (lf 1648378493627318318) (lf 91270471270436) (lf 131403384938639)) (node (lf 1468229559387750471) (lf 3195205) (lf 8707800060372300988486) (lf 1468229559387750471))))) (node (node (node (node (lf 1106053) (lf 13490512007) (lf 3260743) (lf 1106053)) (node (lf 25840603766799) (lf 1744981) (lf 1753174) (lf 25840603766799)) (node (lf 1302683) (lf 1585320401457315920) (lf 1130511269750145062) (lf 1302683)) (node (lf 3288719405) (lf 16040911023) (lf 135250937036836) (lf 3288719405))) (node (node (lf 11074117765) (lf 57730333810761) (lf 3162479) (lf 11074117765)) (node (lf 11745353871) (lf 118211661586583) (lf 891797947497889800) (lf 11745353871)) (node (lf 125355869642884) (lf 7047258181) (lf 1130538759554515012) (lf 125355869642884)) (node (lf 134153036513428) (lf 17249001717) (lf 13154058308) (lf 134153036513428))) (node (node (lf 11208351879) (lf 1044949476249731208) (lf 3506559) (lf 11208351879)) (node (lf 936845489248239752) (lf 1810587) (lf 1130531059214909452) (lf 936845489248239752)) (node (lf 7046832165) (lf 6912794663) (lf 96766150443016) (lf 7046832165)) (node (lf 1400987) (lf 9445881521099197104318) (lf 16375513176) (lf 1400987))) (node (node (lf 24740957921293) (lf 1071978770662473870) (lf 139648580960286) (lf 24740957921293)) (node (lf 10671546515) (lf 8523620447) (lf 16845930564) (lf 10671546515)) (node (lf 8707709976289488486564) (lf 16040960235) (lf 135249460641806) (lf 8707709976289488486564)) (node (lf 17114325151) (lf 3391773) (lf 882796792335859750) (lf 17114325151)))) (node (node (node (lf 1204363) (lf 44535120453701) (lf 3211609) (lf 1204363)) (node (lf 9731956875) (lf 64327135043605) (lf 698134917183275016) (lf 9731956875)) (node (lf 1279055281468424204) (lf 123709958095056) (lf 1130531060959739942) (lf 1279055281468424204)) (node (lf 97318524526737) (lf 9224480056519836713138) (lf 127554489745446) (lf 97318524526737))) (node (node (lf 13221798021) (lf 128106595147973) (lf 3252619) (lf 13221798021)) (node (lf 26939175854089) (lf 1108007568553951382) (lf 1044920334828765192) (lf 26939175854089)) (node (lf 126455515504774) (lf 15638241477) (lf 1130533262130511942) (lf 126455515504774)) (node (lf 1564861) (lf 16510779624) (lf 17181474884) (lf 1564861))) (node (node (lf 1122313) (lf 7315529741) (lf 95667175669776) (lf 1122313)) (node (lf 1220629) (lf 1826971) (lf 1130500273425743892) (lf 1220629)) (node (lf 860209) (lf 15638257831) (lf 6494001586253917896712) (lf 860209)) (node (lf 499757) (lf 3260675) (lf 17181769832) (lf 499757))) (node (node (lf 86321394720907) (lf 6510223377) (lf 139649520484396) (lf 86321394720907)) (node (lf 14429642887) (lf 8523603999) (lf 2056280) (lf 14429642887)) (node (lf 8707709976289488437388) (lf 892973) (lf 9932832788) (lf 8707709976289488437388)) (node (lf 117111478853765) (lf 3473695) (lf 8707755023276515573828) (lf 117111478853765)))) (node (node (node (lf 4630585349) (lf 57730333745223) (lf 3408225) (lf 4630585349)) (node (lf 10671497359) (lf 1098995421161226388) (lf 1130485978969063432) (lf 10671497359)) (node (lf 10551960982613777399830) (lf 1594336947366314084) (lf 1130531061630828592) (lf 10551960982613777399830)) (node (lf 11879678096) (lf 2023543) (lf 108863462883376) (lf 11879678096))) (node (node (lf 4764852231) (lf 128106595147913) (lf 3391869) (lf 4764852231)) (node (lf 97316511015049) (lf 48934106603593) (lf 1130537656016338952) (lf 97316511015049)) (node (lf 319525) (lf 16443547845) (lf 1044949473161969744) (lf 319525)) (node (lf 2056381) (lf 2056435) (lf 135253218738246) (lf 2056381))) (node (node (lf 9731907717) (lf 14027382927) (lf 94568469331996) (lf 9731907717)) (node (lf 1286293) (lf 2056395) (lf 1130511268676403222) (lf 1286293)) (node (lf 11745468587) (lf 16577781927) (lf 9002803816279254106120) (lf 11745468587)) (node (lf 1564735) (lf 3547567) (lf 135256305746036) (lf 1564735))) (node (node (lf 95117487743109) (lf 15101206673) (lf 116559910174766) (lf 95117487743109)) (node (lf 10067542152) (lf 15101321375) (lf 16846258284) (lf 10067542152)) (node (lf 105015240155303) (lf 15906717868) (lf 108861718052886) (lf 105015240155303)) (node (lf 1026937276696404100) (lf 3350935) (lf 1044942872669519940) (lf 1026937276696404100)))) (node (node (node (lf 10000343173) (lf 44535120437257) (lf 3228003) (lf 10000343173)) (node (lf 11745222795) (lf 48934106488855) (lf 1130494775062216712) (lf 11745222795)) (node (lf 999903581552459926) (lf 1990891) (lf 1044942876092203076) (lf 999903581552459926)) (node (lf 16443138213) (lf 17114783975) (lf 135251742343216) (lf 16443138213))) (node (node (lf 10134560903) (lf 128107132035209) (lf 3539325) (lf 10134560903)) (node (lf 114910844559497) (lf 1827037) (lf 1130494775330652172) (lf 114910844559497)) (node (lf 319497) (lf 7047274567) (lf 1130538761970434152) (lf 319497)) (node (lf 2056383) (lf 1720444884563509310) (lf 135253889826896) (lf 2056383))) (node (node (lf 1006739467) (lf 999913480043151502) (lf 1277980) (lf 1006739467)) (node (lf 10537312389) (lf 15101304989) (lf 16845684774) (lf 10537312389)) (node (lf 97318390243469) (lf 15638257865) (lf 936823495189987336) (lf 97318390243469)) (node (lf 8523341871) (lf 3244303) (lf 7231916401692590342182) (lf 8523341871))) (node (node (lf 774704907479523466) (lf 14430150867) (lf 1638472) (lf 774704907479523466)) (node (lf 1212552) (lf 2089183) (lf 2097403) (lf 1212552)) (node (lf 7010555477762724118670) (lf 17114718443) (lf 96768029491236) (lf 7010555477762724118670)) (node (lf 1468220762355195910) (lf 3260741) (lf 1062958370959065158) (lf 1468220762355195910))))) (node (node (node (node (lf 1138821) (lf 118210990497927) (lf 3293511) (lf 1138821)) (node (lf 9961448974183116652550) (lf 64327403610181) (lf 139652339056726) (lf 9961448974183116652550)) (node (lf 1269907) (lf 193520556818520) (lf 1130512369261789222) (lf 1269907)) (node (lf 26941189365777) (lf 17114718383) (lf 96768163708966) (lf 26941189365777))) (node (node (lf 13221601413) (lf 48933703852041) (lf 3244399) (lf 13221601413)) (node (lf 6420178585566483398790) (lf 135804116066455) (lf 1130512367248523272) (lf 6420178585566483398790)) (node (lf 385063) (lf 7852564549) (lf 1130517868967493702) (lf 385063)) (node (lf 134152365310100) (lf 17249001705) (lf 127556503011396) (lf 134152365310100))) (node (node (lf 11208417415) (lf 1663115) (lf 85771570872336) (lf 11208417415)) (node (lf 1204243) (lf 1827027) (lf 140747891376140) (lf 1204243)) (node (lf 303113) (lf 16040927463) (lf 127552476479496) (lf 303113)) (node (lf 2056363) (lf 9408965512754617893054) (lf 16509747288) (lf 2056363))) (node (node (lf 1946296333) (lf 1712209) (lf 116558836432926) (lf 1946296333)) (node (lf 14429642899) (lf 6510338079) (lf 13288824902) (lf 14429642899)) (node (lf 8707655931444491223180) (lf 1941613) (lf 17181032462) (lf 8707655931444491223180)) (node (lf 1613893) (lf 3490077) (lf 8707745999584586399782) (lf 1613893)))) (node (node (node (lf 80273610948740) (lf 48933166964805) (lf 3277145) (lf 80273610948740)) (node (lf 87420906365063) (lf 1098999269653364932) (lf 1130480481410842632) (lf 87420906365063)) (node (lf 846763051944411276) (lf 140752589668572) (lf 1130511270421233712) (lf 846763051944411276)) (node (lf 11879694508) (lf 2007283) (lf 135251071254566) (lf 11879694508))) (node (node (lf 1006706695) (lf 110514274869385) (lf 3187075) (lf 1006706695)) (node (lf 44531361898505) (lf 1108003719927611542) (lf 1130531058946473992) (lf 44531361898505)) (node (lf 15436406918) (lf 15638241445) (lf 1130534361642156102) (lf 15436406918)) (node (lf 1548467) (lf 17181884648) (lf 114362497499206) (lf 1548467))) (node (node (lf 9740205138888510980100) (lf 7315431437) (lf 1179664) (lf 9740205138888510980100)) (node (lf 1243039678052057092) (lf 1728715) (lf 1130512368053829652) (lf 1243039678052057092)) (node (lf 7046832137) (lf 16040911047) (lf 7231871349203642138632) (lf 7046832137)) (node (lf 499741) (lf 3285391) (lf 135255768875116) (lf 499741))) (node (node (lf 95117487743115) (lf 53331750363153) (lf 116559775957036) (lf 95117487743115)) (node (lf 963857191810515078) (lf 15101321431) (lf 15570526312) (lf 963857191810515078)) (node (lf 1433647) (lf 15906717924) (lf 134150351650836) (lf 1433647)) (node (lf 125358554284229) (lf 3490079) (lf 936856480538820676) (lf 125358554284229)))) (node (node (node (lf 1409392645) (lf 48933166964745) (lf 3490145) (lf 1409392645)) (node (lf 11745239183) (lf 1098999269653250196) (lf 10402988040) (lf 11745239183)) (node (lf 10551960982613777399822) (lf 1892581) (lf 1130512371275055172) (lf 10551960982613777399822)) (node (lf 1466515) (lf 8523800663) (lf 114361021104176) (lf 1466515))) (node (node (lf 4764917767) (lf 128107132035269) (lf 3416479) (lf 4764917767)) (node (lf 114908697059465) (lf 53332287332425) (lf 1107970729612066824) (lf 114908697059465)) (node (lf 401447) (lf 16443547813) (lf 138004279394392) (lf 401447)) (node (lf 1564851) (lf 2056427) (lf 17181491270) (lf 1564851))) (node (node (lf 13490004101) (lf 16040730767) (lf 109961632350236) (lf 13490004101)) (node (lf 14295474325) (lf 1663131) (lf 1130531059885998102) (lf 14295474325)) (node (lf 11611234443) (lf 15503777959) (lf 7674728314962298044424) (lf 11611234443)) (node (lf 516127) (lf 3178761) (lf 17181884534) (lf 516127))) (node (node (lf 95118293082253) (lf 123709085524113) (lf 1425454) (lf 95118293082253)) (node (lf 1228948) (lf 1827031) (lf 16846274670) (lf 1228948)) (node (lf 97318524477583) (lf 15906668716) (lf 10067050518) (lf 97318524477583)) (node (lf 125358554259588) (lf 3547567) (lf 1062957271447437380) (lf 125358554259588)))) (node (node (node (lf 11074084997) (lf 57730333745221) (lf 3178857) (lf 11074084997)) (node (lf 96217938911367) (lf 65426915254295) (lf 1130500272620437512) (lf 96217938911367)) (node (lf 999903581552459918) (lf 133056612319460) (lf 1130531062973005892) (lf 999903581552459918)) (node (lf 16443023509) (lf 17114783959) (lf 17181311024) (lf 16443023509))) (node (node (lf 11208302727) (lf 1044949476249747652) (lf 3359103) (lf 11208302727)) (node (lf 936828446616682632) (lf 1810643) (lf 1130500272888872972) (lf 936828446616682632)) (node (lf 860199) (lf 7986864231) (lf 6493920521460625080328) (lf 860199)) (node (lf 1466539) (lf 1720444884026638398) (lf 17181573200) (lf 1466539))) (node (node (lf 9597722763) (lf 1071971074081079438) (lf 139648446742556) (lf 9597722763)) (node (lf 14295408773) (lf 14832803997) (lf 11812429872) (lf 14295408773)) (node (lf 130304007577765) (lf 15638241481) (lf 8560226073697495678984) (lf 130304007577765)) (node (lf 8523341855) (lf 3457297) (lf 792724799788285990) (lf 8523341855))) (node (node (lf 774704907278172292) (lf 16309215443) (lf 139651399532616) (lf 774704907278172292)) (node (lf 237595) (lf 1826975) (lf 747687708499165220) (lf 237595)) (node (lf 8781505959783715651750) (lf 140203773485231) (lf 108862657576996) (lf 8781505959783715651750)) (node (lf 1468229558448218118) (lf 3162439) (lf 1044949469739286608) (lf 1468229558448218118))))))
set_option maxRecDepth 524288 in
private def p10987 : Prog := (q (q (ReplayFast.packedGroup 6 0x21e0e084df092e021c05381710652109c0554171898612b429a81070212092c28e86130a05029e21b8683093604dc26f4087892e13bc27984df038207140d983290cfe058c341848d02e21a1425284b3038a06ec1b0820b010e1244053812f02fd05c62598109020e184c0e281bb069a0d2c1a484ff093605fc0148171092612dc25284a1059a0b1416984a905520a44144829b08f51a1611883608d07052c26f40a78212041413980a68cff0c640e044f383820d94279867f0d030ca41b8467f892e13ba279c1c106ca06cc0e2816309c70ccc1b7449789be053c24b40ab85ae0b3412d408780ba02ac04344c785ae0b341a3834b04b5070626f84f309fe052c24b81c10042093c27141c1891a007c00e84bb028a130c0e083a9098d07060d981c10351140e0a185028a170424082867e89ff041c084800e826704cc0a2813b09fd04ce28181330a1519fe05b80a6868705142614201853608041a1406b80d603fa243c2e305ca121a33ec2fb01d6046a33dc2fb01d6047233cc06508160c22164c2cf05920ab208fc11f060d19de1e983ef03be19b4080837901060992032c1cb00ca03fa33ac2e505ce1192339c1e3073e0be41e1467185ee039c156466b83a619aa0c3c39f0805054e16e8604822f054c0c381168cdf007402d466d83be0bb41df466b81aa043a18ec33302490c6e18d831c8cd30b740d5461181061842332c2f307920c3a331c2470cc501d603a86648ccf05540c68097070e078c0c0466580de003a331c08d00c1198619a81f28cbf09f4155465d84ea0c4232dc0db03490fb61cb83bc879b0bbc18740b385b60c3a034c069010a061c08080b3079a0fb232cc32f003e04920e6c2350399181e021860683d70a340f54131808a04c232bc025024910061968400885f0ce42174655804e07c2329c339005a07da217c02d03e910361968237081908b6196822d03e5004600880a907ff00bc21783ff009d194615e82ac8c9f0c5c092464d81ce032a325c03f07e9192619781248c8f0b1c1864645847a0d82321c0210472016a320c339024918fe0ae8124879f00dc14e8201879e10120bdc041046a016a0b9c0210476016a098c17b026100de01b8200810f00d42178173010d18f60fc825e86470c8c1ad432186420d6a15dc2bb07b918ee18183ca864f0c0421f41eb864e07aa31cc0210c6118de00d805a8c6b00fc02d4631865a07ca0bcc2c9061904b60bc812c839b01040e6461b85fe046a1a7c34f041110ae16382cf04b91076036800e88330bd421f441787920c42208c07d05e218ca1a8c17902630d4409843f785fe079421f400387c2000a0e6c34b0411056e03e82f10c35045e0e6815a821b0d1c1b041018202045a07fc0ff0219042e07f810a822b040408a43dd843e0f721f4c3f707d1101e20c841687bf104420343cd88560f7a18ac41d0629000e1e68002885f00d43184409842e102201cc039085d182e1a686168197041c065438d876a0e321e0c3b307810f0e1d983c2878b0ecc1e2410f8206043a08dc1050235046608281188773073c1dc42df808e0b7a201c2fd080506c602383f482ef01140bb404b8096182a0b6c0e5001d059e0b381b102d918ce160826087bb00641ee461f857a186e160825c886300fc16f442d85f2186a1aac35502550f7619283dc83ff0cf40ff409d813a003a100c29d0401109e1b2836e88070e1c30d426385ca187a12fc25f0592098a1b9c42d084d0a5e1448019019d0a56194836506e506be14a82bf052d021e04381af08050fee16782c905510f6e1fd843100720f6a206c02703e50aee1fd82890862103415d417782ee1852318c34103fd10260188342880308b41b043db880210ba158c3db009d005600a82b087eb0d3409743db87b60fd4204842e86870d0c14d82008c5f05e430a431d863a0e22158c327050e07aa157c2af058e0ac21eec28903d50d4e1a98041041106be21683dc835709d403e41a7835606bc0d3462d85ee080c154460d85b610e6177830c886f012c21b43f383c618321bbc37702a2051c2c143778a8e05242a0437585b60c3218cc37706320dd20adc0690c460db40ad843908560fca315c09b001d18a618b83190711189e15e82c104b50c4e16d81f686230c4c15e8310814b0784052462585ea0c32217c34503fd04b61a8803f02590ffe1ff842f07ad020621783fe80fb0bc4186400780fa001c04040b384da02ca311c1cd06da0eea08ec1050239188601581f08c3f0c241df861d87a6104a30dc1e3078d186619681ee8c2f0cbc1b04615869a04b2207c39307590f3e1e7840f05710f1e1d983c68c2700b40074429866207ba212c42f0849106e19c802d03e50186084806087e310a420743eb84aa094c0c043d587e20c241ea841a801b0034077411f823e0faa308c3790301183e209830888830ecc098835106aa0f1a16fc355025d047e220841281af0b7c06b40a585fe0414052811e8c1b0ecc17e83870789182e1ab813087c310a41f0443b88620fea21bc357025d102e151841487a30f442054111822210ea1f2c06306ce05540b442a3886e0f9213dc27b054507260aa81d1039118160e980d50c09182606d80fc8c0f0324007443f820a047a21ac43708690fbe22083ea87cf111420c83ee87a7110421f411187a60f9a06bc10301ae0442302c1030221) (q (ReplayFast.packedGroup 6 0xc0f38163016e0182001c01f0416016c0b881c7036a06f40e1800f018e088c0f38163016e021c1b8818102d204a405380030a2604dc284400384aa141c26084c90a2e133c0198289000509561078505026e143a0f3c20b02e2079a111c171041602f40f3c41b03ce088c294820d0a65088e10c820f0a4d079e28b85190426146a0b8c1e702e21392104c15f0a1d079e0f385350436087c111820b09560d5c2348533017a144c09d850883cf14d410f822303ce082c28e8209008212aa104c209003e12aa104c31704aa082424c8537838e0b540dd80610502003a29ac19d09e1132e0e382d5016e02ec26584c500c200cc0078087018e134400182890a6d0676197819c86af0edc1da8356891b0a6c0fd419d876e0ed4246415f876e057c0ce451d8a3a146c10d85328a3b087c1128518889b00fc226450b82ba0c72279c29d057112460ae849086bf0d7c23e83a7065a16b40f4832f09521202225c36d0895114e136826908a512862508264852b0b9414a407d84e201f21a1c34304bd126e05c84f289070bb433b41a18ab2086c2b0412181b204840d0400b8016001403f428181a20a021c6c14b07190cd62a8813d0bb9028e19a81f6810b0214051444985ee0aaa163c2c708910d5e1ab831e86870d0c10443c585be0aa2013c02703e10e6e18b8208852b0a5418440df88fe0adc24140d389360f12050c1d10142068c0d380df073502860e880a101360484083849301a5136611185ee8937052c26c416583a20484220816503410a06140849a80d701ac1f4843d0c4507be20d81ef0c420cd40d34027805a009a0b2c1d102c9126e0cb864c88f70c74148819f051d047e011849a810f007424d4007800e021a071c0e3023d11a6020844d803e016a08fc2e7023e04520b5c0d901a2041a013c1d1004e00ac0b5418b81d60aaa0c2c18508d2062c2264449859e09920c2c189030a112212cc0950cf9095e09a8580847f096412b823e825304a423d804701e5140e1c9865a859303841ca808306f20b2428141bf820e06fc007450385ee140c1a144a5857a18ca1f2c3ef07a60f921c4c317071112361a5831e82cf0cbc0b343ed869a12321ddc1cf054610d41dd43e583be12920ebc1d707d90eee07f83e507750e8e1a483a2804b009401181a0884f0dfc213450384ca080c13c4501834a00a40d144ff85da077c08a44f3803618d2099c1df02650dc61b8801f034112b606a84ad0cd513be197832b034d10ae10183e785ee10aa1b8c1a107ce04920cec33306e105f60c0804702f906060ce8180895b0f9c32b81a087cf068419b81a487370bfc25640d381a606920d4c3e303ba0fbc0d4438584f216fa0dfc0e90c3506761c2812f02f905960df819d02c9042e033810a8383073c0e0438d826e153a13fc1070c35043e13f839b071e0e3206ec1df05da0f9c336407983a2037403c810e89cf0f4c02e44df820e046226cc3c5029a12ba1e2c49f02a2145212dc20305ee096a0f9c2fd03e607141e242eb85d6077c02e80e307cd131e2638147027a15ea263c543026a1502261c4c3027e04f42a344c38b1a05442a1432785fe0474193843e897705242bd4351808e0d4225bc03f025d12ce12683ba885710ac155435586aa012c0948047055d12b60db8197020e10fa254c39301b6069a193c0e5020d0c060f28301064d081e0768207055d0f9e1f38114894b19b430881328223044407f41a985da06a20b6c0e902d9128601d805a8247048c1c881a6820f028431540a383b6040204ec0a30139027e08381970391026604f80988883048406c81a685c30b8416c43278882011419340998132003a24dc0d1001d0e360cc838c892f00a4092442d873e10b2249c197001d12460128648891b011409741a9810a04020b5c16b035111ee01f8128878f0c040f283c6884f0e0c18f4401804a18fa1f6c0e305d604520d7c0db035d05ae0df816a86fb059c0b5815503250d0e17b826080d3076c03442bb843e0aea190c33503dd09ee171827a83b30cec19041cb850219c2035c1cb00d501de176807680bb076402e40ff839e03fa0f9c2fd03e506ee02081ba86630d2c2004015844200520f5c01903d50c76016864085d308ec31c42d783be0fbc1e982ed00ee04541ca80e1055901de0ef83bc80bb0ba41f6401780ee19aa001c05d002e000a169c095017d0b3617f8095087d0a5630e83bc84f70acc13d41f387020e741e041c586fa0c7a0e0c06701fd06ee119816282ff08d431c41718416106a0b0c20504810426012833302c20492081c01f02be0c7203dc10d04c9001e0e281b30206042403d8007004a05920b1c0bb0c6d04ce1768100819f073c1dd40038006033a055c32906c1029e1988021047207ca043c08709fe007c05380ab09bd029e27780a7010e070416b81c5059a06ec194823d06c20d1c1a6834b02fe142c13240ab828a1362053c0a7010e137c0838109015614d4007801f028a1602055c087020e04240b884df010e029c14a80ab049614740a2850081570d0c25d40a787ea021c26f81c1014e058c05581330652131c162c23506c1058e0b182c504b2139a14ac10702120084007416389be07140d980a702c6070416b82cd02660a5413042c583f2029c26f80ab026607041b281b3038a029c0b18680814f029c0434171803e003a053c01f09fd) (ReplayFast.packedGroup 6 0x4c325854902ee12442b280a90ac5004e016864b0a9200442d580130ae200641a6803702ee1594017804507b20fc40a385850c2e082c11885c70b6a0a2427983ff0af20d442e84045802216ac02782210b8d00de2ce864b02961522016c64b0a9200b400885ab0c9615242de81470b0a1244125856280530ea42eb4013869a04ac325854909f213ec0a3814b0b0a1674014864902ea066c0e44011808a152400882e90b9500460088585008a1524009814500961672008c011006e067c2ea40378026082c02685b5067a171c0408579006e0f7c2118322810301142a480f100210136022854902fe08bc00985ca808b05442e5803b807615e40d881d88077013407080fa805b052c2ce4013802205242c280db085d00460098549002205442e540138026161400881490b95004e016859d0206173c19c84010ac60934009402d805a16143298011081d00b600881450b95004e2de823908350046008859d002616d40bf8549005a00ea009c0110b3a004c2de823705d2106c2a4803b82861612009c03b0aca00d4008859d065a15c40588045021a07e4105823b0a92171c00981390b1e013c1eb808103fa06c401940458076099c31e401180220ba42a440118b8e00ec2b88013008a159419680af081a08dc08683310ac617442da8217002102be2b2804d0b7a02bc1138173066216d20b9c02f009e0f5c040803907fe163c31785d0808b15c42e3801300761594017804d008a15e402480470b6a163c10b8173015e0ac20b9c32d081a08dc086856300221742022c04d01c203d201dc173007601142a481d9827a163a0b9c3f50b1e05cc09e8548805b00b4116417387ea163c0b981370b3905ce01d80b502e505be0108041045e016a096c1510a91012e0a485850206173c02582390a1616f412685628097171c10585ab009616d419e813f0b1e04b42e881490b0a040c2e781d90842107c21d808107ba00dc2b8810981e215e2025c20b046616f4025813f0b1d012e192812d009617440b7833b04960d6c2b1841f084a0dec1b185cf021205960a4858480d30b9c034411181b20592013c429004d01ee254831d0221019e033807a838f09d420841c585ce02120e1c307081603fa021c0430092187a0dac111083612a20c0c1e1083105c61e482f3073e05c43328311057e06020d7c0950c3504660f080930231068e1f3825f01c20de406e419d85c60c1a0c5c2030891060612982a882e30be41e041638702071202fc05700a6003a011c05f0046181a057c5bd0aca02bc2a4415d804207c2000c00102920572000c4f109fa00040da81c30752068a0afc66f01ed057600084da829f0d7c1b0413b80e61072094c2a10b6102ee17280ba824b0f943074111872606ba07cc0310ad9034e0f2867a819f0bec0c540c780b203f205dc26d061102de0198576814f0bbc155407b8222033a01fc38d066900ce0198575053e16d2019c29d053615e2018c0310ad60a1c2b7403185160a242d4401585221984149400386ca0e241b740018002194c0da81c30a0500060018001002a067428b80bb049214b200ac00109d200c401f80150a420ccc0af83570066143a00ac003049613d4084833302be0d5c00a403f8062000c29c851f0212092c262403382761412018c4e50492000e00084eb00620d9c001803f006614ac28f84af0376058a019c32f033a129c11e8659021a00cc05b852e807f000c000807b0a56000401f8617069a04f4283407b833a13c4001c00309d60004274825309ed000e2758359014e000c06984eb014e000c0a884a300620b0c168824f091e05742008337095612d4143828f018d000e018800100060b0c168807b0a2e144429481d9084210ec12783dd0982133c0ae819f08f614c414380c786da11ba05bc01f06f20b5416584a080f701ec27040a789d600c41b380a7018e007c020823308d202dc019853707360492063c0a7029e04ec21b849c814f00042744031800200c405d852c80630674018851f0a720ccc0af83570a2a143409c84af003e010411984cb08d100c6053803080f708cc05e84688063071c0de803109c204ec26e403187d6012a00ac4bf027612f2000c4ed00f6000c00080c70a3e12bc0188015033e134414480f9040204a429e401580f6031c28f8001095e13b4001853b050e00541fc83fd01020fc420484f30a7a135c094c2df0251031e19e807b09da00040018151027e053406984a3093a031c0b883370802093c2474171894612d414383cf092a0b7c1d6400180f6007c0c08337033e0494278817100020534266815f02ba134c12784b882e3000c03d84ed09e20cf40b8813f029a1414287812d0a46076420f8081006e135416f848d0a490006001807b09da13c41ee83f901020ff41f08297000207fa0c0c07b09e2060409f84dc830310c403d83ac82e314840a6820882d30f6c0f54163849e1312094c13d0a19031e258815f093d02ee1db84e2814f057c27a407b80f600fe19783b7076a00fa03dc00308f900ce0e381b5006500fe1ae831e8007000c0b884e90932085c2764033817602f40b44003800600ec1658171076e0b541da807b007e14ac1978033063d00fe0018171007e04fc283407b800600fc03d8215027e142203dc4f1000600ec0b8820b05aa0b2c197807a80670d1c13240038416007c02d81c705aa))) (q (q (ReplayFast.packedGroup 6 0x1761728124802f002400b845c808f01bc09f402381220092006c02301f9002e002800b001a01fa004c07b0012017402382b300ca0094233404780ca002402e82e3004a011c183406580ca002402e82b300f61202032c00900ba019423b400980f602940048462808f105421a812c8013029403480d503a6011c33580ad00da01cc25681970926014400480f2808f01a406a808300d6011a041c083008f121402380f90901020e22782e7060609b4184841307de0f4c24581df09fe0efc14a82c9026501a6034846a80d7043c1cf842d07060dfc21380db09de0eb2034c06b08b9011e03484128053075c242400981de0024023802880130ddc261804701de04bc004864e80d30fbc0eb406583b6038a007c055001d008e01180fa80bb1214001c477004a118c17381db000602b422e80af07de040408a808301c2044423e81b503de017424040038006113c034846a80bb07a415b85a4809f09f417b820304e6016412081ed028a091c046825c808b0504121402588ee00940f282cd008a013c0124045804a06140c88301024e161a014c649098d0096014848b06060f2c12c84870112041418180b1012a0bfc16681af019606dc0d681bd01ca011413380e9004a01fc123826106360a0c1704045890a01742228407020500a624580290006121422781dd072e09b414a40298052113c0ee82e508d6019433c83e304ce09bc1e9847d00ba011424240298052117c17284470152000c22d805d072e110c22283d1080e09b418282b305fe11641c980a1012610fa054c11708a9024e0b1845b036e06b4281845904f6038428081a501a209fa014c0290126034c22840938152121c0e980d7090a00a41818093079606440c283190bd6112c1368103860a0acc24040e9859a06e40d782d30cc6055a058c07b03a202c2065c1d1059a03a40db812081131814335807300da0222027c3f703ca013c193816b0882048c1c7810281630e4c28183b1075606641d1404f83ca02c409180d9009d023e01a808e800b002400280ee806b032c01a81188197086411282270ab5023e0d0855c811305b415f82bd023a046c0db808f0112047c065415780aa05b2048c18d02aa0242074c2cd035e06e407280e902da01d4331400f80a2003a0a7c0590c11053606880d9001d04fe0ab8662827709c410186270871010e0d78095008612941a7861e826f017424241198be217fc110855e81230784048409389ce104a048c09302fa0462045c08b0122003a098c1ad077502be0e780ae825b188c230411184e610aa07cc2b3033903ae001848481bf09a423e40db821e0e4418f40d3822e11b2067c32902cd02ee12b858a80c3055c03040a3807a010432f409b8406187a01fc03f01460a1c144809b033e155409e85e08147154c09e85de813714fc09e8572810b0e840a7407180e204fc25d40718b0604d42c6405f8042028a01cc0f90b8a0a342d240358456087c2ab400381a6000c14c814d0416080c2db8035080a0fc42e4820b050a0ae2001c44f0006034c05286730cea09b41848413082a0a8c0698071014a19cc23180db0261000e227812d01a6000c0ac84630b92021405d400380e2034c09682810072080c06780df00060b1c04d816b00bd037e101826d050203ac06781930222137c08381d5058e0de4131848a807304ec06f8038825b034c0a6839f026d00e601c847e81a718ec0c380d281bf0adc09680de81a7113c18183cb04da034c23182e70612104c1f781c508ed058e075867d02d603da09bc3af040e18540c98591026e167a0acc46508f204e61368138825b04b422c41318382117a01cc12d08ad00d60fe803903f600d42c883410ace04c42e9414d8606053209dc30302750536229838481eb008401580f4828b01e40c54143848609040a0c32d03ed04ee13c84530c0503b615f8650804f0c8401340e7874e0aba06dc30307de0f4c09984ff00ee0b24336407981da01e205dc2f708ea02ec15b841301ce11ca042c2e7010a0fbc06d40e784060b5c167848280f3039c007407180f20354140866b00e2003c07680f682730b9c1ea81c4825b070420580ba8207058c081412b804203f2086c1a90381042619f838b06f60dcc18a4103874a0f1a06dc413017502660f08181023a039404c402980f2181433580d5057e01c40b68029036e032c0df40b185fa0f0c1cc81f2815f0f8c209843301fe12cc184405f80be03f2056c0d5050219ac09d80ed00a203d2022c3bd077e0e541bc8044815303ac06a80f68113023c044800e810301041a7400180020b62027c1e5064d0136101862d074e090a025c2bf0891011610183fb04b500ee10181a2806f0564030402f86920d7c3224029857a047200cc1370282152a009c4370789004600985cb0052004400985cb009604b2008c0130b9604b400985cb02ca00642c780130b960044014c14d0b39004622680110b56126c05e8563049616f200cc013027e172a009c0130b1e006409a85848033171c01d85490026163c01685b5003200442d5802f0ae200a40b485d4805f004c2c7803b0a9200b42da8345003200442d5819f0baa0a1c1e78108805b0cbc1a582c4803300ec2a480110b56171c10785b5043216f40dd856304160d2c055824f0b9d004e32585490026051c2c240138026192c2a480190b3a02b41f685648033) (ReplayFast.packedGroup 6 0x1174245801b0226006608680188037118c00381c107c60f4c0b181368033001c03381c10916118c1b4836b07c60fa417681df07a610f41df83bd02120ee2004c0090bf1005e0578080802300fc00c400b801603ea004c61906420ec2003c005089d000e00780248003001403a80ad001e000400480030ca600b2000c011090a00040fc80170b2e08f40034017800a099c01b804300c200ea008c2e90b32164c0088299039a023c2ca4011847a0a640e68043074e02c4008400f81e2002a006c04901de015400b80590c52041c252400b801e015c03e800b001a05ec1d380390151003600d83950046002c02280f7019a01f4006844f08ba042c1f183d308c601dc245401b801e03dc01c8485075a067c014843700e1003e03e800f0082057a007c00b001e0e9c15780a8801f024407a800903e1003607b816b0c35002e02180af00160034027806902ba02441a983ae801b010c00581cd090a00bc014400b800201cc0fc804a8013019402681b4800716642b4859b0006164a003c595004e1662002c06b000a01f4006806b008d00060288007000200cc02180610012008411a83a705510026003800100a2003c02d801f00a2003c030800b006e02ea003c03300a200f4020805308920afc01a80e70121000602f801d01ee006c02b801f00a2003c03f82a5086e0a9c0388051069601740558361001200040d9800706fa065203fc01f0afe01fc32581350b1101fe02b80a080bf00cc028800f00b608f4010403380a2003c019805f0146190a019c65300a2003c0b7857f00660144007816f029216ca03ec04f001d0026195835f0755000600080088017002c00440398072002200ac015001101e620b800880c301840044073879a002200bc017001101a6059800880c71994004405f8c1a002202cc31300110156312800880a30bbc004404f85e20022022c3c90011010e1888008806b0c3c004403186160022009c2dd0011003e004800f00b2001400985b100d60dd42dc809b01121692009c009001e016413a8009000a0dd404d80130b5e023c2d14013812601fc2d0400f8012017c13a865d00c2018c0e6860d00b2010c1a580550c62014401a808501560ea41b083c9001e0ab4027808d01c203c41a1803106f2004c23380dd0089017e0048059000a01ac1ba830d0136020a02ec25107f500860108008809b01f40044019803201342be401982960062026c135028e1532023c005018500de04f844e805b069c02f80fc8043008411f813a804f025c04a808f0a8a166c1748592802701ac009802d0b8600dc3258026806f176c03f8580804f04d42f4807f0bcd004e009804700fe024c2f640138c0217dc04485fc80030c2c000400b85de10dc00980a6800b0024002800b00b20132005c027001201d4035860d006e03ec07e800b00d201cc26340378012018c05a80b900aa014401b8079010e03da005c0fd0c420092002c09d004e001405c80fb001619a40044005800a0164004805d035500160048075013a03ec07e80050192022c13a80be813b029403a409b8caa0574062408381360c2c041809c8163166414d8594815f09c4004406f814a01ba050c091005604aa04ec5a7015e1702023c5fb011e17ca01cc047055d00c60188038812302442d985c1011e169a041c083013a02842dc40838b4a020c2d140af80fe16ea04dc5c90b5a02842e640918122025405085a0812316c404885a4804301f4138809a802b00840f882db002902b6037844e815300a424240a1843e11f204fc26b08f9027610d847c81330ad423e4097842e11f204ac21508f9024e109847c8123084423e408f841e11f2044c20d08f9020e112847c80bb02f402e404f804e013a019c32d00650206029816080ff086423e407b82e2002203ac18f004e064a039c32f092d00a601480b680df062423b4025804a091423e406d83d211f2035c275001101a6177801300c30afc323405d816a187c04084a4809b01f415f8277009a0c4201dc3a70c59009e013805d0075009e0c6805d00c20024240847d03d211dc0358355024e009c034854f04ea089c2f1406b80ba0184240847d090a0ad4034c1e9004e156409e8151028e17942fa860b0bb10186030806585b60022030c1ab0011017605c8009016a02f40318061001e034405a8009017a014402c80b901ee0154031806100f20172031c2c102f101760ad834f038d013e03a80ce808709d412c80430355011e0768233087101161b68470801b0034062403b808e053c13980c7029a0364102804502c100d604281ca806708ec01081f48007000c15d4029806604a40084025811e00d40128119043a17d2012c22909b1008e00181530911005e17a809880131224001c017014a118c00180230915000e1758009000603aa011c017076600240f1809f02aa0fcc2018387073a0e94220809d03060b7c25b80fa802f000c012844f08c604e423b40038012000c0c680970cce00a401182e7002e122c02e805904e6030401d8063009e070a02ec00901be0554173805d061100a60048003031a008c00b8285012e019402c82730182018c07f802907c501960048003031a199c0aa802305ce005c06f83090916017620a813100b9013e24082b3090900a61f781d7009d000e001801700460b9c05783ef0051008e23180230011013e240804f0909)) (q (ReplayFast.packedGroup 2 0x121404c80028003004c000800708ba122c00c846280070194240400180ca120400380a502c612140378005015e002400b8001001e000c30a807500210026032800b01ca0004007802b001a050a000c00101f900160028065057e00dc0368099001200c42f78621002a03f2004c0650011006e0318023000e) (ReplayFast.packedGroup 0 0xd800100f2011403d80af0b92))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10987 : (runProg 5 (evenMask 217) (s10987,get4 s10987 0) p10987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h28 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u26 := (R u28 (R u27 (R u20 Z1415 20) 27) 28)
  have u32 := (R u28 (R u27 (R u20 Z1418 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1421 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1422 20) 27) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4537 u32 32) u56 56) u96 96) u120 120)
  have u81 := (R (R (R (R Z4538 u32 32) u56 56) u96 96) u120 120)
  have u33 := (R (R (R (R Z4539 u32 32) u56 56) u96 96) u120 120)
  have u97 := (R (R (R (R Z4540 u32 32) u56 56) u96 96) u120 120)
  have u76 := (R (R (R (R (R Z5008 u12 12) u32 32) u56 56) u96 96) u120 120)
  have u90 := (R (R (R (R (R Z5604 u26 26) u32 32) u56 56) u96 96) u120 120)
  have u38 := (R (R (R (R (R Z5721 u32 32) u56 56) u96 96) u102 102) u120 120)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have good : Claims4 f s10987 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1789 u33 33),Z3644,(R Z7798 u108 108)⟩,⟨(R Z299 u102 102),(R u109 Z2122 109),(R (R (R (R Z5734 u32 32) u56 56) u96 96) u120 120),(R Z299 u102 102)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2424 109),Z6362,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1198,(R u103 Z2830 103),(R (R Z7403 u16 16) u80 80),Z1198⟩⟩,⟨⟨(R u65 Z65 65),Z1833,Z3794,(R u65 Z65 65)⟩,⟨(R u103 Z344 103),Z2209,Z5990,(R u103 Z344 103)⟩,⟨(R u90 Z926 90),(R u49 Z2523 49),Z6552,(R u90 Z926 90)⟩,⟨(R (R u90 Z1354 90) u92 92),(R u124 Z3033 124),(R (R Z7444 u16 16) u80 80),(R (R u90 Z1354 90) u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1866 u108 108),Z3881,(R u65 Z118 65)⟩,⟨Z402,(R u109 Z2315 109),Z6068,Z402⟩,⟨(R u28 (R u20 Z1000 20) 28),(R u49 Z2587 49),(R (R Z6779 u16 16) u80 80),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R u93 Z1494 93),Z3258,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u93 Z1494 93)⟩⟩,⟨⟨Z244,(R u103 Z2027 103),(R (R Z5218 u56 56) u120 120),Z244⟩,⟨Z512,(R (R Z2381 u102 102) u126 126),(R (R Z6304 u16 16) u80 80),Z512⟩,⟨Z1140,(R (R Z2677 u84 84) u120 120),(R Z6863 u108 108),Z1140⟩,⟨(R u93 Z1593 93),Z3417,Z7575,(R u93 Z1593 93)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1815 u97 97),Z3651,(R u65 Z21 65)⟩,⟨Z328,Z2151,(R (R (R (R Z5743 u32 32) u56 56) u96 96) u120 120),Z328⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6424 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1207 20),(R Z2835 u120 120),(R (R Z7414 u16 16) u80 80),(R u20 Z1207 20)⟩⟩,⟨⟨(R u65 Z69 65),Z1837,Z3823,(R u65 Z69 65)⟩,⟨Z354,(R Z2236 u108 108),(R Z6002 u108 108),Z354⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R u113 Z2549 113),(R Z6576 u108 108),(R (R (R Z983 u81 81) u84 84) u91 91)⟩,⟨(R u90 Z1358 90),(R u124 Z3089 124),(R (R Z7450 u16 16) u80 80),(R u90 Z1358 90)⟩⟩,⟨⟨(R u65 Z129 65),(R u38 Z1936 38),(R (R Z4802 u32 32) u96 96),(R u65 Z129 65)⟩,⟨(R u65 Z434 65),(R u109 Z2319 109),Z6136,(R u65 Z434 65)⟩,⟨(R u28 (R u20 Z1004 20) 28),(R u113 Z2603 113),(R (R Z6791 u16 16) u80 80),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R u93 Z1499 93),(R u124 Z3296 124),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u93 Z1499 93)⟩⟩,⟨⟨(R u38 Z263 38),(R u38 Z2041 38),(R (R Z5420 u32 32) u96 96),(R u38 Z263 38)⟩,⟨(R u76 Z543 76),(R u45 Z2394 45),(R (R Z6316 u16 16) u80 80),(R u76 Z543 76)⟩,⟨Z1145,(R u62 (R u38 Z2742 38) 62),(R (R Z7190 u16 16) u80 80),Z1145⟩,⟨(R u38 Z1723 38),Z3458,Z7607,(R u38 Z1723 38)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1821,Z3756,(R u1 Z36 1)⟩,⟨Z332,(R Z2184 u108 108),Z5958,Z332⟩,⟨(R Z720 u80 80),(R (R Z2486 u80 80) u108 108),Z6460,(R Z720 u80 80)⟩,⟨(R (R Z1251 u96 96) u120 120),(R u124 (R u90 Z2987 90) 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z1251 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),Z1850,Z3868,(R u1 Z92 1)⟩,⟨Z363,(R Z2240 u108 108),Z6012,Z363⟩,⟨(R (R Z988 u81 81) u91 91),(R u113 Z2554 113),Z6592,(R (R Z988 u81 81) u91 91)⟩,⟨(R u93 Z1486 93),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u93 Z1486 93)⟩⟩,⟨⟨(R u76 Z172 76),(R u103 Z2004 103),(R (R Z4858 u32 32) u96 96),(R u76 Z172 76)⟩,⟨(R u90 (R u76 Z488 76) 90),(R u109 Z2323 109),Z6212,(R u90 (R u76 Z488 76) 90)⟩,⟨(R u28 (R u20 Z1009 20) 28),(R u113 Z2614 113),Z6819,(R u28 (R u20 Z1009 20) 28)⟩,⟨(R u93 (R u90 Z1531 90) 93),Z3333,(R (R Z7484 u16 16) u80 80),(R u93 (R u90 Z1531 90) 93)⟩⟩,⟨⟨Z281,(R u103 Z2061 103),(R (R Z5505 u56 56) u120 120),Z281⟩,⟨(R u76 Z593 76),(R u109 (R u103 Z2410 103) 109),(R (R Z6328 u16 16) u80 80),(R u76 Z593 76)⟩,⟨Z1155,(R (R Z2782 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),Z1155⟩,⟨(R (R Z1760 u97 97) u102 102),Z3467,Z7742,(R (R Z1760 u97 97) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1829,Z3763,(R u1 Z44 1)⟩,⟨Z340,Z2189,(R (R Z5972 u16 16) u80 80),Z340⟩,⟨(R Z771 u80 80),(R u113 Z2507 113),Z6540,(R Z771 u80 80)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R u124 Z3026 124),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u93 (R u90 Z1287 90) 93)⟩⟩,⟨⟨(R u1 Z104 1),Z1857,Z3877,(R u1 Z104 1)⟩,⟨Z391,(R (R Z2266 u12 12) u60 60),Z6036,Z391⟩,⟨(R u20 Z995 20),(R u113 Z2558 113),Z6656,(R u20 Z995 20)⟩,⟨(R u93 Z1490 93),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u93 Z1490 93)⟩⟩,⟨⟨(R u76 Z185 76),(R u103 Z2022 103),(R (R Z5141 u32 32) u96 96),(R u76 Z185 76)⟩,⟨(R u90 (R u76 Z499 76) 90),(R u109 Z2328 109),(R (R Z6294 u16 16) u80 80),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u93 Z1082 93),Z2628,(R Z6841 u108 108),(R u93 Z1082 93)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z3355,(R Z7524 u108 108),(R u29 (R u27 Z1566 27) 29)⟩⟩,⟨⟨Z290,(R (R Z2082 u102 102) u120 120),(R (R Z5541 u32 32) u96 96),Z290⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u109 Z2420 109),(R (R Z6342 u16 16) u80 80),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1181,Z2787,(R (R Z7305 u16 16) u80 80),Z1181⟩,⟨Z1765,Z3632,(R (R Z7753 u64 64) u108 108),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u103 Z1796 103),Z3645,(R (R Z7802 u64 64) u108 108)⟩,⟨Z300,(R Z2133 u97 97),(R (R Z5737 u32 32) u96 96),Z300⟩,⟨(R u109 (R u93 Z654 93) 109),Z2435,Z6378,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1200,Z2831,(R (R Z7405 u16 16) u80 80),Z1200⟩⟩,⟨⟨(R u65 Z66 65),Z1834,Z3799,(R u65 Z66 65)⟩,⟨(R u103 Z345 103),Z2212,Z5992,(R u103 Z345 103)⟩,⟨(R u90 Z927 90),(R u49 Z2524 49),Z6556,(R u90 Z927 90)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z3051 u91 91),(R (R Z7445 u16 16) u80 80),(R (R u90 Z1355 90) u92 92)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1869 u108 108),Z3883,(R u65 Z125 65)⟩,⟨(R Z404 u80 80),(R u109 Z2316 109),Z6078,(R Z404 u80 80)⟩,⟨(R u20 Z1001 20),(R u49 Z2589 49),(R (R Z6780 u16 16) u80 80),(R u20 Z1001 20)⟩,⟨(R u93 Z1495 93),Z3260,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u93 Z1495 93)⟩⟩,⟨⟨Z247,(R u103 Z2028 103),(R (R (R (R Z5264 u32 32) u56 56) u96 96) u120 120),Z247⟩,⟨(R u27 Z531 27),(R u45 Z2383 45),(R (R Z6310 u16 16) u80 80),(R u27 Z531 27)⟩,⟨Z1142,(R u49 Z2682 49),(R (R Z6944 u16 16) u80 80),Z1142⟩,⟨(R u93 Z1594 93),Z3451,Z7589,(R u93 Z1594 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1818,Z3719,(R u65 Z24 65)⟩,⟨Z329,Z2152,(R (R (R (R Z5749 u32 32) u56 56) u96 96) u120 120),Z329⟩,⟨(R (R Z693 u16 16) u46 46),Z2475,Z6426,(R (R Z693 u16 16) u46 46)⟩,⟨(R u20 Z1213 20),(R u49 Z2895 49),(R (R Z7415 u16 16) u80 80),(R u20 Z1213 20)⟩⟩,⟨⟨(R u65 Z70 65),Z1838,Z3830,(R u65 Z70 65)⟩,⟨Z356,(R Z2237 u108 108),(R Z6004 u108 108),Z356⟩,⟨(R (R (R Z984 u81 81) u84 84) u91 91),(R u113 Z2550 113),Z6580,(R (R (R Z984 u81 81) u84 84) u91 91)⟩,⟨(R (R u90 Z1359 90) u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z7451 u16 16) u80 80),(R (R u90 Z1359 90) u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u38 Z1937 38),(R (R Z4809 u56 56) u120 120),(R u65 Z130 65)⟩,⟨Z455,(R u109 Z2320 109),Z6148,Z455⟩,⟨(R u28 (R u20 Z1006 20) 28),(R u113 Z2604 113),Z6793,(R u28 (R u20 Z1006 20) 28)⟩,⟨(R u29 Z1508 29),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R Z7477 u16 16) u80 80),(R u29 Z1508 29)⟩⟩,⟨⟨(R u38 Z267 38),(R u38 Z2043 38),(R (R (R (R Z5460 u32 32) u56 56) u96 96) u120 120),(R u38 Z267 38)⟩,⟨(R u76 Z545 76),(R u45 Z2395 45),(R (R Z6320 u16 16) u80 80),(R u76 Z545 76)⟩,⟨Z1146,(R u62 (R u38 Z2751 38) 62),(R (R Z7192 u16 16) u80 80),Z1146⟩,⟨(R Z1736 u33 33),Z3460,(R Z7681 u64 64),(R Z1736 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1823,Z3758,(R u1 Z37 1)⟩,⟨Z334,(R Z2185 u108 108),Z5962,Z334⟩,⟨Z724,(R (R Z2487 u80 80) u108 108),(R Z6468 u108 108),Z724⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R u124 (R u90 Z2988 90) 124),(R (R Z7424 u16 16) u80 80),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z100 1),Z1851,Z3873,(R u1 Z100 1)⟩,⟨(R Z377 u16 16),Z2243,Z6014,(R Z377 u16 16)⟩,⟨(R u20 Z990 20),(R u113 Z2555 113),(R Z6604 u108 108),(R u20 Z990 20)⟩,⟨(R u93 Z1487 93),(R u109 (R u93 Z3147 93) 109),(R (R Z7455 u16 16) u80 80),(R u93 Z1487 93)⟩⟩,⟨⟨(R u76 Z176 76),(R u103 Z2009 103),(R (R Z4864 u56 56) u120 120),(R u76 Z176 76)⟩,⟨(R u90 Z495 90),(R u109 Z2324 109),Z6216,(R u90 Z495 90)⟩,⟨(R u29 Z1044 29),(R u113 Z2615 113),(R Z6822 u108 108),(R u29 Z1044 29)⟩,⟨(R u93 (R u90 Z1532 90) 93),Z3337,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u93 (R u90 Z1532 90) 93)⟩⟩,⟨⟨Z284,(R u103 Z2063 103),(R (R Z5532 u32 32) u96 96),Z284⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u109 Z2411 109),(R (R Z6330 u16 16) u80 80),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1158,(R (R Z2783 u102 102) u120 120),Z7215,Z1158⟩,⟨(R (R Z1761 u97 97) u102 102),Z3531,Z7743,(R (R Z1761 u97 97) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1830,Z3764,(R u65 Z62 65)⟩,⟨(R u103 Z341 103),Z2197,Z5978,(R u103 Z341 103)⟩,⟨(R Z772 u80 80),(R u113 Z2512 113),(R Z6544 u108 108),(R Z772 u80 80)⟩,⟨(R u90 Z1341 90),(R u124 Z3028 124),(R (R Z7428 u16 16) u80 80),(R u90 Z1341 90)⟩⟩,⟨⟨(R u65 Z115 65),Z1860,Z3878,(R u65 Z115 65)⟩,⟨Z392,(R (R Z2268 u12 12) u60 60),Z6046,Z392⟩,⟨(R u20 Z996 20),(R u49 Z2576 49),Z6664,(R u20 Z996 20)⟩,⟨(R u93 Z1491 93),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7462 u16 16) u80 80),(R u93 Z1491 93)⟩⟩,⟨⟨(R Z190 u84 84),(R u103 Z2024 103),(R (R Z5142 u32 32) u96 96),(R Z190 u84 84)⟩,⟨(R u90 (R u76 Z501 76) 90),(R u109 Z2356 109),(R (R Z6296 u16 16) u80 80),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1119,(R (R Z2649 u56 56) u60 60),Z6842,Z1119⟩,⟨(R u29 Z1567 29),Z3359,Z7526,(R u29 Z1567 29)⟩⟩,⟨⟨(R Z295 u102 102),(R u45 Z2084 45),Z5566,(R Z295 u102 102)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u109 Z2421 109),(R (R Z6344 u16 16) u80 80),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨Z1193,(R (R Z2810 u39 39) u56 56),(R (R Z7398 u16 16) u80 80),Z1193⟩,⟨(R (R Z1786 u33 33) u39 39),Z3633,Z7771,(R (R Z1786 u33 33) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u103 Z1798 103),Z3647,(R u65 Z19 65)⟩,⟨Z308,Z2136,(R (R (R (R Z5739 u32 32) u56 56) u96 96) u120 120),Z308⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z2456 u46 46) u64 64),Z6412,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1202 20),(R u103 Z2832 103),(R (R Z7409 u16 16) u80 80),(R u20 Z1202 20)⟩⟩,⟨⟨(R u65 Z67 65),Z1835,Z3818,(R u65 Z67 65)⟩,⟨(R u103 Z346 103),Z2230,Z5994,(R u103 Z346 103)⟩,⟨(R (R Z932 u81 81) u84 84),(R u49 Z2525 49),Z6564,(R (R Z932 u81 81) u84 84)⟩,⟨(R (R u90 Z1356 90) u92 92),(R u124 Z3079 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R u90 Z1356 90) u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1870 u108 108),Z3885,(R u65 Z126 65)⟩,⟨(R Z405 u80 80),(R u109 Z2317 109),Z6080,(R Z405 u80 80)⟩,⟨(R u20 Z1002 20),(R u49 Z2591 49),(R (R Z6781 u16 16) u80 80),(R u20 Z1002 20)⟩,⟨(R u93 Z1496 93),Z3261,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u93 Z1496 93)⟩⟩,⟨⟨Z261,(R u103 Z2029 103),(R (R Z5267 u32 32) u96 96),Z261⟩,⟨(R u76 Z539 76),(R u45 Z2385 45),(R (R Z6312 u16 16) u80 80),(R u76 Z539 76)⟩,⟨Z1143,(R u113 Z2708 113),(R (R Z7080 u16 16) u80 80),Z1143⟩,⟨(R u93 Z1595 93),Z3452,(R Z7590 u108 108),(R u93 Z1595 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1819,Z3726,(R u65 Z28 65)⟩,⟨(R u103 Z330 103),Z2156,Z5954,(R u103 Z330 103)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z2483 u80 80) u108 108),Z6428,(R (R Z695 u16 16) u46 46)⟩,⟨Z1230,Z2942,(R (R Z7417 u16 16) u80 80),Z1230⟩⟩,⟨⟨(R u65 Z71 65),Z1847,Z3854,(R u65 Z71 65)⟩,⟨Z359,(R Z2238 u108 108),Z6006,Z359⟩,⟨(R (R Z985 u81 81) u84 84),(R u113 Z2551 113),Z6584,(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1484 93),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1484 93)⟩⟩,⟨⟨Z141,(R u38 Z1940 38),(R (R Z4815 u32 32) u96 96),Z141⟩,⟨Z459,(R u109 Z2321 109),Z6188,Z459⟩,⟨(R u28 (R u20 Z1007 20) 28),(R u113 Z2605 113),Z6806,(R u28 (R u20 Z1007 20) 28)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3323,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨Z275,(R u38 Z2045 38),(R (R Z5463 u32 32) u96 96),Z275⟩,⟨(R u76 Z547 76),(R u45 Z2398 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u76 Z547 76)⟩,⟨Z1147,(R u62 (R u38 Z2754 38) 62),(R (R (R Z7195 u16 16) u80 80) u108 108),Z1147⟩,⟨Z1753,Z3464,Z7736,Z1753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1826,Z3759,(R u1 Z39 1)⟩,⟨(R u103 Z335 103),(R Z2186 u108 108),Z5968,(R u103 Z335 103)⟩,⟨(R Z747 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6472,(R Z747 u16 16)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z2999,(R (R Z7425 u16 16) u80 80),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z101 1),Z1854,Z3874,(R u1 Z101 1)⟩,⟨Z385,Z2244,Z6020,Z385⟩,⟨(R u28 (R u20 Z991 20) 28),(R u113 Z2556 113),Z6606,(R u28 (R u20 Z991 20) 28)⟩,⟨(R u93 Z1488 93),(R u109 (R u93 Z3150 93) 109),(R (R Z7459 u16 16) u80 80),(R u93 Z1488 93)⟩⟩,⟨⟨(R u76 Z178 76),(R u103 Z2010 103),(R (R Z5091 u32 32) u96 96),(R u76 Z178 76)⟩,⟨(R u90 (R u76 Z497 76) 90),(R u109 Z2325 109),Z6256,(R u90 (R u76 Z497 76) 90)⟩,⟨(R u93 Z1070 93),(R u113 Z2616 113),Z6826,(R u93 Z1070 93)⟩,⟨Z1553,Z3339,(R (R Z7486 u16 16) u80 80),Z1553⟩⟩,⟨⟨Z285,(R u103 Z2065 103),(R (R Z5535 u32 32) u96 96),Z285⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u109 Z2412 109),(R (R Z6332 u16 16) u80 80),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1179,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7298 u16 16) u80 80),Z1179⟩,⟨(R Z1762 u97 97),Z3613,(R Z7748 u108 108),(R Z1762 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1831,Z3769,(R u65 Z63 65)⟩,⟨(R u103 Z342 103),Z2198,Z5980,(R u103 Z342 103)⟩,⟨(R Z773 u80 80),(R u113 Z2515 113),Z6546,(R Z773 u80 80)⟩,⟨(R u90 Z1342 90),(R u124 Z3030 124),(R (R Z7432 u16 16) u80 80),(R u90 Z1342 90)⟩⟩,⟨⟨(R u65 Z116 65),Z1863,Z3879,(R u65 Z116 65)⟩,⟨Z398,(R u109 Z2313 109),Z6052,Z398⟩,⟨(R u28 (R u20 Z997 20) 28),(R u49 Z2578 49),Z6668,(R u28 (R u20 Z997 20) 28)⟩,⟨(R u93 Z1492 93),(R (R Z3234 u61 61) u64 64),(R (R Z7466 u16 16) u80 80),(R u93 Z1492 93)⟩⟩,⟨⟨(R u1 Z195 1),(R u103 Z2025 103),(R (R (R (R Z5144 u32 32) u56 56) u96 96) u120 120),(R u1 Z195 1)⟩,⟨(R u90 Z502 90),(R u109 Z2359 109),(R (R Z6300 u16 16) u80 80),(R u90 Z502 90)⟩,⟨Z1133,(R u124 Z2662 124),(R Z6856 u108 108),Z1133⟩,⟨(R u29 Z1568 29),Z3385,Z7568,(R u29 Z1568 29)⟩⟩,⟨⟨(R Z297 u102 102),(R u109 Z2110 109),(R (R (R (R Z5713 u32 32) u56 56) u96 96) u120 120),(R Z297 u102 102)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u109 (R u103 Z2422 103) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨Z1195,(R u103 Z2827 103),(R (R Z7399 u16 16) u80 80),Z1195⟩,⟨(R (R Z1787 u33 33) u39 39),Z3637,(R Z7777 u108 108),(R (R Z1787 u33 33) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1800,Z3649,(R u65 Z20 65)⟩,⟨(R Z323 u39 39),Z2150,(R (R Z5742 u32 32) u96 96),(R Z323 u39 39)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z2458 u16 16) u46 46) u64 64),Z6416,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1204,(R u103 Z2833 103),(R (R Z7411 u16 16) u80 80),Z1204⟩⟩,⟨⟨(R u65 Z68 65),Z1836,Z3821,(R u65 Z68 65)⟩,⟨Z347,Z2235,Z5996,Z347⟩,⟨(R u27 (R u20 Z941 20) 27),(R u49 Z2530 49),Z6572,(R u27 (R u20 Z941 20) 27)⟩,⟨(R (R u90 Z1357 90) u92 92),(R u124 Z3083 124),(R (R Z7447 u16 16) u80 80),(R (R u90 Z1357 90) u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u109 (R u103 Z1912 103) 109),(R (R Z4757 u32 32) u96 96),(R u65 Z128 65)⟩,⟨Z406,(R u109 Z2318 109),(R Z6098 u64 64),Z406⟩,⟨(R u28 (R u20 Z1003 20) 28),(R u113 Z2602 113),(R (R Z6787 u16 16) u80 80),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u93 Z1497 93),Z3263,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u93 Z1497 93)⟩⟩,⟨⟨(R u38 Z262 38),Z2030,(R (R Z5294 u56 56) u120 120),(R u38 Z262 38)⟩,⟨(R u76 Z542 76),(R u45 Z2386 45),(R (R Z6314 u16 16) u80 80),(R u76 Z542 76)⟩,⟨Z1144,Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1144⟩,⟨Z1712,Z3456,Z7592,Z1712⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1820,Z3729,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z331,(R Z2183 u108 108),Z5956,Z331⟩,⟨(R Z718 u80 80),(R (R Z2484 u80 80) u108 108),Z6456,(R Z718 u80 80)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R u124 (R u90 Z2976 90) 124),(R (R Z7421 u16 16) u80 80),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z89 1),Z1848,Z3866,(R u1 Z89 1)⟩,⟨Z360,(R Z2239 u108 108),Z6008,Z360⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),(R u113 Z2552 113),Z6588,(R (R (R Z986 u81 81) u84 84) u91 91)⟩,⟨(R u93 Z1485 93),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z7453 u16 16) u80 80),(R u93 Z1485 93)⟩⟩,⟨⟨(R Z163 u12 12),(R u38 Z1943 38),(R (R (R (R Z4855 u32 32) u56 56) u96 96) u120 120),(R Z163 u12 12)⟩,⟨(R (R Z483 u12 12) u26 26),(R u109 Z2322 109),Z6200,(R (R Z483 u12 12) u26 26)⟩,⟨(R u20 Z1008 20),(R u113 Z2613 113),Z6808,(R u20 Z1008 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3324,(R (R Z7481 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z276,Z2048,(R (R Z5490 u56 56) u120 120),Z276⟩,⟨(R Z564 u91 91),(R u109 Z2409 109),(R (R Z6326 u16 16) u80 80),(R Z564 u91 91)⟩,⟨Z1148,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7199 u16 16) u80 80),Z1148⟩,⟨(R (R Z1759 u97 97) u102 102),Z3465,(R Z7741 u108 108),(R (R Z1759 u97 97) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1827,Z3762,(R u1 Z40 1)⟩,⟨(R u103 Z336 103),(R Z2188 u108 108),(R (R Z5970 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R Z748 u16 16),(R u113 Z2506 113),Z6536,(R Z748 u16 16)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R u27 Z3018 27),(R (R Z7426 u16 16) u80 80),(R u93 (R u90 Z1286 90) 93)⟩⟩,⟨⟨(R u1 Z103 1),Z1856,Z3875,(R u1 Z103 1)⟩,⟨Z386,Z2253,Z6022,Z386⟩,⟨(R u28 (R u20 Z994 20) 28),(R u113 Z2557 113),(R Z6632 u108 108),(R u28 (R u20 Z994 20) 28)⟩,⟨(R u93 Z1489 93),(R u109 (R u93 Z3151 93) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1489 93)⟩⟩,⟨⟨(R u76 Z182 76),(R u103 Z2013 103),(R (R Z5138 u32 32) u96 96),(R u76 Z182 76)⟩,⟨(R u76 Z498 76),(R u109 Z2326 109),Z6272,(R u76 Z498 76)⟩,⟨(R u93 Z1076 93),(R u113 Z2617 113),Z6840,(R u93 Z1076 93)⟩,⟨(R u29 (R u27 Z1565 27) 29),Z3351,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 (R u27 Z1565 27) 29)⟩⟩,⟨⟨Z287,Z2074,(R (R (R (R Z5538 u32 32) u56 56) u96 96) u120 120),Z287⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u109 (R u103 Z2419 103) 109),(R (R Z6336 u16 16) u80 80),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨Z1180,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z7300 u16 16) u80 80) u108 108),Z1180⟩,⟨(R (R Z1763 u97 97) u102 102),Z3620,(R Z7749 u108 108),(R (R Z1763 u97 97) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1832,Z3793,(R u65 Z64 65)⟩,⟨Z343,Z2199,Z5984,Z343⟩,⟨(R Z774 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6548,(R Z774 u80 80)⟩,⟨(R u90 Z1353 90),(R u124 Z3031 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u90 Z1353 90)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1865 u108 108),Z3880,(R u65 Z117 65)⟩,⟨(R Z401 u80 80),(R u109 Z2314 109),Z6056,(R Z401 u80 80)⟩,⟨(R u28 (R u20 Z998 20) 28),(R u49 Z2586 49),Z6752,(R u28 (R u20 Z998 20) 28)⟩,⟨(R u93 Z1493 93),(R (R Z3235 u61 61) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1493 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u103 Z2026 103),(R (R Z5147 u32 32) u96 96),(R u65 Z221 65)⟩,⟨(R u90 Z505 90),(R u109 Z2362 109),(R (R Z6302 u16 16) u80 80),(R u90 Z505 90)⟩,⟨Z1134,(R u124 Z2668 124),Z6857,Z1134⟩,⟨(R u29 Z1569 29),Z3395,(R Z7571 u108 108),(R u29 Z1569 29)⟩⟩,⟨⟨(R Z298 u102 102),(R u109 Z2121 109),(R (R Z5716 u32 32) u96 96),(R Z298 u102 102)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 (R u103 Z2423 103) 109),Z6350,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1196,Z2828,(R (R Z7402 u16 16) u80 80),Z1196⟩,⟨(R (R Z1788 u33 33) u39 39),Z3642,(R Z7797 u108 108),(R (R Z1788 u33 33) u39 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10987 ok10987)
