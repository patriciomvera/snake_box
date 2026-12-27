import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98967589650476) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 9150503900445091135552) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 2056408) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 108863999754288) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476770955) (lf 131954818023496) (lf 11476770955) (lf 11476770955)) (node (lf 2056383) (lf 9298239994716249522262) (lf 2056383) (lf 2056383)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 15838576720) (lf 3408153) (lf 3408153))) (node (node (lf 18790662164) (lf 100061195714600) (lf 18790662164) (lf 18790662164)) (node (lf 98530627489893313900199942) (lf 891797947900542990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 6124994653782087483412) (lf 139104396091621) (lf 139104396091621)) (lf 3375457)) (node (node (lf 15772000427) (lf 819750794927980590) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 11141341222) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1044953870872936470) (lf 2007157) (lf 2007157)) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 109962840309806) (lf 1409359877) (lf 1409359877)) (node (lf 9002839869819446395028) (lf 1080973869248528456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054863) (lf 1130538762775740532) (lf 6376054863) (lf 6376054863)) (node (lf 1007723) (lf 127557845188656) (lf 1007723) (lf 1007723))) (node (node (lf 13758734477) (lf 16643981390) (lf 13758734477) (lf 13758734477)) (node (lf 499757) (lf 137997836484616) (lf 499757) (lf 499757)) (node (lf 16577781959) (lf 118756651433996) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 1351843) (lf 136347495546920) (lf 1351843) (lf 1351843)) (node (lf 14564270279) (lf 1130533258775068692) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 118757188304916) (lf 69826572574799) (lf 69826572574799)) (lf 3342697)) (node (node (lf 130304812884133) (lf 8855446057362144362542) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248672278) (lf 135250333057072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 101166076002340) (lf 139104664461493) (lf 139104664461493)) (lf 123156241842216))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (node (lf 135801968418983) (lf 9150548943038434689100) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 828752500516749320) (lf 843877) (lf 843877)) (node (lf 14093884496544902529086) (lf 127557845844072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9530605704) (lf 138553498501216) (lf 9530605704) (lf 9530605704)) (node (lf 8523341871) (lf 1130538755527983112) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388489) (lf 972859992413749262) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)) (node (node (lf 1368103) (lf 783720898397323308) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374702) (lf 129752305074196) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3219847)) (node (node (lf 96218744414351) (lf 1144013269854961716) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 108862053679174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1044953871812460580) (lf 69826975162455) (lf 69826975162455)) (lf 1135002774548742190))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (node (lf 136352328261814) (lf 1144037459110920270) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852597349) (lf 118759604944904) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 1071975471858434118) (lf 3449251) (lf 3449251))) (node (node (lf 98966046916740) (lf 1116987273641295912) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115624304824) (lf 118757658820620) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 1107963581577953294) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 22542605918217) (lf 94563637772332) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 138001058676774) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 82468741185558) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1335336)) (node (node (lf 62126769446957) (lf 9371846809433940754486) (lf 62126769446957) (lf 62126769446957)) (node (lf 1810643) (lf 138004279394384) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 891813892429758502) (lf 140204310323383) (lf 140204310323383)) (lf 11543085096)))) (node (node (node (node (lf 1138821) (lf 112161729380396) (lf 1138821) (lf 1138821)) (node (lf 101716973740197) (lf 1135012667535769664) (lf 101716973740197) (lf 101716973740197)) (node (lf 761941) (lf 1108013062084804712) (lf 761941) (lf 761941)) (node (lf 136905641238745) (lf 129754720993328) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7453250302387237781643) (lf 13690847308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 9372026976508780085344) (lf 1400987) (lf 1400987)) (node (lf 7449927751) (lf 135249057988616) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 1071984269159415912) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 1008911876090232872) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 1044920335231418382) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 972859992816402452) (lf 139104396091565) (lf 139104396091565)) (lf 3490145)) (node (node (lf 1417261) (lf 8855301942174068244526) (lf 1417261) (lf 1417261)) (node (lf 16309182611) (lf 108862053597232) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867061) (lf 127553416003606) (lf 68727597867061) (lf 68727597867061)) (lf 16912449571))) (node (node (node (lf 2483200005) (lf 117659421818926) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 1144024264971288648) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 8559919828922833928200) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 1769520) (lf 2056427) (lf 2056427))) (node (node (lf 43433863536647) (lf 15033172052) (lf 43433863536647) (lf 43433863536647)) (node (lf 12953559213) (lf 1130512367248523272) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 118756651696140) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 1351717) (lf 136347495596072) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 747682760361295894) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291535) (lf 118759605043220) (lf 69826438291535) (lf 69826438291535)) (lf 3285391)) (node (node (lf 1062944631225090188) (lf 9372026949020989390894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 138001998348358) (lf 122610110881991) (lf 122610110881991)) (node (lf 1117027414004498612) (lf 11006246948) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 783720904101576748))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 9150666036628746534988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 747672308155727880) (lf 1925349) (lf 1925349)) (node (lf 140204310388927) (lf 1062977067757174888) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 139654083887216) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 698139315498287116) (lf 12819292335) (lf 12819292335)) (node (lf 1117024664621465828) (lf 828752500919402510) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)) (node (node (lf 56628540203047) (lf 9371729710346070769708) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480331) (lf 891802896575283236) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946281) (lf 7305649325995941199894) (lf 62129856946281) (lf 62129856946281)) (lf 3441021)) (node (node (lf 1071961176664260774) (lf 1116991671688134708) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136904298930377) (lf 1044943975603830854) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672243) (lf 14496858148) (lf 140204444672243) (lf 140204444672243)) (lf 1116991674574110772))) (node (node (node (lf 1122313) (lf 12885590080) (lf 1122313) (lf 1122313)) (node (lf 1007677) (lf 1135043453861691470) (lf 1007677) (lf 1007677)) (node (lf 7852564517) (lf 12349145096) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 129755660517446) (lf 3383707) (lf 3383707))) (node (node (lf 5838659603) (lf 900815587817930792) (lf 5838659603) (lf 5838659603)) (node (lf 15369609417) (lf 1071941932861472780) (lf 15369609417) (lf 15369609417)) (node (lf 68727060930661) (lf 1071957875914293262) (lf 68727060930661) (lf 68727060930661)) (lf 3244369)) (node (node (lf 57727112241161) (lf 1144008871808450604) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 137999850012710) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990184) (lf 10066722838) (lf 132507124990184) (lf 132507124990184)) (lf 12215148598)) (node (node (lf 3691421747) (lf 1080963973643878454) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 135250333057104) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 1071957877524906022) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 12885426216)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (node (lf 103916265447589) (lf 8855401031261475225664) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305037) (lf 1130537662727225452) (lf 15101305037) (lf 15101305037)) (node (lf 1121531563521933528) (lf 118760543928368) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5167489029) (lf 131955086458956) (lf 5167489029) (lf 5167489029)) (node (lf 1548349) (lf 698134917183275016) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 738667307924226060) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 15973679214) (lf 3522845) (lf 3522845))) (node (node (lf 156136825651212) (lf 1080973869248479272) (lf 156136825651212) (lf 156136825651212)) (node (lf 126457260597382) (lf 16845488142) (lf 126457260597382) (lf 126457260597382)) (node (lf 130307497500845) (lf 738671705970737172) (lf 130307497500845) (lf 130307497500845)) (lf 3228003)) (node (node (lf 26941055082509) (lf 9371846805035894243374) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456545771540) (lf 14496784432) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 112434676557187077582389300) (lf 135249997512726) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 17046683715))) (node (node (node (lf 10000375941) (lf 138550143057966) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503480342) (lf 1008918473160114252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1585320401457348688) (lf 6124985639985762959368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 15972810800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1216014783430647814) (lf 17046683732) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16980091053) (lf 138003205914632) (lf 16980091053) (lf 16980091053)) (node (lf 108807456308923179341512744) (lf 1062968268711362572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211569)) (node (node (lf 88255274414891845003001860) (lf 1117010363385823272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906121) (lf 1130512368188047382) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735783) (lf 8560181044298291658772) (lf 140203907735783) (lf 140203907735783)) (lf 3195253)) (node (node (lf 26941189349415) (lf 7527172400960118521908) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415255) (lf 127555698122856) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511283) (lf 1062950678135930916) (lf 69827109511283) (lf 69827109511283)) (lf 1008900885470511148))) (node (node (node (lf 4765048839) (lf 112162400469046) (lf 4765048839) (lf 4765048839)) (node (lf 9076653868811560468630) (lf 131948912214094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (node (lf 1148555359906676926) (lf 15839199340) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 172051) (lf 783720896249823272) (lf 172051) (lf 172051)) (node (lf 1441187619047702576) (lf 747682759690207244) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117024664621449416) (lf 8781388847497343172622) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506497)) (node (node (lf 100617059360903) (lf 819749695416352812) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832738445) (lf 1062939682415673380) (lf 14832738445) (lf 14832738445)) (node (lf 62129856913457) (lf 747680004737122326) (lf 62129856913457) (lf 62129856913457)) (lf 3359103)) (node (node (lf 26941189365801) (lf 9371909858729212428340) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867454570696) (lf 1130537660177088582) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672215) (lf 127554355527716) (lf 140204444672215) (lf 140204444672215)) (lf 1144014371850010678))) (node (node (node (lf 4899020805) (lf 136352327729216) (lf 4899020805) (lf 4899020805)) (node (lf 1564861) (lf 1144031961552699476) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 127557845188688) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145159) (lf 1135002771930857512) (lf 118209782145159) (lf 118209782145159)) (node (lf 13691846788) (lf 1107970729880502284) (lf 13691846788) (lf 13691846788)) (node (lf 68726792233005) (lf 1044913185855504398) (lf 68726792233005) (lf 68726792233005)) (lf 3539285)) (node (node (lf 57727649128457) (lf 9150548925446248644652) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418185) (lf 1130531060959739942) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 1044936278686892054) (lf 7986913395) (lf 7986913395)) (lf 13690830915)) (node (node (lf 12148170899) (lf 9371909859828724056118) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 127557845606504) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 1044926379995037734) (lf 2039929) (lf 2039929)) (lf 688168)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 134702322458773) (lf 9298239982621621616704) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911)) (node (lf 1121530463204868280) (lf 14496170032) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 13758472331) (lf 688206) (lf 13758472331) (lf 13758472331)) (node (lf 8389140541) (lf 1130493675550572552) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 8560027917512914272268) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 130857722298476) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 1135019264605519912) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 891797948303196180) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855504637150434525356) (lf 972868788909555732) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178857)) (node (node (lf 90673421238059478307651620) (lf 1116988373153202222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426781003847) (lf 129752774836272) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576181) (lf 972868789983297572) (lf 139104664576181) (lf 139104664576181)) (lf 100066497314856))) (node (node (node (lf 1220741) (lf 109963242962996) (lf 1220741) (lf 1220741)) (node (lf 135802505339063) (lf 1008918473160163404) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556802128) (lf 8559955857719852957704) (lf 193520556802128) (lf 193520556802128)) (node (lf 1139548160517701820) (lf 1044943977549987910) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 9597722761) (lf 138552827412566) (lf 9597722761) (lf 9597722761)) (node (lf 4362592303) (lf 1071941932593037320) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803303) (lf 5534689832924518449166) (lf 136905372803303) (lf 136905372803303)) (lf 3309875)) (node (node (lf 810742502000967812) (lf 1117024657037197352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 1107970730551590934) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 1098997066267262996) (lf 140203773452463) (lf 140203773452463)) (lf 3424633)) (node (node (lf 61026049810471) (lf 98961684283444) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 138004682702958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511255) (lf 8560181053094384680996) (lf 69827109511255) (lf 69827109511255)) (lf 810743601377476654))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (node (lf 136902151184565) (lf 1080981565829988430) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990819) (lf 1044909887320358920) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1062958370958999622) (lf 3227907) (lf 3227907))) (node (node (lf 5704687637) (lf 94563234840616) (lf 5704687637) (lf 5704687637)) (node (lf 175926223028272) (lf 101165472776204) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906726091) (lf 972868788506902542) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 1035927981531652258) (lf 9371810775139363586092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028331806791) (lf 16845668388) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722499121) (lf 8781397859094644441110) (lf 62129722499121) (lf 62129722499121)) (lf 3506559)) (node (node (lf 62125695688745) (lf 864791189248278582) (lf 62125695688745) (lf 62125695688745)) (node (lf 1007709) (lf 16845946950) (lf 1007709) (lf 1007709)) (node (lf 136905775308983) (lf 118758396264486) (lf 136905775308983) (lf 136905775308983)) (lf 138549404860500))) (node (node (node (lf 13490004101) (lf 13422411848) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 1144037459110920276) (lf 2056381) (lf 2056381)) (node (lf 2007269) (lf 9127460872) (lf 2007269) (lf 2007269)) (node (lf 3162383) (lf 1769552) (lf 3162383) (lf 3162383))) (node (node (lf 963870385950048390) (lf 1008905279020367912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 132507057873069) (lf 1108004265119367182) (lf 132507057873069) (lf 132507057873069)) (lf 3359067)) (node (node (lf 3154485291) (lf 9372062976718496792620) (lf 3154485291) (lf 3154485291)) (node (lf 12396716465226540220488) (lf 1130534359494672422) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880275) (lf 118757322784790) (lf 16577880275) (lf 16577880275)) (lf 1335380)) (node (node (lf 16308920467) (lf 9371846814931498893376) (lf 16308920467) (lf 16308920467)) (node (lf 1663131) (lf 138004682965102) (lf 1663131) (lf 1663131)) (node (lf 206716307161192) (lf 14496874534) (lf 206716307161192) (lf 206716307161192)) (lf 16643981352))))) (node (node (node (node (node (lf 90119) (lf 100067101294636) (lf 90119) (lf 90119)) (node (lf 11363464594523139899412) (lf 105558754050112) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456473) (lf 12348686384) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624254603) (lf 136352864600136) (lf 13624254603) (lf 13624254603)) (node (lf 1466539) (lf 9298276023513268551766) (lf 1466539) (lf 1466539)) (node (lf 7986815079) (lf 9003074032256896827400) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 15972810832) (lf 3424537) (lf 3424537))) (node (node (lf 18790662152) (lf 1080963973643681832) (lf 18790662152) (lf 18790662152)) (node (lf 98531217785703672605851654) (lf 1130512367651176462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823949) (lf 675621311187435540) (lf 132507057823949) (lf 132507057823949)) (lf 3408225)) (node (node (lf 11745452171) (lf 7896026214343152943150) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 16845684774) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867123) (lf 14496743446) (lf 68727597867123) (lf 68727597867123)) (lf 15033172035))) (node (node (node (lf 2483101701) (lf 112161863598126) (lf 2483101701) (lf 2483101701)) (node (lf 9002857884217955877012) (lf 1117002666804363336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523604055) (lf 16375832692) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 129756868476976) (lf 2072827) (lf 2072827))) (node (node (lf 918828891447050372) (lf 16912449614) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 101165472743432) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 9395634188) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 1368227) (lf 138546787237928) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 1071941933398343700) (lf 15638012103) (lf 15638012103)) (node (lf 69826572574767) (lf 1044916484390125588) (lf 69826572574767) (lf 69826572574767)) (lf 3359083)) (node (node (lf 130303739076749) (lf 9150593962542034059310) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 1269808) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 891802890870849572) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 136350381572136))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322663) (lf 9298122895628379537484) (lf 135802505322663) (lf 135802505322663)) (node (lf 843811) (lf 972867688592605192) (lf 843811) (lf 843811)) (node (lf 14093884496544902398014) (lf 134154915610740) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (node (lf 12953575607) (lf 10402988040) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899593) (lf 82472901722126) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)) (node (node (lf 30239724216359) (lf 7895990184446622285868) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 90170355744804) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144046262788341934) (lf 134150351650836) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3375485)) (node (node (lf 131404458746023) (lf 963869282075836468) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709622509769) (lf 138001997496390) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 1062968270321975332) (lf 69826975162423) (lf 69826975162423)) (lf 98966985932852))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (node (lf 136352328261812) (lf 1117024657037197390) (lf 136352328261812) (lf 136352328261812)) (node (lf 7047258149) (lf 1044936277747367944) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 14497136710) (lf 3482023) (lf 3482023))) (node (node (lf 12080816260) (lf 1135001672419213352) (lf 12080816260) (lf 12080816260)) (node (lf 581699) (lf 1044920335097200652) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 9529851918) (lf 68727060930667) (lf 68727060930667)) (lf 3457357)) (node (node (lf 57727112241189) (lf 963864884029276204) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 891803996086911014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 118757322522646) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 11544059948)) (node (node (lf 62126769446953) (lf 918834384776822838) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810635) (lf 130852286480464) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 101166210482214) (lf 140204310192311) (lf 140204310192311)) (lf 11677319208)))) (node (node (node (node (lf 1204357) (lf 11543363628) (lf 1204357) (lf 1204357)) (node (lf 134702591025331) (lf 1144019866924728384) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369933) (lf 15570526312) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 130854232637488) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155085) (lf 13690896460) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 9298276029010826690656) (lf 2056363) (lf 2056363)) (node (lf 7449927719) (lf 828743704692031500) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 1108013066178445416) (lf 3440925) (lf 3440925))) (node (node (lf 156134677839884) (lf 109956397858856) (lf 156134677839884) (lf 156134677839884)) (node (lf 118210990497927) (lf 1071941932995690510) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057627309) (lf 8559964871516177481748) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)) (node (node (lf 26941055131685) (lf 900815588220796974) (lf 26941055131685) (lf 26941055131685)) (node (lf 133055269986450) (lf 138001997414448) (lf 133055269986450) (lf 133055269986450)) (node (lf 66528306044981) (lf 129752439291926) (lf 66528306044981) (lf 66528306044981)) (lf 16912769148))) (node (node (node (lf 9463472261) (lf 123156980039726) (lf 9463472261) (lf 9463472261)) (node (lf 11437260579116744491030) (lf 9372081006510169096264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114587351) (lf 8707493781512778776584) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 1062977062656868400) (lf 2072701) (lf 2072701))) (node (node (lf 1215997189164187654) (lf 16107044948) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980123837) (lf 85221278613512) (lf 16980123837) (lf 16980123837)) (node (lf 66528037642281) (lf 1062926485121794060) (lf 66528037642281) (lf 66528037642281)) (lf 3457325)) (node (node (lf 29140078370853) (lf 138546787287080) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143177) (lf 1130494776001740822) (lf 15638143177) (lf 15638143177)) (node (lf 69826438094895) (lf 1098979474081218580) (lf 69826438094895) (lf 69826438094895)) (lf 3408241)) (node (node (lf 1062952877763674252) (lf 864790090139303988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122610110881943) (lf 12349300816) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 891813892295540772) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 810742501865848876))) (node (node (node (lf 4764852231) (lf 139650057355316) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925142) (lf 9372062994310682837068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 828753600028393480) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678942) (lf 1071984267011932264) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1130484879725854732) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110461640) (lf 7305649321597894688782) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 810742496564248620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980237) (lf 1130512369127571492) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946257) (lf 972867689532129302) (lf 62129856946257) (lf 62129856946257)) (lf 3473789)) (node (node (lf 1071952929991475342) (lf 1135006070466052148) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159866687688) (lf 1130531063107223622) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775538391) (lf 8707908128071660404772) (lf 136905775538391) (lf 136905775538391)) (lf 1135006073083625524))) (node (node (node (lf 2751537159) (lf 117660629778496) (lf 2751537159) (lf 2751537159)) (node (lf 516147) (lf 1144052852273938510) (lf 516147) (lf 516147)) (node (lf 15906709733) (lf 891787498379329544) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 130855172161606) (lf 3178761) (lf 3178761))) (node (node (lf 3691175943) (lf 95662746484776) (lf 3691175943) (lf 3691175943)) (node (lf 13758963845) (lf 1130534357749841932) (lf 13758963845) (lf 13758963845)) (node (lf 68727060930637) (lf 891790796914212878) (lf 68727060930637) (lf 68727060930637)) (lf 3293521)) (node (node (lf 26940786647049) (lf 1008900880974118956) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 118758397141030) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175186156) (lf 891813891356016662) (lf 16175186156) (lf 16175186156)) (lf 12886237248)) (node (node (lf 3691405331) (lf 1135007169977630774) (lf 3691405331) (lf 3691405331)) (node (lf 1827019) (lf 138005219033168) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 12349390886) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13422362664)))) (node (node (node (node (lf 1335431) (lf 131952938975276) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 9371909865326282195008) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980386013) (lf 15838961772) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933496) (lf 1044943972181000240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5167751181) (lf 136353133035596) (lf 5167751181) (lf 5167751181)) (node (lf 4362575925) (lf 1130484879457419272) (lf 4362575925) (lf 4362575925)) (node (lf 16040927463) (lf 828752500785184780) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 129757942218856) (lf 3178789) (lf 3178789))) (node (node (lf 1843393) (lf 1117002666804314152) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789254) (lf 738675560972320788) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127393965) (lf 828752501322055700) (lf 139104127393965) (lf 139104127393965)) (lf 3260771)) (node (node (lf 59926672416805) (lf 963865983540903982) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879316) (lf 16846094384) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434528969722038816768052) (lf 747687701318516772) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 94568939094056))) (node (node (node (lf 11074117765) (lf 139649654702126) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 1080976068271784012) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818524) (lf 666607514862911496) (lf 193520556818524) (lf 193520556818524)) (node (lf 1139548161054703836) (lf 16509747248) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11745222795) (lf 123159664394326) (lf 11745222795) (lf 11745222795)) (node (lf 1135012671898681516) (lf 1044920334828765192) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 108807751456828358694338600) (lf 14496661516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244337)) (node (node (lf 99517413499013) (lf 1080987063388209192) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874296258696) (lf 85222218137622) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192058031) (lf 108861583835156) (lf 132507192058031) (lf 132507192058031)) (lf 3277173)) (node (node (lf 26941189316623) (lf 900818886755680308) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116164807) (lf 138004280049768) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440377431) (lf 1071957877390688292) (lf 66528440377431) (lf 66528440377431)) (lf 1080958479508570156))) (node (node (node (lf 9597689991) (lf 12214452278) (lf 9597689991) (lf 9597689991)) (node (lf 106115288719541) (lf 136347495596110) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 15973417070) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 434197) (lf 819749693805658152) (lf 434197) (lf 434197)) (node (lf 1441187619047702576) (lf 1130494775330652172) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449976939) (lf 9076536752677232869390) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480269) (lf 1071946881670430756) (lf 15906480269) (lf 15906480269)) (node (lf 62129856716849) (lf 828753600967917590) (lf 62129856716849) (lf 62129856716849)) (lf 3383707)) (node (node (lf 35737416622125) (lf 9150593965840568942644) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007624) (lf 1107994370387132486) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204444672183) (lf 101166210220070) (lf 140204444672183) (lf 140204444672183)) (lf 1080976071694614604))) (node (node (node (lf 4899282953) (lf 138551351017536) (lf 4899282953) (lf 4899282953)) (node (lf 1548467) (lf 1080987063388209236) (lf 1548467) (lf 1548467)) (node (lf 16443613413) (lf 118756383260680) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 129756868477008) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 900818886352863272) (lf 100065692762246) (lf 100065692762246)) (node (lf 125358017413252) (lf 10403020812) (lf 125358017413252) (lf 125358017413252)) (node (lf 110016382146554406048989228) (lf 9530114062) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359063)) (node (node (lf 10920940892388331929636) (lf 9371909854331165917228) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 62128917192781) (lf 1062940781927301158) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896947) (lf 12349259798) (lf 7986896947) (lf 7986896947)) (lf 1335374)) (node (node (lf 16308936883) (lf 9298167919530025418806) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 138004280311912) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 11140726822) (lf 66528440393833) (lf 66528440393833)) (lf 14362001448)))) (node (node (node (node (lf 729663413244969092) (lf 98967723868206) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 6936804533563976614036) (lf 918844280381472840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338135) (lf 15973179502) (lf 6510338135) (lf 6510338135)) (node (lf 2056315) (lf 127550328799280) (lf 2056315) (lf 2056315))) (node (node (lf 112711552835723) (lf 14362001486) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 16577847527) (lf 90169349013516) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 135255768875116) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 5637783592) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1130512368053829652) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 8560036929110215540756) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211625)) (node (node (lf 90673421238059478307651596) (lf 1135002771931119662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65427317907527) (lf 138004547862576) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069)) (lf 109962102112296))) (node (node (node (lf 1351813) (lf 112162266251316) (lf 1351813) (lf 1351813)) (node (lf 101717107859607) (lf 1117004865827668044) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321433) (lf 8707538817509052563464) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 14497022032) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1171597) (lf 139652339056726) (lf 1171597) (lf 1171597)) (node (lf 8523358271) (lf 1130534357481406472) (lf 8523358271) (lf 8523358271)) (node (lf 132506789404873) (lf 6051207674188580175886) (lf 132506789404873) (lf 132506789404873)) (lf 3391797)) (node (node (lf 1026919682631049378) (lf 1135039055815114792) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 10403102742) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788374758) (lf 14496727060) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3449251)) (node (node (lf 61026049777679) (lf 963869282075787316) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 135252279517302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511223) (lf 8707755005684329529380) (lf 69827109511223) (lf 69827109511223)) (lf 819750800632234030))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (node (lf 105565532897460) (lf 1144031961552699470) (lf 105565532897460) (lf 105565532897460)) (node (lf 1089999768121016482) (lf 9127198728) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293443) (lf 1071965570347958342) (lf 3293443) (lf 3293443))) (node (node (lf 98966046916740) (lf 94563637493800) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223011888) (lf 138001058463756) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040943819) (lf 91268994875406) (lf 16040943819) (lf 16040943819)) (lf 3227975)) (node (node (lf 1035923583015338118) (lf 900814488709169196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523106831) (lf 91269867372582) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 91269531746326) (lf 62129454063665) (lf 62129454063665)) (lf 3539327)) (node (node (lf 62126769446959) (lf 900819986267308086) (lf 62126769446959) (lf 62126769446959)) (node (lf 778323) (lf 14496784464) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 1044926379994775590) (lf 140204310421719) (lf 140204310421719)) (lf 1117010366271782998))) (node (node (node (lf 109960357789828) (lf 13422461000) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564851) (lf 1117024657037197396) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 1044953869933412360) (lf 16443547813) (lf 16443547813)) (node (lf 3211535) (lf 1062977062656868432) (lf 3211535) (lf 3211535))) (node (node (lf 117659959222406) (lf 1116991671687872552) (lf 117659959222406) (lf 117659959222406)) (node (lf 47834058006599) (lf 747682759824424974) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127639757) (lf 14496677902) (lf 139104127639757) (lf 139104127639757)) (lf 3391835)) (node (node (lf 7181033515) (lf 8264952088618760306734) (lf 7181033515) (lf 7181033515)) (node (lf 12396716473473078771788) (lf 1130537658029604902) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577880243) (lf 1044917583902015510) (lf 16577880243) (lf 16577880243)) (lf 688195)) (node (node (lf 8929043885775664726162) (lf 918839882334961728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956932425629850) (lf 138005085618292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 206716307144808) (lf 8707908129171172032550) (lf 206716307144808) (lf 206716307144808)) (lf 16912449576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564659515436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785684) (lf 963875879145553984) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 794717) (lf 1071984265065775208) (lf 794717) (lf 794717)) (node (lf 136905775456441) (lf 14497022000) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476787339) (lf 138551887888456) (lf 11476787339) (lf 11476787339)) (node (lf 1466523) (lf 9372081014206750490710) (lf 1466523) (lf 1466523)) (node (lf 7047274567) (lf 130851011411976) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 16375513168) (lf 3490073) (lf 3490073))) (node (node (lf 18790645768) (lf 900825483422728232) (lf 18790645768) (lf 18790645768)) (node (lf 98531217821732469624815622) (lf 85221681266702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 7305586274501646270484) (lf 132507057823917) (lf 132507057823917)) (lf 3440993)) (node (node (lf 15772016811) (lf 9297978763947629002798) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 12349300784) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159669) (lf 8707908120375079010326) (lf 66528306159669) (lf 66528306159669)) (lf 16107462768))) (node (node (node (lf 1409392645) (lf 11677581358) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 1080973869248577608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604047) (lf 16846323828) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 130856380121136) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 17046683726) (lf 1171471) (lf 1171471)) (node (lf 1024061) (lf 138001058430984) (lf 1024061) (lf 1024061)) (node (lf 15503777959) (lf 8707754992490189996044) (lf 15503777959) (lf 15503777959)) (lf 3457321)) (node (node (lf 1400995) (lf 139646433083432) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 16845537300) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 1071938082557001748) (lf 62129856700463) (lf 62129856700463)) (lf 3457387)) (node (node (lf 846771849111306380) (lf 9298167915131978907694) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804250415315) (lf 2056240) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 118758262046756) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 138549404860456))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (node (lf 135801968320663) (lf 9371909871923351961676) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 135254427238518) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (node (lf 12953575599) (lf 16845438984) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803273) (lf 6125057700878335901710) (lf 136905372803273) (lf 136905372803273)) (lf 3359035)) (node (node (lf 56628003282983) (lf 8855220876281263800364) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124504285802504266) (lf 137999715532836) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1144045712696983726) (lf 6125057705276382412822) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3391869)) (node (node (lf 131403384938639) (lf 1008905279020630068) (lf 131403384938639) (lf 131403384938639)) (node (lf 136904298930391) (lf 118760544624710) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975031351) (lf 1071975469576732708) (lf 69826975031351) (lf 69826975031351)) (lf 963869287243235380))) (node (node (node (lf 13356032135) (lf 112163071557696) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 1135039055815114830) (lf 516157) (lf 516157)) (node (lf 7852630117) (lf 1062950676256882696) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 8707908146763358076998) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1144008871808172072) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 62129722712141) (lf 101164599869454) (lf 62129722712141) (lf 62129722712141)) (lf 3359055)) (node (node (lf 26940786663433) (lf 1080958476085739564) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 1130512369261789222) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 1044917583901753366) (lf 132507192107241) (lf 132507192107241)) (lf 11678277678)) (node (node (lf 11216124826914795126824) (lf 8855355989767643299894) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2056413) (lf 138004682096720) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 1044936279760633894) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 12080021544)))) (node (node (node (node (lf 1335429) (lf 11543412780) (lf 1335429) (lf 1335429)) (node (lf 134702322573477) (lf 963875879145603136) (lf 134702322573477) (lf 134702322573477)) (node (lf 761933) (lf 16846225512) (lf 761933) (lf 761933)) (node (lf 136905641107641) (lf 1507376) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3020005387) (lf 117661435084876) (lf 3020005387) (lf 3020005387)) (node (lf 2056347) (lf 9372063005305799114848) (lf 2056347) (lf 2056347)) (node (lf 7986798663) (lf 82472767504396) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 15571026024) (lf 3473693) (lf 3473693))) (node (node (lf 156136825323532) (lf 109956800512040) (lf 156136825323532) (lf 156136825323532)) (node (lf 126458200129735) (lf 1130534357884059662) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127590605) (lf 82473304375316) (lf 139104127590605) (lf 139104127590605)) (lf 3539297)) (node (node (lf 24741897609229) (lf 8855337970971087274030) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 10402529328) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 130851950936086) (lf 66528305913909) (lf 66528305913909)) (lf 16912449603))) (node (node (node (lf 11074084997) (lf 131953073193006) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 112155823816780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 828740405888663560) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675216444) (lf 15570108464) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1216014781350232070) (lf 16643981396) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12685058221) (lf 137997836746760) (lf 12685058221) (lf 12685058221)) (node (lf 108807751488355205487820872) (lf 9395896332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359023)) (node (node (lf 88253503491431971867082756) (lf 139646433132584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270217) (lf 85222217875478) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735787) (lf 12349243412) (lf 140203907735787) (lf 140203907735787)) (lf 3457393)) (node (node (lf 1062952877763625100) (lf 7896071253637961613364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804250415303) (lf 14497022107) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 118759605174308) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 819749701120606252))) (node (node (node (lf 2617434119) (lf 105565330604086) (lf 2617434119) (lf 2617434119)) (node (lf 9076626847213796245654) (lf 117653516222542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876131) (lf 972868788104249352) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678910) (lf 1099005864776204392) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 698140415009931276) (lf 17114325167) (lf 17114325167)) (node (lf 1117020816129425608) (lf 972867688995258382) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 7896017206044386557996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 118758262923300) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 8560027923010472411158) (lf 62129856946225) (lf 62129856946225)) (lf 3506557)) (node (node (lf 1071961176664260750) (lf 8855401024664405458996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354476007638) (lf 1071965573368102982) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775538359) (lf 8781695104366632828964) (lf 136905775538359) (lf 136905775538359)) (lf 963870386754863158))) (node (node (node (lf 4899020807) (lf 123158187999296) (lf 4899020807) (lf 4899020807)) (node (lf 417835) (lf 1080981565829988436) (lf 417835) (lf 417835)) (node (lf 16443580645) (lf 972886380290555912) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 134153707094086) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 1008901980485435432) (lf 5838921751) (lf 5838921751)) (node (lf 15369576581) (lf 1098963530625744908) (lf 15369576581) (lf 15369576581)) (node (lf 68727060930605) (lf 972886380693209102) (lf 68727060930605) (lf 68727060930605)) (lf 3391829)) (node (node (lf 57727649128485) (lf 1080958476085788716) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192783) (lf 138003206160422) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186152) (lf 101165136740374) (lf 16175186152) (lf 16175186152)) (lf 12885450816)) (node (node (lf 92487031301390908245950482) (lf 1008906378532257846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056415) (lf 1269840) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 8560181054193896308774) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 13690830888)))) (node (node (node (node (lf 1204363) (lf 136350985551916) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 8855446067257749012544) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 16846258284) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521802424) (lf 1062958370958917680) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9887797121270128132100) (lf 138552156323916) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575917) (lf 698140414741495816) (lf 4362575917) (lf 4362575917)) (node (lf 16577798375) (lf 7305649320498383061004) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 130857453863016) (lf 3195173) (lf 3195173))) (node (node (lf 1835200) (lf 1144024264971190312) (lf 1835200) (lf 1835200)) (node (lf 126458200121478) (lf 1130494775867523092) (lf 126458200121478) (lf 126458200121478)) (node (lf 9298240007368016167116) (lf 972867689397911572) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309923)) (node (node (lf 59926672416781) (lf 1008901980485697582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287651155091476) (lf 127553751547952) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139104933028083) (lf 828753601907441700) (lf 139104933028083) (lf 139104933028083)) (lf 95668450738216))) (node (node (node (lf 1155205) (lf 100067638165556) (lf 1155205) (lf 1155205)) (node (lf 135802102669491) (lf 1144026463994495052) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348688) (lf 7305577260705321746440) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054703804) (lf 108863999836230) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487591464) (lf 8707908114877520871436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309873)) (node (node (lf 125906229502117) (lf 1135030259721961512) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1044920335768289302) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735727) (lf 1044916484390387732) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)) (node (node (lf 61026184060967) (lf 900818887158333492) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804653068487) (lf 138004548485228) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440377399) (lf 12349374500) (lf 66528440377399) (lf 66528440377399)) (lf 1116987276527599660))) (node (node (node (lf 10134560903) (lf 12214501430) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297269) (lf 138546787287118) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990891) (lf 101164196954120) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 16376070260) (lf 3195139) (lf 3195139))) (node (node (lf 696341) (lf 900814488306286632) (lf 696341) (lf 696341)) (node (lf 175926223028284) (lf 85221546786828) (lf 175926223028284) (lf 175926223028284)) (node (lf 109412288176133265261412394) (lf 90169483231246) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3547567)) (node (node (lf 127005338427527) (lf 7896071249239915102252) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062970472097464460) (lf 1107975678689460260) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 7305658333195195957270) (lf 62129722695761) (lf 62129722695761)) (lf 3408255)) (node (node (lf 62125695688749) (lf 9298167918430513791028) (lf 62125695688749) (lf 62125695688749)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333)) (node (lf 136905775440087) (lf 891803990382477350) (lf 136905775440087) (lf 136905775440087)) (lf 117658683621454))) (node (node (node (lf 9740205152082650513412) (lf 139650862661696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548459) (lf 1117015860944044116) (lf 1548459) (lf 1548459)) (node (lf 1941733) (lf 1062924286098538504) (lf 1941733) (lf 1941733)) (node (lf 3195149) (lf 130856380121168) (lf 3195149) (lf 3195149))) (node (node (lf 117657878806662) (lf 98961684070440) (lf 117657878806662) (lf 117657878806662)) (node (lf 15302459524) (lf 16845471756) (lf 15302459524) (lf 15302459524)) (node (lf 139104396091627) (lf 1044953870336065550) (lf 139104396091627) (lf 139104396091627)) (lf 3490135)) (node (node (lf 10920940888539839889416) (lf 9150666019036560490540) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 101553901350691461298487368) (lf 1130533259983028262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577896691) (lf 891795194960723990) (lf 16577896691) (lf 16577896691)) (lf 639043)) (node (node (lf 12282388627) (lf 9371954895824997842998) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 138004548747372) (lf 1728667) (lf 1728667)) (node (lf 206716307161204) (lf 1044953871946678310) (lf 206716307161204) (lf 206716307161204)) (lf 15033172008)))) (node (node (node (node (lf 1089541) (lf 100067235512366) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759972) (lf 918844280784126024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338127) (lf 16846274670) (lf 6510338127) (lf 6510338127)) (node (lf 1024123) (lf 129749620490288) (lf 1024123) (lf 1024123))) (node (node (lf 11610988677) (lf 15033172046) (lf 11610988677) (lf 11610988677)) (node (lf 499765) (lf 1130494775062216712) (lf 499765) (lf 499765)) (node (lf 16040911047) (lf 891789696731316236) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 352291) (lf 117653516173352) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 85222083919892) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 101165002260500) (lf 1957999) (lf 1957999)) (lf 3228009)) (node (node (lf 90673421238057828838834188) (lf 1144009971320078382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426780905495) (lf 130852286480432) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028021) (lf 8707610890496253411364) (lf 139104933028021) (lf 139104933028021)) (lf 112161125400616))) (node (node (node (lf 1105927) (lf 12080234548) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 1144026463994544204) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305049) (lf 82472499068936) (lf 15101305049) (lf 15101305049)) (node (lf 2089087) (lf 127555697705040) (lf 2089087) (lf 2089087))) (node (node (lf 1171593) (lf 131956428636256) (lf 1171593) (lf 1171593)) (node (lf 4228309039) (lf 1130537656016338952) (lf 4228309039) (lf 4228309039)) (node (lf 136904835915977) (lf 675618012652552206) (lf 136904835915977) (lf 136904835915977)) (lf 3424565)) (node (node (lf 1026915284114751620) (lf 1144046255204073512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246155) (lf 16845553686) (lf 15772246155) (lf 15772246155)) (node (lf 9372026984762366017710) (lf 8707908119275567382548) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539321)) (node (node (lf 91276186993368266130636814) (lf 1008905279020580916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076770979996205891734) (lf 138005219573878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440148023) (lf 108862657576996) (lf 66528440148023) (lf 66528440148023)) (lf 900815593925050414))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (node (lf 1116998273120780468) (lf 1080987063388209230) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 13288210502) (lf 3326211) (lf 3326211))) (node (node (lf 10000416900) (lf 1008900880973791272) (lf 10000416900) (lf 10000416900)) (node (lf 12953575609) (lf 891797947766325260) (lf 12953575609) (lf 12953575609)) (node (lf 16040943787) (lf 118756785651726) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 1035927981061849222) (lf 900814489111822380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806735) (lf 137999849750566) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510992464) (lf 101165136478230) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1335363)) (node (node (lf 35737416605737) (lf 8855337975369133785142) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765696389844770111562) (lf 16846094416) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421687) (lf 1107976775717486630) (lf 140204310421687) (lf 140204310421687)) (lf 1135024764781297750))) (node (node (node (lf 1006739467) (lf 117661166649416) (lf 1006739467) (lf 1006739467)) (node (lf 1564843) (lf 1144052852273938516) (lf 1564843) (lf 1564843)) (node (lf 1876133) (lf 14496628744) (lf 1876133) (lf 1876133)) (node (lf 3244303) (lf 1071984262045827152) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 1135006070465789992) (lf 1543675913) (lf 1543675913)) (node (lf 56630687948871) (lf 85221681004558) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639725) (lf 127552879132686) (lf 139104127639725) (lf 139104127639725)) (lf 3473755)) (node (node (lf 11745468587) (lf 7379517380278345973806) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078771784) (lf 1107976778201088038) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16309182643) (lf 1071939182068891670) (lf 16309182643) (lf 16309182643)) (lf 14362632278)) (node (node (lf 1482805) (lf 7896125303430559924288) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 138005219836022) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 127554489745446) (lf 136905775554793) (lf 136905775554793)) (lf 17046683688))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (node (lf 11363716799950764670996) (lf 1080969471202017344) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (node (lf 136905775325369) (lf 127555697705008) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13624270987) (lf 139651399532616) (lf 13624270987) (lf 13624270987)) (node (lf 2056371) (lf 9298240000213807661152) (lf 2056371) (lf 2056371)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 16509747280) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 105558351282216) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768159698950) (lf 118757658837006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091597) (lf 675621313334919188) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)) (node (node (lf 8633859947400709554314) (lf 8265006131814288850990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 16845832240) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867093) (lf 8781695096670051434518) (lf 68727597867093) (lf 68727597867093)) (lf 16644333688))) (node (node (node (lf 2483134469) (lf 11677630510) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 1135017065582329928) (lf 1499191) (lf 1499191)) (node (lf 15101321431) (lf 16846340214) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 135254426697776) (lf 2056435) (lf 2056435))) (node (node (lf 43433863536651) (lf 14362001492) (lf 43433863536651) (lf 43433863536651)) (node (lf 12953559221) (lf 891797947497889800) (lf 12953559221) (lf 12953559221)) (node (lf 9076870068535266164902) (lf 108861046964236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506473)) (node (node (lf 1466531) (lf 131948912214056) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 9932505108) (lf 69826438324271) (lf 69826438324271)) (lf 3244397)) (node (node (lf 1062952877763674276) (lf 9371954891426951331886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311441748119) (lf 108864000450630) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135043461982863540) (lf 1044925280483147812) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 139648916504616))) (node (node (node (lf 1543626759) (lf 136351522422836) (lf 1543626759) (lf 1543626759)) (node (lf 7010591510958326464662) (lf 9150593979034708475980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 1769656) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (node (lf 17114341567) (lf 698136016963354636) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052579048063176) (lf 738668407435853838) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391803)) (node (node (lf 30239724199943) (lf 9297942734051098345516) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939109294114947084) (lf 101166076878884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 738672805482364950) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 855780147877691534) (lf 1080962874132299828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136903762043081) (lf 138003206422598) (lf 136903762043081) (lf 136903762043081)) (node (lf 113038991888536552793096246) (lf 1108004266595762212) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1080962877555081268))) (node (node (node (lf 7305658333200028598407) (lf 12885540928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499763) (lf 1144046255204073550) (lf 499763) (lf 499763)) (node (lf 7315693605) (lf 1071957875511640072) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567))) (node (node (lf 3691175955) (lf 819750793317302312) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 1062934733606715404) (lf 680003) (lf 680003)) (node (lf 68726792478765) (lf 118759604994062) (lf 68726792478765) (lf 68726792478765)) (lf 3178833)) (node (node (lf 57727649128487) (lf 1116987273641574444) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412365) (lf 91269867634726) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990184) (lf 1071939182068629526) (lf 132507124990184) (lf 132507124990184)) (lf 12080930868)) (node (node (lf 1466419) (lf 100061195911222) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 138005084799056) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 1062950678270148646) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 12214255656)))) (node (node (node (node (lf 1138823) (lf 117659287601196) (lf 1138823) (lf 1138823)) (node (lf 134702322573461) (lf 1080969471202066496) (lf 134702322573461) (lf 134702322573461)) (node (lf 1024093) (lf 1130534364192292972) (lf 1024093) (lf 1024093)) (node (lf 136904835801273) (lf 108857020432432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3020005381) (lf 123158993305676) (lf 3020005381) (lf 3020005381)) (node (lf 9224227824150015983770) (lf 9372081019704308629600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798631) (lf 6125057699778824273932) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 15839461484) (lf 3490077) (lf 3490077))) (node (node (lf 156136825651220) (lf 963880277192015912) (lf 156136825651220) (lf 156136825651220)) (node (lf 117661167575174) (lf 1107970730014720014) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104127590573) (lf 6125057704176870785044) (lf 139104127590573) (lf 139104127590573)) (lf 3195235)) (node (node (lf 59926403964941) (lf 9298059828740921819182) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531287651155091538) (lf 16844980272) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 68727329169461) (lf 134150485868566) (lf 68727329169461) (lf 68727329169461)) (lf 17046986878))) (node (node (node (lf 1122437) (lf 136351119769646) (lf 1122437) (lf 1122437)) (node (lf 11437512780695877238806) (lf 963882476215320652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348688) (lf 6051198663690790535176) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 15838576688) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9961593105863866925062) (lf 16912449620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980091061) (lf 118757658787848) (lf 16980091061) (lf 16980091061)) (node (lf 108807751488355205487820840) (lf 1044953870201847820) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 1080981565829988392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 891797948437413910) (lf 15638012041) (lf 15638012041)) (node (lf 132507192090799) (lf 891794095449096212) (lf 132507192090799) (lf 132507192090799)) (lf 3482023)) (node (node (lf 1433647) (lf 9371810779537410097204) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 16846094520) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1044936279626416164) (lf 2023543) (lf 2023543)) (lf 94568939372588))) (node (node (node (lf 4764917767) (lf 109963377180726) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651826838) (lf 123151745450062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (node (lf 1148555360443547838) (lf 1108013064030961768) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 738675560435449868) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465800) (lf 8560027918612425900046) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 9371756731943835041836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906611405) (lf 1044925283906158628) (lf 15906611405) (lf 15906611405)) (node (lf 62129856913489) (lf 90170020102166) (lf 62129856913489) (lf 62129856913489)) (lf 3539325)) (node (node (lf 1071961176664227982) (lf 9298122882434240004148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354006221000) (lf 1130534361642156102) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672231) (lf 9076843009546522525732) (lf 140204444672231) (lf 140204444672231)) (lf 1116992774085738550))) (node (node (node (lf 2751537157) (lf 131954281152576) (lf 2751537157) (lf 2751537157)) (node (lf 11585104751533025017898) (lf 1135024762163740756) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1908965) (lf 8707754990291166740488) (lf 1908965) (lf 1908965)) (node (lf 3227913) (lf 135253218738246) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 1080959575597105192) (lf 118209782145171) (lf 118209782145171)) (node (lf 15302492360) (lf 1130537656284774412) (lf 15302492360) (lf 15302492360)) (node (lf 62129722466349) (lf 108861181181966) (lf 62129722466349) (lf 62129722466349)) (lf 3424597)) (node (node (lf 57727112224777) (lf 1144008871808499756) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395977) (lf 1044926383417786406) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175169768) (lf 118759605059606) (lf 16175169768) (lf 16175169768)) (lf 13691543628)) (node (node (lf 12282405043) (lf 1144014369366638646) (lf 12282405043) (lf 12282405043)) (node (lf 1826971) (lf 2056272) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 118758396526630) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 639016)))) (node (node (node (node (lf 1335435) (lf 138550008840236) (lf 1335435) (lf 1335435)) (node (lf 134702591025301) (lf 9150666030031676768320) (lf 134702591025301) (lf 134702591025301)) (node (lf 138553499295948) (lf 1108016360619688046) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 13288128560) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11610988683) (lf 139651667968076) (lf 11610988683) (lf 11610988683)) (node (lf 532541) (lf 738675560167014408) (lf 532541) (lf 532541)) (node (lf 15638257863) (lf 972867688861040652) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 135255500439656) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 112155823800360) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 85222083657748) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 8560027921910960783380) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342691)) (node (node (lf 59926403915789) (lf 1080959575597367342) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 138004279394352) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 7305658340891777351716) (lf 136905641320629) (lf 136905641320629)) (lf 98966985670696))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 963882476215369804) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556818512) (lf 666607517010395144) (lf 193520556818512) (lf 193520556818512)) (node (lf 1139548161054572732) (lf 118760544862278) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 95667109314694) (lf 136353804124246) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 108807751488355205353373736) (lf 127552744914956) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277107)) (node (node (lf 125905692565637) (lf 1144037459110920232) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181279307) (lf 1071941933532561430) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 9932767252) (lf 140203773485231) (lf 140203773485231)) (lf 3342711)) (node (node (lf 61026184060943) (lf 918833285667848244) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571270) (lf 130854233006190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511271) (lf 972886382169604132) (lf 69827109511271) (lf 69827109511271)) (lf 1135001675037114412))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184567) (lf 139646433132622) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 118756382998536) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 118760544010310) (lf 3219847) (lf 3219847))) (node (node (lf 5704687637) (lf 918828887084204072) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702576) (lf 137998104920076) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040960235) (lf 747675606690611214) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 819750800901554310) (lf 9298023798844391161900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 11007123492) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695729) (lf 972868789043773462) (lf 62129722695729) (lf 62129722695729)) (lf 3441023)) (node (node (lf 35737416622121) (lf 7527136373262611120182) (lf 35737416622121) (lf 35737416622121)) (node (lf 761939) (lf 13288562758) (lf 761939) (lf 761939)) (node (lf 136905775440055) (lf 91264834207782) (lf 136905775440055) (lf 136905775440055)) (lf 136350381572180))) (node (node (node (lf 13490004103) (lf 112163608428616) (lf 13490004103) (lf 13490004103)) (node (lf 1548443) (lf 1135030259721961556) (lf 1548443) (lf 1548443)) (node (lf 15906676901) (lf 1071931485487497224) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 135254426697808) (lf 3244301) (lf 3244301))) (node (node (lf 117659959222418) (lf 963869282075574312) (lf 117659959222418) (lf 117659959222418)) (node (lf 15302492292) (lf 698140415144149006) (lf 15302492292) (lf 15302492292)) (node (lf 132507057873101) (lf 1071975468100337678) (lf 132507057873101) (lf 132507057873101)) (lf 3539287)) (node (node (lf 1400875) (lf 9298239971626505338924) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292552) (lf 1071947981182058534) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547)) (lf 688163)) (node (node (lf 16308953267) (lf 8855337980866691924032) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 130856380489838) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583272) (lf 1071975469710950438) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 16107044904)))) (node (node (node (node (lf 872488965) (lf 105564793733166) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424759956) (lf 109956800561224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523620447) (lf 1108019659154571380) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 655408) (lf 1040507) (lf 1040507))) (node (node (lf 13758472325) (lf 16107044942) (lf 13758472325) (lf 13758472325)) (node (lf 8389107765) (lf 85221278351368) (lf 8389107765) (lf 8389107765)) (node (lf 16040911015) (lf 76971183046668) (lf 16040911015) (lf 16040911015)) (lf 3227943)) (node (node (lf 417827) (lf 131948912164904) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 1044920335634071572) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856929839) (lf 891794094777827348) (lf 62129856929839) (lf 62129856929839)) (lf 3309929)) (node (node (lf 130303739125925) (lf 1144009971320127534) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248672326) (lf 138004682096688) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641205941) (lf 91270471270436) (lf 136905641205941) (lf 136905641205941)) (lf 10939383848))) (node (node (node (lf 1006706695) (lf 12080283700) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 8855401037858544992332) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958095064) (lf 738665108900970504) (lf 123709958095064) (lf 123709958095064)) (node (lf 14093884496544902529118) (lf 130854232637520) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1155209) (lf 136354475212896) (lf 1155209) (lf 1155209)) (node (lf 8523341879) (lf 1107970729612066824) (lf 8523341879) (lf 8523341879)) (node (lf 136905372803301) (lf 828744804337893390) (lf 136905372803301) (lf 136905372803301)) (lf 3506485)) (node (node (lf 1026919682161262724) (lf 1135043453861691432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128656552321162) (lf 747687708499165220) (lf 128656552321162) (lf 128656552321162)) (node (lf 1080995317913796782) (lf 127553281785876) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3187075)) (node (node (lf 91277957943850287122169894) (lf 1116991671688085556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 2056376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 11006509092) (lf 69826975260759) (lf 69826975260759)) (lf 918829992434565166))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (node (lf 136351858475188) (lf 1135030259721961550) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315726437) (lf 101164197216264) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 1044953874094161990) (lf 3416479) (lf 3416479))) (node (node (lf 12080816274) (lf 1080958476085461032) (lf 12080816274) (lf 12080816274)) (node (lf 12953559225) (lf 85221547048972) (lf 12953559225) (lf 12953559225)) (node (lf 9224444023324234301610) (lf 1044913185855242254) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342663)) (node (node (lf 26940786663461) (lf 8855355984270085161004) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028197523471) (lf 101166211096614) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225344864161882050265136) (lf 891795194289455126) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 136350381572163)) (node (node (lf 62125695672361) (lf 9298059833138968330294) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827037) (lf 127553751547984) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 11140464678) (lf 140204310323415) (lf 140204310323415)) (lf 1135043456478969976))) (node (node (node (lf 9597722763) (lf 123158724870216) (lf 9597722763) (lf 9597722763)) (node (lf 1564827) (lf 9298167937122211463254) (lf 1564827) (lf 1564827)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 15570108496) (lf 3375385) (lf 3375385))) (node (node (lf 153933104447496) (lf 100060793061416) (lf 153933104447496) (lf 153933104447496)) (node (lf 98531217821735768226848834) (lf 138001058480142) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307900154029) (lf 130851414065166) (lf 130307900154029) (lf 130307900154029)) (lf 3318163)) (node (node (lf 11611234443) (lf 7527091332868290822190) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078755400) (lf 1130538757541249062) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224480056519836713138) (lf 10066984982) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 15033172003)) (node (node (lf 64324987412517) (lf 8855355995265201438784) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 1769595) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554777) (lf 130853024677926) (lf 136905775554777) (lf 136905775554777)) (lf 95669054717996))))))
set_option maxRecDepth 524288 in
private def p24892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e8e7d184b09ffb08f430382609f7f048c7df4f8789423e1a376c7470dd93f063008fc09ff73b241684ff98c1a0f3a7fbc11b02993d6608d8f589feb017c18a4faf9f5e1bb27e0c57508f23f027dfc4a31f7d3fce38f86718dfe19c403a472180ca3bea339c6730e4212c21dac7210ce50ece1da83b28d6b19c40f286ff0d693cc620f8f308e7f00bc03d46798e7e19e27f8cf5f03c93fbe05b81af03c91b163a986c504dd3fb615682229fd701d424882e30ce619c436486ff0dbe1a8418280ed1f653fa61af8fdf1fc93f9e23584d70aca14627f2c48906be0c0a7f1c4550a7d3bbe24b832906211cde0918eee8b8f171c39b86a29e43048c7904fe1855206927efc0af1fbb19f436d4fdb889214fa7ecc49509913f5e14181c69ebf3d7c34d4fd588da13327e9c275038d3f461978fc29f8f00d47e34fcf89a613ca7e6c45300353f2e17182291f3a3ecc7d2cfa50db93f26235803506463f1e1a982f286a30d441a583fa87670ecc1fd42438b92116a120c24104860a3a39bc6c90e6d1c3e3a0870f08890576091815c9f8b125c1918fc388de13327e0c2170b513eb62378fac9f7f08f40ae4fbd89ae14fa7ddc565092614fa07cc397044e03e27dcc5650a7d3ede0c2828e9f6b046c247822902993eb601c8fac9f67046c248814c9f6312647934faf8e8e1c0c2184fad86560bd27d5c1af016d3ea60038eae9f4f001c00880dc9f4b1bfc35043ab88aa15121d3c3ab074e0fea7d1cf4d0e313d660da814a877f0c947ac43bd877a0fa41df4f0780ca3c1a7d0c57508f2116a7cfc4791eb53e2e1148f8a9f3b12341ce83049f371bfc338424f80aa01ea126c24d04f6093a7ccc46d0c1213327cbc46d0c1613327c5c11b1f153e560d785409f27046c0d9814b01563e4634f867d8e6a19f27c7c00b000e03ca7c6c00701e93e2e243804d02993e262ba86010bd5089602f83108443089413982209ddf01947774f87875a0c3207dc3e507be0b2c32740f781f6004407b4f238ba63c8a2d6c121006604e22d3c5ad0896169a355c72f0d553e1624284b2847311e42d24235847208d414747218d921c82097c119004e065c0974f83818a03822f6c4d70a3517a62f484510bd93e061628efe9eff104417b4f7d8eae1b0e39d86c28e631d043984f7b824a05fc00d4f61808a3d827bcc49106070b8c1814f7785c6014418247338e521cca7bac1ef051d3dce13b828903493dc6091849f08b53dbe2a1866a9eab0c6c7aa4f6d893e015c0ad4f6b80ea1a5634a87410cd93da638e86b38e6a1aca7b3c4b102963d962a187188dd71bfc3754f5f8e7e1aba7aacf551ebe01d27b1cf4d0dcd3d86171830300ea1b5c7afc73f0cd53d760be81c68ddf1cec3774ead8c3a3ab27adc32d1eb300bc17a4f5788b6189c2bc83fa9eab0b8c08d869b0dae05342de83049ea7124c264474585720b4a32fc7450cbe1c0c2194f51852e0b5239cc7490bea1986330873885ff0b8c17f4f4f8d263d3639f86d69e9704640974f49838e14fa7a1c6271e853d1e33b86969e8b14fc0be828e9e8715dc1fd4f41818a037279fc6250856178c3274f3d898a15ba78dc2b91e353cee15184f10c5d1b46384870b0da13ce620584eb1d593cde31282c70ca118e620a863881c7188c31b86390aea11cc22d40df81be002c071465780720bc232ac0050cae195279ac4db067d3cce31285c90c9e0fa42bf4f31886a1914797c7510e011a0e39d86829e5b0b343294f2b88de0bba794c47109953c9e091823b02b93c96231812e9e470b2c3264f218932057278fc1f7051d3c760f782489e370a6416b4f198e7e1c62329c6250ca53c5e090803b00353c561918f0a9e2711d41a782f6961b05f40d24b0b961a2c2c1fd4f119e1a1c6a787c47d00760bca786c7410d293c2e24b8310811304240444f0989ae14ea783c4a506213c16251815c819303240794f03818a03ca372c6e50ea61c02780c4550b493bfe0be81cc9dfb3bac21a4efb894a0c5277cc17d0a1206aa33bc7350ced3bde3a986e48e4f1cd43934ef58aea168a779c413055e3bc631186389ddf12940ae46f38ea61bca776c6890e051aa63a386a89dd73aac38146f58e161bd2774c2a91da53b9e35e873b0d151936312864c9dcb162414f862c9dc7135c28b4ee18d7a1cec3a444d182fa0722267c4cf088e134276fc45108aa14ea76ec447089214ea76dc6650e993b6604584e11da51cb624d85e68cc7198c3964ebb85423aea76bc61f084a148431f4ecd853a3b3276ac125024e0a3a769c17d03553a8e30f85211d453b4619d83fa9d9f188c15885130c75158e25585629d6318747584ecd8c3a103c2c4862c9d973acc16a4ec98d9a1a263a386889d8f3acc1694ec5855a0692761c6cd0d771d1c35d4ec187060e8275fc2091d6d3af624e806306213aee20784ed0c5d3ae60f78eb782fa0ab41474eb5881e043a759ceab0d9919a633486f3074125f615c82b712f93ac6207862c9d5f11e417a46d38d26150e39f869a8a83150422785428ccf199c36946ad8ea61ab2756c5610c5e1cac755c7470e891d463a987509d53022c0d54ea784e60922752c2ad034d3a8e15d84250c8a3a8616b8e9f8ea21d4c365468f883a2282332c6650d1d0b6e1b6841d08690b6616d826505b110e62028297021d10de21c83d5086d3a7626f828907f5) (q (ReplayFast.packedGroup 6 0x1a8c09e4ccf88fa04fa666c27d0355331623e813c993301647774753805a04e233ec48702d2052a246c49100a206d41ac8752815f142c2b440ad838a1d1a024c59508b5001666a8049065e0012024c049000a0c5c6df80ad06b6012c662869b017e33346e78c99091a01f418186db0cfa02bc0d78f6d1b9a06dc6d34ccd815a0014024832d1b7e0d6c0258317090a0c0c36d867d017e369464b807d197602bc6e281af1ed9332e16182e0999310cc35b8702998b00141968dac9977012c7f281b71fbd0c9e251815a815b001405683271b7902b60568db69923061422d4c8f847603da058c44f0a2902b602480571df502060408186809333546cf8005062e01246df900d0db619f4025835b1b5206cc0584049800a01241928d96809336fc0028dbd00920c9c19480bf192e37046d280ad00fa121c0b38e9c921710b408a473b9dba3d4a394c49308d6159426440ad9b6e016405645fd88da12542fe84c88d4f0b2c14746859dbe17ba33dc4130c650f46344843885e7127418a40ad86ba0c5424e8dc4808f012479240059b8e36fc023873b015a332c0028cd109263324666860f1fa105d61708273048d00160568cc7008e1cec6659019197600146df81751f22089c1bd417586820bca056c0470952001480c80691b7e0f44171835b00961ca46a2890b017e323c03e81750d4e1a14056867b0cfa1b6c1818301088603a432a802502091ca61e88dbf06b6001405f8c9087a3011c39d8dbc86f721f4076884e808f335400290191b7e408405f804706b636e46cb8da3192a405c394404786f6011c48590171922366c647848500fa0c0c36d867d01590dee6a4835b1a990016002837b1b8e33121bdd019000a32ec6a58dbf009a333c39d8ccb092211bc17983411d76183c79c83d1099e3f44669842d0a8e124c1ce8cd1060e3d8c1bd4ebb800a3322667cccf0e7f016439f40059b8e352c80c8ebb000a183c1e8811304c609840f78f9f08de3eb479c8223192709c412840059b2a352c8108ebb203202fc6a78dbd1b7e0d6c1718fad1b52046c02381b31926344c03e80c3004a001405742f3805e11bc1794ebba042352c80c8dbf203a011c7ee90252022406c05f8ebb201e405c03e81b302ce0d6c057867d0db60c1c1ce8dcf0c0e0f3a80dd0251b7e406480e8047017e3aec807807d20363a72812c487092236e27eecd970632366a75dcc990632325274ec1b31d75352e6e38d4b1999371e017805700f5352e6df90191b5a408474e8d4b08de011c05f8da5192e01f479c8db706b636646e3849103660e740578fdd060d3ce624a8605099935366a280491a9235346a381671e71408e6d78d9502ce3682002c67d000912de0f08ea2896b12dc22084b4a0430164187473b80b21cea80fc33b01112d2e5a48b4b07f540766a683191a913e468038cc51f223de424886db0dbe1ba40a6837903b2053a80dc35b1b794066127800b00aa03d2648c04b201a1b6c33e80ad016201f40d98c90a02f36e46cb81671b451ca6243807d0e51405624283028dd71bac38f5013893a0c4a808cdaf063236aa667cccf0632332a807cda30632369a7e5c4850ab60c0c7cecf6306f93e4e08983d09f233de47b3cfa51f653a9e75382e09eab18642ba86169e77012c79cc49103661d4e3a98f789e4b403424881b30ea53b962498f0899a30d6c1ac8cd09d7702bc7c8814a9d3b36dc18c8dc08ea71b7c0a6814a8e8f127c0ad4741894a0c4a39dc49706251cd62478f548e5f1014219472980923e4a392c61d1e711c8e2438f668e2f18a474e471580a23f2a389c2e31f391c462f98e408e17046479247098c3a3cea318c61d0c6104b608c812c82630464098414f8236053a182c2e30609052e08d814a8c83187c32046478c3e191a321c61f0c8518fe30f863e8dff187475d46d58c3a3b92316c61d0c590c061718300860f0b8c183462f8c3a18ba322c61f0c891a4636a86908d931c2c38446858e161a1232ec6c90cb9196e37f865a8dbb1bfc36e46fd8e5e1bf2371c72f0dc51a9639786a48d7b1cec35e46b78e8e1ada137c74704dd1b863a386e089ab1d4c26a46b98ea61ae2360c7530d81196639486588dd31cd437446758e8219d226ac72309a91bf639284d4888b1c5c22246fb8e2a111237cc71308891b1e388844487bb1bf41ee46b98df20f7235bc6fb07b909be363826e83db1ae40f646598d6e07b2002c6590009196e32d80048cbb1974002500d892201441ad8302a01712741864fe580963f927d9c0511f653db60918f6c825f119c0974f7980a23de231cc6230c71033608380cc8aff189c2bf4187824a061a325c6250c95193e312864e8ca31894328415b8246056a0acc12302b104fe090813e8277048409d413d824204f20abc12302ad137e31484de8c6f188c31b46358c4618d2319c6230c6507ee09381fa8273048409c463b8c4618ea758c2a51d613c160308f049f6301847d8500985963cfa767c4151d9d401e0258051198906b6141827d049106a60d48275035940161928310a00700bc192807a9f8f01641884f6782ce3d9a78cc49d06213ae626b851481f3121407c8f191f091b5e23a8fc68d470b2475c469b80ae3efa0a6c6c90d4503e608d82e30d361b5c0a680f906094006119828e9ecf046c0da85511ecd3ffe017832d049d3c1609182451e09) (ReplayFast.packedGroup 6 0x2dcc54a816b08ce371434b8677032a007454b80950006411418b8069018240ec5f6831b17a92ae65e2831b17b52a5e0b58467003a0d0c54b8317064641140228bc0952f0d047954a959ebe2d5a548c109038a02da468c06901811c5e5b9828904fe23440e48ae70e2e05ac01d8b128e2f2b9c144827f11a207240e683e707de0fe41fa871716e6003413b81ab050a2ae460d8a91032a2a5c0b68ab3154612642378fb11f7e116c54a8abf0afe3e5c7b6832b154e0ee4555839d06b2258a60dc28904fe234405e81cc957302f455c4ae791a206bc5b98ae7183644140178a90a20b15340ca81e50d623c340978a97807600bc54b4c1b805e2ae2573c28904fe23440e481af16e600747af8ae71626119c7a586970d6607942a68c1a962700e45898b51820e03f45a38b27047603ca468cf5f221e2d448898277051206ac8828ae711a1445601c8b1291a3042446881b7016e2be2889ca97153605c40ad8499169d2d468878f5f16a22a6c0b5816d02b612645594b5196a209dc14481ab1ebe44142698ae70a9a119c09786970e4e13cc1a186b3221a042405b8b0496a3443c13b828903563d7c8828ae7159e2a440b58b50a2232b2407e8acc96a309dc14481ab02122d44468510f805e2dca886c1b703c944165738ae907f20f9c1aa8be3068620227afc10702123c5a245c49902b5052e0da848b008607947af814a96a306dc05b8ac695cf2d448828ae696a306440ca8b50a20f441c0db81b316ed441e1fc83ef07ce0fd457d81b516152e6608480b696e709dc14481ab020e04245b98b9915aa44345a18197220d44360838109221d2dce5b98107021244340c98195221e2b3a7b4c109016e06bc7b4510f8242006a886c277051206ac0838109220d442e884832f1537442c0af816b1535442e59f8165152d4426884816d02ce2cfa884cb4f02be2dba883c76300352dce13b82890356441c083810915ce2dcc00d812116a206440af8792a20f041c0848123003544160c98acea20712940328cd0a203024c08844f789ee140c22d50fb86ce100404981110dc643ea87fc62909b60fea87ec40520d543ee2008346a1f3140427a845aa1ef16642d0845aa1eb107c82c8f2f0865284e20d841f142543ce22884470b51416615f9058a1e33bb421950ef9dda10d2876c3830725439e14a81d321cd36766228dcb02d23672875c2cd21d317440e7c42b0c9d072e0e7827d03951c262008efd0e11439e0bc819aa1cb14d487041ad835a0722871c42921c30b3432850df88263bc286ec51d02820b140e450db8946056286cc4030da9435e1c380cca1ab0aac77850d387c20eea868c05d02ad42de85b8748a19f12ac2fd50cd853604ac1035081819e4202865c40b0c5d43262bc838aa18f1ce475850618bea418432150c580c2055a861c477027543061ff842ea0b3107c82c50bf82f207540cd50bd8ea2422a85dc40b0e1142562c79094868f0cd41a350b98b3a18da85bc6ef07251bee32d86faa16b17742f090b38a0a42c627c845aa113108c84450af8576190a845c425211542b63a79062a1570a7c2c7862ca1531bd41d05079856241e2851c09d2145429e2558e40a14b148c32250a3812e006a850c3eb06a9427e0be80b6a13b11d417a4ec79d8e18b284dc2d31d6618ba84cc3f106a9425e25585f8a12b0a7c770862ca0f3104c83c5093893e0562848c535059a072402e81cca11f1d443224ddb82c2376a846c151016a071a378c6910de11cf6333873ca117148432250898b72190a843c1a5210b11dc09f5083854a103c270862ea103160410f507f828608b283ec33506c541ee02e801aa0a7112c82950798a123bc283bc6c9085d41d628580a1035541ce0318f028d0b126c342507185822082837c49b0bc941b62958644a0d7034c0874ee19dc20812834c283034d419e20385870c594196212905aa0c7161c75850618cc21d5a82fc2c5039941762e28642a0b70afc82cc5bb0c85415e24c815881ff1a0407f46e38dc61a3237ac6f50eb141563a486610bf51d2e3a586e3068d1a063448680a0a7115428a5051806e04e2827c09310254136238813aa097018c1875049805a04f2823c491029541167b58dc4a087016c07a504181da3eca81fc0231ed640aa81ec4290c9d40ee02f8f188ce319c435040ad80ba02b281cc1fd02613f8e2288fe2a06f11c47a9501b88fa406a807c037201d40d601980c0a067001c09f4cd188fa00ec6684f2780c23c9a10cc03708f6086409f5031806a0bc2817c32105e940b623c82f6a057118c6e2502988fa00ec17b4f3581063cd2813c6b303c94096242831d0046118c339502188aa11242d44d4588c612042a88d451b89407600f803f00e91d061d783210e81406e01d82f48ce719cc03a43a987520e8c1fd5019818a405e10980da9b9b12042a783591b99404601c8eae9eb3122c7ac500f88e23f7e109813e9fbb018c7854eef8912007c7774fd18672137a7e5c1ef04953e8e01a8f9188de0bd27b6c49706463e5a7b4c0751e4b3dbc0a54efb89123bbe1ac8f609d77183c2644e9d894a056a6e7c55b063212c26e6cfa30605371601381911e9536de23d813e9b5b07947b484b49b370f7c1dd4d97888e0c426a6c02d00f5352e1568ed29a9311c409e4d459e1a1c6c2584cd5817e0d52669c35b1f9533460ae815b027e))) (q (ReplayFast.packedGroup 6 0xd9608381090f26006a01fc03f17d904b658e80fd166501060b284911ec100fe0208ac30ce6117c1b4836517460d0401f869f0cea000c1fc8289020e09dc1f7827f07ce0fd40848f17034a3f9c46c86b516962f340b5819115c20d743588b011e1a02dc09681c90246006c069803916311ad61fc83ef07ce0fd4084804506b20d6c5a98b0b02d6064405b8075035e1ad246ccb2315b919ce08381091e2e2a4222fcac30d3e19cc56e831b174600fc33a88d909122ba422f80c091b33d840b2816b15a22b3c56c900f1f624442339cac3174600fc34f86750512041c13b81091e2e069408481071e2e0fe41f783e707ea19cc5a5816b03222362339c109020e3c5c18d867303222d5a339c109020e3c5c4ad832b11b205ac5a640419586000c5d1803f0d3e19d423583f90512041c13b83ef07ce0fd40848041062e0c6c55c8add1f5a3c5c58c81a5169605ac0c88aab15c22f3426b8565092619cc28b4ae18212154c88681e51f562c02555c01f0d623c34069812c80832e8c01f869f0cea041c084804115ba2aac0b58ae096470d645744aab820e04245558ae19e2e2b3a555c045000611ac5d1828904ee04a401181a500ea19ac3378f4d0dd22c2457484d70aca3f9c28b8aab15a240342488f69158d01060208ba315c205ac13b82890252069408381090f26235c5be88d495c32e8c01f869f0cea000c1fc8289020e09dc1f783e707ea04247af81a516962b8454d812316a2445400d4ae1808a007c2358eef00ea2d4c33584d70aca3f9c7a6851715562b82584c55306b20de2020c01f174600fc34f8675020e04240c880410cd63d3478b83f907de0f9c1fa8b4b168e01145708fb11f7e2c9c3898b5495c3011454d8b3f201a12447b48af89557124c083827707ce04240918f7100360bac57b84c680832e8c01f869f0cea2aac022804300822d8c5978fb1174d2aae5d18191003e00fc34f867500ea05945558b6316922e9c7d8900f15672cbc07e8b1895572e8c0ef8165032200fc34f86750006041c0848aab06f21b9c7a6830308fe122478b8b3f16a63d1c5a34aab974605940c8810702120d641ad8f17167e2d4c88981c515f11d065a98bb7201e2c8a33ac10702122b8c5708ae315662f7c5e4810702122aac3a080450636007c084816b1dde01d48228c050cda110433a871716123da405b81c516dd1d06022831b003e041c0848f17169e05ac0c88075208a19bc22086b31ec20d6c1b48fef16111a7e01f869f1e2a2acc08481070246006c01c8b1f01fa2cd43a08bf0a02703f459a4f6f8b2a15fa7a3c123161d3c0613b827f05c20f9c1f78b99887e0452587c46b050a0fd426b872908b6182c302857e95f701d47b78f5895ef165431b469f9e2a0be401f8ba3020e04245718ab317be2dbc00f816500861a7c6028f17169e030455f904508823da234fc04302ca041c0848553036a3d6434f86b303ca2b860c88aab9e2e2d3a553cad116ee2d8c8878afa952b3c0428b40959e8e0252339c27707ce19ca548c023003e2b3a34cc5c90a7500fe34c803f062e2a445558319207e2a9a548c03f0d320c5c18f831d207e2f0234cc10702123c5c01f8ba31586041c0848171063e0c745ed8adf17c636fc5e08551032240ac34b86b303ca06d45b381230e82006c599803901fa2c7201fcba3158605c401f8ae115be156c587403f8212041c78b8ba3158605c4809803f152a40ac6a28a910d322e647cd855b15ee2f8a54acba31586404c01f8a9502e22d346df855b0642244281fd03b0181404e00f8171021212140228f61207e36fc7779116952b2e8c56181710212151c809801f152a3d7c01f8485008a40947b08dbf06b2445e1ad8b5315f23da405b81c5167d00fe0b883f907de0f9c1fa8b4b207e3514021803f179a2d8c0568b00952b2b0c5d19013020e042454a8a911e2e2d32548c171207e3514021803f17ee2dac5488b06952b2e8c5618a952025371622a851a952b151c5cc8a9495ef007c80e8075008601046e28b2915222bda5ccc171032240ac81f8697007e010435981e5035e37145cc8af6a027151c0b88ae1161f445c88d8acf08c6008c88c8f9b0e3e12c4240848306422ba458783ad2025446603a80412231446e0b89117020e0424090801b006e2b2407e91199b8a2b3288bc10702123c5c5678add204b0114812472380a21c8a887c07d06be32ea5bec2eb00352c3e0b88af116aa40fc6a28043007e305c5be8a91161d441602283049f9b135c7b84f6d82c62d0a6e2c107075e03d260dc13303492dce0b78b851fbe2d0a589c10701b919ce339863695e70cbc17a4ae7820e04247e64a97889e146a4afc32b0c1e1332001cba30006304a38bc07d0129000e5b98003005e2b0a339c46d0c12131a001c00315e5117e0228109016e0714568816509223da200ec0450aae117c0b8831d090a19ca001c003032a01a45b9801d06862f7c01d855702e236fc81586970d6607940d78b990181007654b83f907ce0d5400180690e2e2dcc00e8277051206ac08480c112be2f7c5e0817120760c5c05b81c516ce010c2438f6892bf06544af4abf862e0c7c81d8bc8952f0fe41f38355000606545b98277051206ac54b8abf12bf15642b7895e957f0114083810917be155c0b890251e2e36fa54bc04506862f7c01d855702e240946df40038e2e) (q (ReplayFast.packedGroup 6 0x1741b28a9f0ce22b445b18b771dde2d9a338c2130006234402e836511d62a7c338805b0cfa007c0108ad515ba2b345748ac90e46118456c8fc115d919f62438003007a084c03a866b0a8619f435081b517122c647b046a1800600f4109848700ea19ac2a18ff7044e3d3413f805b07de2f3459b8bf70e2a0c1460b8397176e181c32885e88ce3000c01e8b9515c62dbc602801f15f50d963388c1309ae000c468805b00ba23ac109895b13f20d945e48b6f166a1c545938c0886cb23ac468895b000600f4003821315be1a847cd836500e92b7e10988eb11a219c44ad89f91826135c001805b00ba3ef45938adf16c62cbc7c58bd295bf000c468805b00ba00f41098acd15be007c03a866b1e9a2bc42ad8b6716661c545f44af1965a1c4c5d0495b92b62f7c18e8bc08ce3304c26b800311a2016c02e88eb007a19c457880b5161d2bc60018013182611d422d46718a8e084c24d8adf17922b745b18b2f17822f4c00f831f0ce23e2a56fc213159a007c5788adf16de2cd438a8c0895e311fc18e902500ea19ac7cd8f4d0e3e12d425885f108c22bc45948b330e6a2ce2578c71316aa307c5dd821521e52b365718acd15a22bc418e8714961f000c0038b0f06cb007c1b28ad8961f084c001803d11d6234402e805b17aa2c3c56f8b6f1fd62cd2587c4511826151c26b8003007a084c1f7827f063a121403a8f9b0e3e1514258864f08c215d46114afd81c60fbc13f864e953f2a7c18e8adf86362f7a54fcbc9063e2f02475c00300d21ea602f80c081572c1456f8b670f5201f40d980aa8f5301d480e836488bf3bf43174213982600ae22f802b153e11dc55f8003000e19d409f82130f520184475817120262c7a475c45f00561ea454f8abf000601844754a9f953e2e540b78b42953f05c40b58b4e805700ac56148eb88be2cb45ca816f168611dc55f8003000e2dcc07e8b168ceb2ec40b88b8488bf2a7c55f800300562b0c22f86b51699117e587849515fa11ac54f8abf0006001c09f83ef04fe0fd433a88eb0c0a3ce422f865104a617a4185895f07712c3e5878afd80562a7c55f8ac300060184031805b169a19d40398b13000600f4553816515aa2bf40dd807d1fd22e22553caa716b52d2e12a80f6961f00ac5618b4b09322c3a5a5ca9f157e000c0038d4908d604fc0158ac302420a141fa8b4b1e0219d410a857f08b613e42648255161e0a2413f805d039a05625a6cb5f02ca2e125a5ca9f157e000c0038d4908d604fc0158ac304fe0a145a5824b161e11ac144827f050a0fd402e8159039a135c3948f710c1215fa5a5c12108d60a141fa82150c1e15fc85884c8957f00cc55f4a9f80562b0c5ab816b17452a6e54d8b5b1686058454f4abf88ee068c09e402b957e11ac7ad802b17592afe55f802b17612afe0158abf170a059c5af4abf80ae2b8205cc0b9000500ae0158ae1000e015c02a8b29165a059c55f8b3491d718147ec402b91d6001c01580029327037411148eb91d603941f7827f050a0fd4570805300ae01645a5846b13262d34198860f1e7209441e08f9304c12d3607283ef07ea0ee45b5815f0009264e33a846b00b2015c029899300ee3ce2570c0bf0005264e1f780e507ea0f0413f8289038e2e3457e8b8916b62e745d08ae103760e744c94b4ba2122e547b68b5a91d711dc09e81a311d6000a593c49b0a7d2afe197909c815702ac33546d38da63d2a032c1070212048c032801a8cf33dac7a540ab8cf202aa4fcc0b50005256e18d8abe8f3f017405b445f88be27e400180531586016c02e805f04fe0a143cf831712b62ae23cfc9f908be000c02e80531586016c3cf856d08d612ec5934b479eb22d9a593c3ef07ce04544af843e96470fbc13f8650963b103c152862e96332e341ac8b88961f2e8c0b28b808f3f0fbc144827f03920a14587846b1e72194412887eb0f3e2c4c410852b10f12c4e5ce816516ed2c3e3d487ea95cf2aac570c35d06b62f32567c0651d392b1e207862e95570fe41f783e707ea2c145858359160127e600189f900ae03024fcc0c107de0f9c5cc800300aa117c13f828500ee256e2b6846b0c1e3ce4128826088bf000c003845f018223ae03b909c91b30d6c47547bd8632334a22fc3ef07ce2e64001805d00b6004c00384d704ee09fc14284750f7a2c4c08a909d05ee0f242858261027a094422f82228f7b09fc142825b04c6181c12847a98f522d6c0b88b6e8f5305940b48b948f3f26444fc81d716b6050c4f047958d221d3c31746b580ba030200ec01f00391a7e18d8eee8ceb004c2498b0e8ce706d47f88f5888bf126c7d04365820e00845489017159100fe8138696800700fc00181230d3d000e22f827705123d7c0d2803f1746000c13f81c70cea19cc88386b122121ad40c8802f06c91ad659f81b315f11ac626b8fba8ce72e8c33a827f0512071c33982771ebe069401f86b108a61ea40c8900516911ac601f869f820e0424017801a8ceb09fc14481c71ebe00fc5d18ad1158e2b3c0af81b3020e04240178795003519ce7af8bed17460a2413f845f038e19cc5688ac7159e057c1ad81b311d519ce144845f04ee3d7c0d28bed007e2e8c001827f0512071c3398107021200bc573801b08ae19d48838fb922121e4c3cf819106b62be233ac7bd22161e52339c02f062e427222fc0bd007d) (ReplayFast.packedGroup 6 0x2e826e6c74f0c6135260cf828e9a8b1d444ad4cd38b460872662c05501e532ee14181a497a72f4c629422f9efa08ba648c4a300ba056a611c4c91ea612543264c1f892a179a60bc2a51d6a1a448564bb18a3a2ec2604c38b07f53016160908894bb14ac52e4a618a4a298207fc2a501fe3ad25fbc74d0cca27e25f4c143189519c609a867097c7424c86d864c864f015c1934bdf80ae05725ddc2cd17752f5620583430c5d2f4e623816319012f3615b82d4845f03b42e2822e8bc7178c3294bc9a11622725e2c5090d312f067fd810a837306e43204bbb8a7214dc5a74bb78a1606a25d8c5af0ca52eb62838638975710948364ba796161d6a5d1c12716a12e863178edb09652e767558689081e12cc3178b99811613846a54b9587be42825c8c27b04352e363148181051d2e2615681350b3e08720dcc26d037208b25c2ceab0c5d2e0608381f11d6d2df68738b778d561a325b9c06102b52dbe2d1821e96d716042fa4b67888e3f6a5b1c0ed02012d7e0a18dd296b703b46b94b47850609d41448b4696af0a0c13a821c96ab07cc2bf4b53843a087c01b813c96a307c400d4b4f855a3adc76a81f308b52c4e2f08b12969b001c017831506652d260e48b430399061e19c833b030d2d1e76a8c91051d2d0e02e815c967f3b2416c4b3983e60a3a59bc7270d2d2ca61568b28966b15e422d4b338286377a597c05702ad2cb60be82ad00023afc0d24085810a061a594c1a7163f08241474b198b261ccc37c4b178a72116a589c5dd08b52c3e0c08fd09617199c16a4b078a6e3f42582c4eb21952c062e685d708b514be297853308b52bf630f8f3083470c640d14afb854243ea57cc04b1fd12bc618c8dcc95db12146e74469858242921b2c46106c90d4e234835292bf11bc4af4ae9853a41aa573c16d1a8918860b7902489ab188426a41ed823e07b237ec6210df9196608f865895c70a84559495b857e256a34cc2af0d3112ce15284b295bf01448234add880e42aa56cc039205d2b56238813e8e27013c3894ad19c8a17cc7214acd80763312564c2ab21bd2ae6200837308692ace20691009557103416a8ec922012a9e202829d08663bb487e4a9f9e1e1b5c0d24a91854a103c3448eab021e420475849f9880e0354152810e92b7108c82e48d98b9a175c27b48d188520b2c32747a9882210fa3a0c41f08651cbe20d872e8e4710cc79786428d33167431a407f8392073403f907a8ce30ab4834821c898f0a6483344b3881e0442221c5130c71110616685350c990e661cc86b68487173c121434f86920d3c1fd423188e63f32117c23104d608ba1b2c4830be612ca1a9c201026109fe1e38616834701446e6412d800e0c4205ccfa90621010602d80b680030004561804100a602e2020c27f051201045708057038e01641098bc517222c1c5b581b311b22f6a061c0a10a2901060208c13015711d47ad404789323aea020cac3000300040208ab918260004020831706ca01a436b8fad0006030402d812d06362aca020c06900821ea4001404180020c5c36b8c12800300045d18723182601040238bc101562afc5a4802301862f342a981230426304c083810906a6006c051803d00ba062403a8b010cde06dc81340c398260d9402080ab0932048c23584d70aca0d4c22d84410a2902ae0208c13157e011c0008b6300862e8c0208c1306ca084c5a4802300ea19ac2a18f59179a135c2b2849301760a2413f8f48808f01041b28fc91825010603480030f52084c3918ba30002000c0238041007a004c609836508d601a456e801f00ea19ac2a180c100ba2d8c7ac8bcd09ae159424980c2808f00f45e0806500be02ac5d540418682000c03480470f52000c01e800117460d941098c1315ba131c00f80750cd619bc2a186e90081011e000836506462f52020c03d179a154c7ac837916c60174573400186ca010400f802100022a44564900f15b1000660983650e4601040118001174611ac10984431b7e0d4c05d81a3008e0d6c65d8b3f16a6048c24c84d70aca030e29d80c30a29110e55f8c128083110c020804505f21c8c1098c13157e02ec03a866b1e9a19c45558ae71fca2f8a338c045042601d4609810912b6062433844438082304c1b2846b09ae159422185150142145a221c3650926304c2b284d7008211ac144827f088214fc05d8f71038d1106249856509ae116446840c389ae09dc1f38afc8083304c1b287230082000c009846b0926135c22d8565050a0fd439480c30afe165c2ca813f1ee6145a061c01308d6124c26b845b0aca1a62020c045042601d433585430cda000c1718ba306ca0fe41f783e707ea01044fc8061153e1104221848915d22c2c59b904500fa19540618740953f0fe41f783e707ea3d8454f8b0b06b62f8a54fc35906be2c12020c04500ea19ac2a1800300ba010454f8359168d2a7e02280750cd63d34001805d153e0c1402d854316ee410459b4a9f891212445bb49f985f22a9c8839046808301047b0848916ed131e009846b09ae1594249845b098e14ec1f7827f0b92193a4adc66d0cd63c347a68303088212247a58b5291d702ec00148d184ee0f9c57e853a8e47001c01a80028d430d6c7b0467d88ea00d433e436586ca00d460984750cfb0d4c17b41a382122be41a981a3014519c61a980a286cb084c00188eb11a2)))) (q (q (ReplayFast.packedGroup 6 0x174245512585821c8a819c15902ae111c81950fd827204ec003844702b91ef602587bc92af0a5c4ab50e785624492583c185160d2eae1608baa86a700a41a94fe5853a43f20fcc1f921cd0a26144800109c209dc0d540f980a203e203fcfe500fd1cd6028873488bf100c22f5159852e45626f8c16d02be37c28b3c8cd22cb3d84458467188da19c28b1c5d9076d423e20f908f08650c4e1d78312a0230874808821a837706ec66c8cf7036a33720ddcdf7037637628b0c2a30c59457e1508110a2bb0ad4147515b84e2092a4abc2a112ad2e1614c8b84a2b3369c0885157883e106c45d51558d1227e28a9cedb21753aa654884b305063aa2189c06306254546252845a9e0b3c141db514f88020ffc48b5077855e18ea3acd0770eb1423e8478700a29b09ec138821ca297031c06e51478242451a61fcc3f04222e5c550816916b9452615d8afc97672ecc5c34957854a255a555c2a115552ece5528171176544ee5488702850f0a1c89d5147824a069a655c193032232aa8a2cf0f05de195c23c82209e7311b4238821c9ddf0ab479c4dc5855e43dc31d4723883e1c8a143ceef050e059c62542879dde318a0f8c1f1050d30262258dc4850f0a1c0f98c08a2872b8c4025141813e006a54bc447152d23c647881d311c544de110821f055a04f2738c68915c531ce72b8e71063a31ca7b6c47505dd313613d827104452c7e7b691368423084458f46a78c4a07bc3534c43a282310c0b1816f1899310e62181691b3145066e08c7b02c237d289fc4790b4544f61418275044544ee6e98c5502d2381a573cae71b7d2d4676a8b51051d389675982d89bef06dc0d98df6837706ec712513988a2111c2d14cd38242049c6694ec785323b1a669c459089a334a89bc7e9103e07444025135898e0a6476551339d5642ea650cca1032e369283fc2bd20fd3db67b687e303a61f827b6c1d703ba1ffa690c21f0aea2dbe7b68b6e98af358c62b80fd1a4144c63648436a25f2b8c7648f929567024c2778ab2a15701cc43f421387ce42ac109510f81be344a81fc0d9207e41aa563c2a50d123aac2598ac70116443a52ec58d14b944b62068ae8a23f103c80e86fea2233fac42c447b88f616924ead11f2222275288fc589223d44ae2aa8e1ea25310ac3284b35966a0fea893c1270032004c07a8250a24b143c2cd8634a24705a46ef512184c638327ecc2bf1fb1447e2c389c4a23b0aac530c2c314c1446e0dd8ddea2330a4c1024a4f95ba293a770cee107553d5e2e58f56a22f172c2ea90b29eaf175427b46a989423d5a1d5c29f0c6107fe22883aa83331aa413781ff0331110e158844295ef0ac457b511585620a3a889c1a509ae11dc28a4a5d853a29748354087810e0cfa888c58d14ed443e27081a8a2170a740699109a07e2ba22bec57d070e07ea883c5092203405c31a50fb8576409a7f3c2bb1fcd439e1c4857ea1bf31e469b80fd1afd3f662118fd8837307a40dc50cba0d63b6c56e50279b4e2ba2530c25705c126564ca8a61134d297606c9026932b29744d08521132929762918a5ca17f1d5485ec68915d106e630f85bb037142c615d82d4a15b141c31945e3882a178a855c4e121a9178e286859b0c65162e16585e28093105431c863709f6143402445858b0a162c2224a89892e116a530ca6115112dde139824a956742fc5bb8ab29d4f0b0c2e98ea69efb3df43454ecd9d9a3ad254ac4731529429623b813ea12b07d4147508182fa3b4c019c1a700662b5283dc16f1c0d04fe016813e81ff034c07f4e538a82394a836c47103513b36348874f1d993ad62078ae89d6312645a142019d6a36d41008eb0a0d70a7420480d9021d41a620780d9212941763668bcc9db30a9420786891d563b62823c4e1034d3b662598ed90c5d411615f908aa08300ec667503f8d161af4101502f82ee1b12815c2c505c1409e7738204a04b103c80ec74d0cca2ba26e6c40f054a373425950178356069c0198db6962f14dc58b5013855e1bec31d4f419e823f6a807c21f006e087237bc6910ded403622884c8a00b0c241994ff188e211b41104fef86b6385a7f5c0ed11653fa625185ea9fcf2e9c3224fe5824a048c0e446538856194a7edc21b1eda04f27ecc5c50c8d3ede3148fb68a2f113c28b4fc99f7e01840e34b398c4e2ce27e0c031006608827dfc1cd038e3eee24f815c9f730abc85c4fab870e0fea7c9c29505ad3df634181009ee71d0c3174f6d843611ec10f46fb843a11dc5a94187830e0a3a0a4cb770335051e0a481470df5016e02d80f283730af43a886c103721b127b5c4c50c313da67598eb0872b102406a83949ec3035460b4f5f857a0b044fa4f47858e0b826e6c6911b99376e16088c29b4f3b2416a46818d02041262cc4091e8d30fe61f8da71bb6316261fcc3f02d205bc6c94f4988120a5c7a3c0d5021d014e0298057038d3ce6141820d034d3cc60cf821c9a93188c1568b29034e0f9c10a863a9893316c6ef81611b51082615682091a9130fe61f816318913cbe06a90ec9e2f0bdc814803503493c5615685a10a1e18d2780c49909913bf628485669ddf05c40b28de49d7f0a9475a4597870a172c2cb8b549d7732040b68c469547135c59446758cea2a8a74ec2bf2179390e6298c5b02ce32025cec2a51739373e62d8d2701fa35a25d0c2a5081e) (q (ReplayFast.packedGroup 6 0xfb41f983b7162a2b3425480af14b22e4c3128a6720820a340a989e90b8a2ff2146cb2f132e075c0db8a0704a62bfa10cd02908fa06c47ad81e509522b34145828104322c540e480af06f20a345c943798c4a24f448f88ef0a562fe2146c1e508fa06c47ad816716d90866814847d03623d6c1df81e5090e46648208acd07da18941f9849b076e2fd45c98b6d17fa142c2ad8167125e24f42dc85c5175e24e412a890283cb06c480d832f065a2fca0d8c47d0362086401b837903ca2dfc8cc847f16f62f2c58d8493093200845c58bcf1fbe2d920f2c37908fa086401b9041042a06c48cc847f159a06245bd86290c4e04841468bd1163611840108b8b02e2156c1da8b8f16ca1c747b886b3179e079488680fd035e2c0c598823b21a10a36090847d165612a41bc821920820a3423d919920820de4090847d165612a41468219042a06c4243847f16f6010c1ee80751f361c7c5e1832120350de68208219042a06c45668189233211f45bd812115522af45448b2b093a2a8455a8a9d162a2aec55881671e4a36b210ccaa50362466410c84a5175108660d88487176a2afc5d4919908fe2dec24e838d170e2ee47ef8b6083632b148cc81b10c52189c23e8f71093212345d98bb9096a2c545bd835906f23bec48f8219159619f42b444b5890e300c6038abf0d3e2b92246cac50c52189c23e81b11ee2466424c9041042a2e946068171183a0de602284870d3e2bc42308aee836346640d8837915422ab42a98ab509262aea1bcc1b10a8e121c5d2855b0aa60de46038bf907370cac80d4379a33211fc5bd86250926300c5b88abf15ca007c7ca8d4c836346645bd81b107362e5c5ae8493173e0d647bc86db0dd20de45c9834109690e6e5bd919903620e6c243847f159a1894246849318062dc455f838d1a9a06bc2a0850b20511236022919908fe2dec2468b7116f20d6418186db0dd22c241a08b6d096b0cac787448d890e466423e8acd16f618a4313812102ca12346078c07157e125425a8c19003e1cd45f08f0f0a1624421cdc28b05022a8454e8ab50926072455d8359036a262c25d899683632dec0d8839b15422a7455d816709190e6e25482f92332129c243904116f61894022828d0736164403a801f096a2afc5f58b9a8b2319ac8c191a6896b2b5c2468aea8737121c5ba8b79157e1a7c56941b1895241040d8828d07362d745b6871316c10e6e82084a9051a121c1ee8ba516f60e6c8c043dd88fa00841c68abf164200dc5da439ba332126c5bd866b1f36150c7a6871f1f662b7c7bb84b5035e16f46108bbc871b11f400f8adb159506c68cc849b0a3a0b8c243847f208207f4566818908fa2dec30d8aa1153a2b0408d8167154a085401b8abd152615c42f9836508c21abc38d871903621cc43878f4d0b22164c7bb8f79080e0e341cd83570dfa0f72146c06905160a341408bb302e230fa80acc1d06b22f62243c4e1159a0a2c13c81ab159a028481443b582d2121c2ad83b49fbf06d46a64ab18be62b0455886a915493c960d781b5159e2a726a6c16500863c948c04c11893e151256dc03715b52fee025835b20292f865fd8be112712fee25d845a95df304455f8aee97d71234607423d8c4e1894251823d0bcd00de01b8fde97cf30342f98c2497cb06d44744be1897a116a5bfca89024211f45958b71159a2e5c0b28be096f70c5c80d4b6980b23532544c12108e22a22595c6290c4e454258ac55b0a9e2e7a576c6270c4a128c2f246a98c4e18943038be488f70fb4090847d07ca18a41fb828d0d522dfc18f8b6d08f60c848cf8b7b162a0d94010871f1f3603f403a8b2b007a2f9a389cb6908f62dec230831d008a466401d8af115da2de438c871f09363d347cd8b7f0e2601d4595802120322c525f3c3af061d2ab62ad8aac97cb12841d685e49787466423e8121171e11845fd4b8f971e0c7c258855b23352e3e31483f7051a0fb41f28b8f17862f9c354849d17d62f942f98551095d11ee3138623042a183423d43b589620ed48c051a78cd63e6c7a6871f1eee12d41cb85f10bd1308624386270c4618943358f9b1e9a1c7c7bb85410a8e12d425885f10b7a1184610821508f519ce2a6867297c3466424e8c070312010c5cb86730aa62f828d2c6270c4a17942f38397044e3d9a8d1c5b9184d3d9e7b38f76951318a43138a889597007c0108acaa343018c1d78321061d467e23e8ad8a0970ebc82546af83ca1abc35985430e3a2b7c257846116f5467605e8b0295ff02f457f519b8a9e2e2c24e8b9ea33318a4313812108fa116a8cbc2ab0c6d46560c98f4a992f064c64b519384b240aa22fc37309d6117a279c54b09a6065c279519181aa3df462c518f8a462bf28c6c50b0ad5462e15184ed08bd2eee3128bbaa1730abc20990b8a313035475f91879dda1cba8c2c33906a92bce0178af2a307089c2a18fb2a303010c0b280749eef12447bb4ba7974e42ba8bfc3e9087d379e6328db102c2379a8bec05702b545ee05081a88c0b180c3028e46a2f313bc47150efa1de04328bbc2a7229a0b82876c2ab0c693ebe1ff841b1f5e43b2585c1e11f25102e585870c871f161c20583830836430438186ed071d15862b091758cc61c1a8b9c2ab175945c6166864ca2df125c1864fd189f63f428b6c29305a945ae20d8432a16f2b742c790b6a2d3) (ReplayFast.packedGroup 6 0x12645ef41a3815e2d120a0d1330d990466207915881f31d843b281d10ec503160af816b153901560578b5d168a05845504029980200a46068bbf0c1e031411280af16b22e940af8b8300aa0f3a062c029181a2efc08c8029181a08945df83ed07e6031424a8c1f01f208fc4af83b8818b03141128bd907da0fcc0a083b707823ffc562831b17dd05061e78c0081f3189c31284950bc903160148c0d177e189407c8397023203145c18aed122a468c48941198c1e3002062c029181a04640628c1c823314740a0828b05022e940e48be481f300a4606822517b22efc48780f9183a122408c86df029a01545c180511eb22e9202ac3ed07e6015208ccf77060a2e0c0278fb1167903e60148c0d018b18a431384930f3611bc22d40559f620f04302823c805330041128bd90a862efc0148607047a2e0c1a980af16b2118c1128bd9234a126c60e81a317dd00a61128bd900522b1418e80af16b2008c6138353090a118c25482e30232188c31280c5170601547c285f117ce08c411380f91f663d9c60a869d029a16e42d98f0d088a28ac273870a846308945ec831d015e2d64011848508c6189411883650b7a093c8828f4f1e950d967b385b913c1093e0c484a917ce17c418e80af16b2008c242846305c6046431185bd0b6a441436c86dd1e1a1c3c38f813109ce0efc0fe8c150a8e2a52118c6230c4a28ac2dd89de81f3189c31184730b4503161128bd9174a0c7424280af16b2118c254862700aa3e141df8be70aa2155c60e82311829015618e80af16b201140118ff28053309c1a98bbf0cee00a411d8f8f049d00a61128bd917062efc1a9869300aa02bc5ac846309523e7c6128be706ca03e438d80c51e1a00a45924693844a150c5ec4677984e08945ec8b3d1b8e2e0c38a854386322fba1a9c0af16b205b45d24225815e2d641128239181a058c6d14239977e125c4af8c00844b2efc6008225181a125c4af422598021aa46138bbf015e2d642548463090608e41128b2500523c3438d8bef063e2b147cf8be7095e156c5d24225815e2d646008ad9088e11d432b8c1506820d4c57a8027032e04bc1128697162219dc38b435384722fbc18f80bf158908e60578b5908c630043548c27177e0fdc1f28dad167a08e40148b2515b211d432b8355017e2b1406f8023207108e63498f0d0a861c6c7c58365170630940918479165500a60578b590052189c311813106a607f4612860d047136b660086a9184e2efc0578b5906260ebc2238ff915b2309459283651e220d4a354cbbf0d5230026d1cf071705307e3138625183d043606a810c8ca70b1c3294ccf80762b346a58cce9b4302648a0447b81a611ea6cac4771f9928860058f8c851b0d041b78367051a28826b1c5b9215d35362028ccb8e821b463688c4e87a30f44381440b881610ca658c2c1193b14ac8474c9b8852192a627c297216130fe16586509843094c78e4469883e11a260cc2c1231d2e7e1638b9e981f338c88d8e30980f0b1426847598eb241625fec5090ad52fe65e9816102de37f25e5d023179605b40af8de497ef131430b4bf5858e19325f9c4c50ad92fae1508c5897c3065c0c88e1c8cbf197c3174bb385162eca5eac16b02be05b46274bd18c0615ba5e7cd951b4205946204bcb9ba6058c7034bc7857645621ccc39906c12bae1538aea9787064c64d4bbd9b522ee66e881671b3d2bf615f8afc976b2b2c7f245618ac210da5d9c0af034d2ebe150819502212ace1508ab29753035469d4b9f85560b825cdc26518b12bee2778afa972f0a645824b93852e2f325c8c6891fc92e3e14b919097170a9c5984b6184ae2d825c3c2cf02291a0662c80d50d012be61668af896ff39c43814b7b86ce10d25bcc2cf12152dde7768c5896eb0a9c12c8f4696e310c45b6ceed1fc92d9616582570ba62d865bb8a60966309641704b2181da464258dc12b03d2442a398c2530e612c565c882e08e970da419a874a96130ac42848634960741ac3788392868f0da41a34aff8a12435257cc53503992bbe16684d095d7094c6654ad7854e2b5a572c2af043d2b7e2c38ec695b73b240874ad783de094c10f4ad385322f32565ceed086d2b06160908e957b03548774abb853a43ea55ac413156310a421f4aad884e0eda554c16d02be37d2258c4b11c212a9621383b8952738546d1819719392a261628f5c9437119c8ca49e98826262e213843e925f06446584735a2621d32398c2a71e8d1bf627086fc896b12d475f426fa2a62b8a08fc703086d047608e811f04dd1c7635784368e330a9c8c9471383b63c6a37ecbf716391b6e15386b383de094c54846afa2aa1c0a34fc1d90ac519e634586738dde0e42335c2a50b231a247558bd5096512d676d8b1c8963389c1ce8d62891b08dc8004487888e113c28c447b81aa23d21eec045004619e21dfc46309610ed603e8af8871b0a8c27684030c5d0de60ca8672851b0dcc1b68a1a8433028456641e58826465a032c03b015e019488140af815e2fba0d8c2a51d962c72057c1e5095206c4566847d0c52189c1df90291eb608647b88b15015e0a341bc891e851b11f40d88f5b043218a43138f7117f211f40d883bf051a0d641ae919c86f32fe41ac8bc6851b11f40d88f5b043218a43138f7117f2079423e81b1077e3d6c81491990432128c31486271ee2))) (q (q (ReplayFast.packedGroup 6 0x3d2a194c1db0fa60c562069158849b048c3e382471bbe058c716424782be05b46fe40f98246049407c41ed9ff6044208bc123024202fc62440f9859a0ca2012cac70e05005e3c5876721961de2006c78b001a005c1e2824c8033434c21f4017801a109c2e0401386b60d92006c2470f16003421485e507d61e1c207861d052e114c0918117002611640938121002e3b3407c875d0eca0ae42fa82d522b206c42c085830d961b343448ebf019e00940688223003209c43b1864f031e065c0468315016e17ac3628dbd200e196c11381ec8bcb179407cc40f052e03e43a787c30c5903e634880f91d7d179609281210bfe12cc0458ec50bc917fe348874f163a138409281211d4a17963c287630b7f078471286fe849b1de47b087868033049c0908fec801b091c2148b11001a006409085bf04e2193c2f280dd0499179621485c1889a00342e045bf962210a4226800d0b7e17067bf843e8b7f2b4c0068019024e04843068992849b181c2ff8220848f16fc58884530246004c00c8459024e09342f7825515a609c407a8246849b16fc588824d052e1df4595878f05aa1b2c3a8895b0ed109360918255049916fe14b81170f2e1e3c15d85e50ebe1f7c3ed84230d521c2c62781b10bea1b2c23287510c8a42bc26985c10b7e2c62126cb45049917963c782bb0bca18fc3ee45e58f1e0aec22c84530bca0a5c09181270242103c35b85f50e2a16042c480cf0f8a088c13891268f2f1e3c15d8c4f0d961d443cb90890f9a41943ea47978fb6256c3e7479388521ea239eceeb22d5186e56d826b20d117d67b482d48bcf31f46c180fd1a75169620a90ac865314d40e442df8bea1cf416c40f981aa2c5206dc0db05be03e4138825915e903e606d82c70f1e116406d82c70586114c2f38329058a03e43b085a50b761e1a2d2c1231bba050c3b2432985be036c16187ad0f320b0c16287bb03a20ca412c8e0c86530b0c16287bb03a209c409381210b4a0ca416e821c8b4b04846d4432985861f3c22c82c708a6179c16287bb03a21f440918013003204842d28163189238347198e2d0b723e5c07987cd06520cc41de45a58246377a16fc0db058a1d943b1876705861da43b08123024207440a1812b1b25080666b8ce1045232f20c5c51d181e06dc0da8cda81b7036c100818b089a116431185a50f9230920c5c0db03160b7c3c9418b81b6080458887a304ae0b7c30d86230c4a04843cb87a50f4e1e843cc829f080607a415f8b59174a062c0c986c51ee51e8e06d827905c1080606d82791662036c13c862319a6036c10080db05bf048c0908ba51706057c5ac420184a61e8c3cc84590c4a114c2f387a70b76309a06dc00d024a004c093801701b60aac14780010006138431c80a281b7080406d81250026049c16f87ca8403036c3eb87b90fb21ecc3db840f054e1eac09089df0f6a2c443d882010e060b6c3d749df854e113422c85f11542169472a47d993be0a9c22684590fb216945628e548fb313143ec49df824604844ef47d9801a004c03d47d7824a004c09387cb95c20a3a3dcc0db0f7202fc09087cb1786328c3e5c121032e06546d440db8f960a9c3b080db0ecd1f2e0918125024e04841478a9b0ec11f263e187df0f9616343ec47c38fae1f0c2c387c88f7300043dc8ed4953b36640b38dc08f8f048c0908bbc8f73048c006801302421d8416f8bcb0f720cbc03d47b9854e1d8416f87b901b70b7c15381230242036c5e78c5502c2374a06dc12302422f3c00c800d01b6048c095815f02d62a7461847b98242048c3d587b9189204840918bcb001a004c03d83311c091ee60908123179604940e881df0f721f1c0e381c9017a15946f347d78b12163c3eb4bd9881e40743184bbfa03a2c725aec5130562451a5a2c013003203d2100ceab0d120a7c1004b2b85761e3a592c2b715d92b6e56d8adc962b034c3e14b1196220f24226800d05e92c4600c800d01b61d9c14e80d30ef2048c0908d151a321a040b087609607104c3d4850721412bd6569876701a600640068ad301b634b2576c29d204d2b6e3a7866722d92b4e0068019024e048406e821a958b1ed4550c7ab0b121eda54ec0d30f550fae21490e487c713d41f1865107be0fac778827509bd0f8e138827d1de20f8c26f4a958bbe1c3a515c36920f91fbe3f683670fdd27860e68fcd038d277e5e5879292bf0b1415382e0830b06147e849138b9e14e48b8479b83a61d123adc65f0c9d1c7e2ef85db08b51ade15d863fa1123a7c62743578c3e0d5c1ac86b70eaa18fa38dc29921351c5e0be8eff038e3b4c6ca81a48e2b0a5c56d8c4e8e1f10ac325470b85761b76149840f204d1b6615786368da710a4209864f0cbe1942354c2971b4e3162353c40901b22c0a0d0c23b165d010e011816100861b4c7fb419f833e06841474697892a15ec22d46938852150233bc2b115ee439c77884fd08b5197e24d8ef109ae038a2e9c5d311a1181602f830e8b6b135c24e845a8b670f2426286108a870ffc21944d98866107445244458532419c7598ad287e717ac35385e4867f00d433e82f708f218ea041c4d901060cfa1dfc2a716290ee621585d10c950d9618c8f9d17f50d4e1a98cf706b639821a9c35906ba33b2140c403083e197a127c6290c4a304211fc407216d08f601782f084631d6c3338bcc844b) (ReplayFast.packedGroup 6 0x367a041c08307f52d6624687270a5e0722070c011000e03825a3c0fd1a592d16297856a9683034c5e04b3f967e3d2259bc4090fb92cd67508baa8f830ac428487c11611090e873824295ef0a5c0f646e5848645c233bc6e51455173e873867715ee1eac2e79170966317243d54b2b8a1e13f40924b19879a38a258bc58d01ae446258acedf03f50906120857b1fd1161623285851f9d2c4e3448ea89623107444d49f1821a29ba399c2bb056e27c22c9c4650b261ccc37c47278c4e3c7a363c2bb1175161639386c685c70b8c2c2411b85c6046a32ec2e30cb91b1e17186c68df30b8c37c465585c61952587c3c91ed52c061548a608757101c2c783aa95eb1044572c3c915611e8615187a0948325c41378a4093a7274c75f43f396720fca4e6cfe513992b8615b885695b707bc54849df8b0e415483147d79bd640cc6da47d58dfe3acc58547c98b9e326a3cec2b10da51e46278879c8f1b419c77585428ef70db429091488eeb0db48c547718b3a45da3b6cbf7098a15bc7aa856d09361daa118c2990462416a378c40f0d0e1d0c5d78b1c85cf2dfc55c42e581164562171c2e30fae1db2171c6f1080a0b9c17282e30f1a18743ba8cc885c71e443b887910de210143ea82e705c60b946648bff17ae0c841e980c307951dc63788771086e1c0c37687c90ef51dc620c818b13be1dc23c8c7910de2107c20282e705ca187c6644ad78c2a185c2b58595097213da569c4c10add2b161b58430955307dc7b74aa18baa172c0924a9d84a6257a54dc38516a91e0e0f48a5c87c714b41f146f18faa1e0a1cac6f107292a6626286170f5e3cf23bac41d0ee92a562988a94951714c41dc473d88061cf436a4a758b023b3a3e1c2550f85277e3ea878306ce1dd24eac52b0c8d274e0678ad6936b16542974993806a3aba48ec2f105de001c6cb48d985de3db423c86328fbf078459f8ae28fbb0a5c7fd8ae88fb70b34369472583b60a641b485250e491f663668c4e8fab1f543ebc7d70ef51a9e2c686a68faf0b9c33cc40901aa19e47a447d582261db23e9c6f118b11f463338c4e8f9f16d42b647cd89d62c723e4c4090f911f2e16586d28f930b9c1c8c0d507211f1e1538f74808708a402147c595522a7216cc1e305b11f0e0f78ae48f8305f480b47bf82fa2be422080bb0b9e17243b581aa8d930a4c0698da7021508fe56e823f0e9a0f6c36485428ec732ac3b147bb93aa274c53a858f1515062e16382ab082a062a3dccc5d1c0205946f047b781422e5238bc0d301aa26d2006c00d0e2d1dce0068772831700340c54329801a0ca22e0c00d0b8117ae00685ea8bff00342ff45b5801a16d238fc00d0e3d197e006865e8cef003433b46d3801a1b4a3dac00d1b411ece0068dc48f63003459a47af801a3d5a3d6c00d222d012600680488f57003458b47a7801a2c4a3d2c00d2169090e00682428f47003446c476b801a42ca297c00d0a5d1d860068b0089ef003487c445b801a13da229c00d21ed113600690a2849b00347d040e3801a038a092c00d08b5006e006801a8247067c09e404d809a3ed2090c16b18a5045e0b28c4681b705b468d400d8242036c0c481250ec2003408b412182421d8400681dd0ed504863b0824d1c1a04843078e2882431d84091812118920934229844d099a0cc47144125824a04847f080da82c336743d18dfb02c231fa3d1c16f02c631423d0c4ed06da100c756479d81262df4571479980fa119c04a479780fa02523c7cdeb1b6a0584634478b97f22f4c6cf81691ba11e1e21383c50f511e162c48ec68f031cdc782464ba126436c325477d8ada135c2b7477982662e8a28cc4550a311ce623e8036807f286c0c9803e8d430c6c35044f38806162439c86d4868708546db412f8686119c0978b3709e51dce08390a305111dbe8c38fe48ed3107420d891c8ecf13ac5d04717859205f40e381510c460ac438b90a3020e425238bc2b10c460b240be82891e3e1c5a3b2cd2901fa31823b1cbe1193d067e057819e821b10240864697883e358a093c1270d2d1d7e1618c208ebb0c645fd428b84fa0a2a041c34d010504fe238813e84f309e45d9475b89fe2c3a142c0af168106660578a98828f0a6c0cc411b8236051a0f8c28503e1082605782088ce34664668465b88d619c2108c0af042118fe12b8ea685170a2c5a345ff88563cb40c2871e8bd710ac38f864e8b8310ac194c2ab058e062e3ad8f3681870b1c874401781422eda006c763024a049c00682a9228e138400080170bca0b7406140f9831633fc0d98dfe81870aa457a40178552451c2708125024206940458ba10f1500363b1800d0242451c15881251d4a005a006c00d0ec60494090876b0b8209c415a81a5011603e40618b5d06520c543df40f9824a04840d2808b0a160c5407c45c189c2000409281270bca170406145e58c464452061c5e5018517062708125024214242e087c11742022c0d285e5855a005a2e0c50903ae1e9415c84e1036103e63df81d70f390036006876302460494090876b0552115c544400d8ec604940938121001a188c1588b5d228e06943b784e101161034000915d22b1003614b8121001a1e2c3c08ac7081e1b3438182d516561dcc07c82db0f091166166828e88af02ec0d24365857606c2061c457089a049409081a50186451a04ac027012a)) (q (ReplayFast.packedGroup 6 0x202a1dfc047041d0a36023828d041a10042a08e83078223241df8832878310044cf89b3105904de2268b2b035606a40c08f7b026e04921c9cbb510950e1625d856c83ff2b8c40c40e781ce20bc3ac8bb5103a03ae575881a81cf306489288c50b762ed442d8aeb1089021657188128103040408280e501d6039c1e086550b5e19b483f8074808f08340238081078e26641b9836714ce265c528841f0a861534380408192161004106804706ce043445281ff083e0aac21987030d1225041609125211e16bc28e856d0ad612ec27084f509ee00041c281b5066216a41c982c30e4e021404080c087270e4c597825f176d16a62298b54836b38a40db81b519f645a46fc41ff85562bfc584850907ce15ac2b7851d03fe12ec260908f0a8a16a415a8eef171904361b98367113d011e1068047078e26640868401083e10d438087510a82267c4ed89b31d21267e20f84350e021d445d58c19113d04364cf810c9333131479e8bf30a0207fc2da8bf905ed043608689991566299a4cfc99f0a123cf24cfc8a5106626662a088c90a4a3a424a4ce831332387a086c9491351011e106890b008e083420084371cf21c0c344810d133a1474195856c933b423c13282c118b2209a086c4370e061a243808ef71cf2387c4528833021a14744ccc1b5036e15b46f9916919e504367418c61014a22c40d9810d093e022c60883310181011e15584370e021d4402389da8a9b1d4450f40479cf2150474184011332267c16182e11c3e2bac2a6855101be3a0473f8d3708d611ec0238bfa92832b8c4a04949933a2bec4a44ab3956625a2606c1d91819288e20e8b7a936726cc4124a1f9756227a4cfc4370e0a1a0c20080691446267c2908824933f287c4cf4a239832149452b8a1f81aa04124ccc999077f30641df49db913e20b45d588c8933326644d9c52110650efe29288a4841b0834485842b058e193c79b849b2012030c1df836f06ce0a345118a1f13b618d43c189b2877f242c061820d041f10b41e98e78841b242c0e7c42b058e193c2ed8f370936369421582c70c9e176c2e083e71e6e126c06182ab0c46073c7de844909ba43b42d4828f041a083c10583be9b4b32f427b8ad296d72cac5b590ec8b970ac42e5412388ee048a5bdc40116f531861b38c608ee309643b84775883a1dd23e3c2c30f8d12de14a84b695530ac477c47c1978a1f022e6c5cd15510d5e21283568beb0a5c2fa497f85720adc4bf4da39a9a225a6d0c2b9057620ca6cecd4d0d5222c25bec82316fa327444b463587c60abc6cb845307c218d428084f70e3e2d526cdc6a914a9164640f912510e90d7615285910e0506f60df835d037936662958405211d365e15784530c6d117e22f841d104936565da881a9ac70ab41308b129a5b3c5438f4a4b95d220da4bcc97904de292a0d9ccf31be606cc70f4d29855a2c4a534c96704de29a268dc2b908170a5c2054d19941234567b08a02935703544d5479b852a1e6a3acc41f0eb1261615b82b9130933fe8a68cf78b2e167c0924b139d562c4a670c2a508bd2ede7068deb02ca31a2597cacf21a22cbc0ab800700c22eda66fc16f1b51336e10482150c6912462488dbe99a700bc17b4b13a1062c4a668c52315812a7e7878a9f034d010e2478042999305c40b28dfc998f05c40b58dd0983f05f40a98c1f091932f629685ea981f14b4092415982b2424c24c85668aaf155c7404b47968e35ca07cc0f9181d32ae1548509161206ac0d4827d06860b825fdcbfb1c3d2b9e70f8e83195a2b9c73f4c61883a41f2594cf7b034914f626b84930aca14f2248cdf118c10c1e248830684f309e41548b2905c12a8e15485410c4a0b1c17081cf04be060455145eb858e17aa651c49d1821327e6638cdf02c6335a630cdd702c6386a47fc8ff19f5240e87a8902839f150459381ce984f43cc31a4abd84220692496c4051579240649690f5120126666138998988f11ac836458b8856162a618c33308de3d4a613c99d21ea26023e2c83110364364417451583562ffc28a45d58f8a36946ec81631c41172e2e585d4806700cc0d54c259bbe38b40b18da8983f189c27f82788bab17543008c1e98433084199457d87ea15f2610c02f2059307e5958634983b3f741db4c1582fa0aa48438ee88163111c0584c118ada1df42a24b15858a0aa47c08a89162a3b7c76e8fb71ee12c56162817d1f7e3e040088b14981b1ff43f18c190fed30061f08ba120e60eda5ffc1ab08ee06925fdcdf302ca31e22bec3850afa2e3409246af8d5e150a5fcc02f06652f9e21590e489fb10ac27e850f17761c7c7964be585760adc4304be194ae294c82c89e697af0adc15c8980947b035451e4bd3882a1eca5e7c7ab0bfd1c3e3878ebd076d2f0e80d81a88a9339fc2a48e809243041c7d5409b9242026c00d4bc1866611bc17b44598c4a05f422c4bbd98be378c0b28e02976f019c0ac844705ed07ee223844b089207ec7a24bb3977601fa043c4db010d2e9607880ef00352e861f08d9a8a2307bc12844ff8a2213fc09249219742006a47fce631c5237e474681671e750e4e8a7892121ea23fa11fc5870725035e06b823e97433dec80f4b83870a15fa5bfc1f50bc92df61ff8401111508ae0a1822a8ac7424c86d8652885f100c20e8525085e45d42b14b5d883a0d9c86041218242) (ReplayFast.packedGroup 6 0x16bc2c08fcb043e403c07780dc83eb23141738814826f231c1738816814b0b1420082a902fa2a743d0800d014a02d43b985e50e4e07d409b8153180e14745538433108a19dc41e47a1954e21223c4c95f0e132e046a484e10a1e00045968b39089a02d44f046fb858a10ac79b864f0a7216bc2ed8b6a8abb16bc2c08f2d153614743d5855d026a411a370c02517ce0d7420086e1119e02340ff84d98d121c0c26c46e18802107c33684170e061a245718699102a43d457588028d332ba457188008cdb107c162840102fa105c38087030ea21a24574866d0d32257c35c885f20b2232a35cc5091a911a6641a9059108d19b63368a9d1091195657586548cdb003405d8aa88cab2ba4571894e86bb0d740128719018609bc30688191002107c7f286890e062dec405460d85523b642e5c703023e105e200843286bb00941ae841704de204c1b987350f99105e15485cb0cd90d760128be7004a18341ae826f1d9a20041538819082e202c20f81ef04a644ec5bd435d8552172c1ae460d8c56009430689790caa29a2336c401086610dc20e8373113d0d761ae84368cab107c1b387091029183634782a90b962dec45045cb9db21c0a2b3c52503aa1e8222fc921003510be1b98758882f1004405881510060d9c3ac4395918a22ac422878310b50e0621582c70c9e177c2ed85c107ce34b4595818104f109a621585c107ce3cdc80480c31545023658485091162160413488a5083a0d9c496808b011909a6458884b072a2ba20a4cae301260522023c3c7008d083e3f6883b16362142106c68917d507ae16185d916c1073e10681b581be34ea099c2ab161214245e28f3d026609f480b41339612165457f83df07c2439c5e282ab05c2441c2e5860d03020edc0da849d024902360d48133195502067768bea808f17640404025808e208c0468047121609a4023802503d6023401280471216225408d8897039e083a0f5c8891126224408d87ed03670764217411b91220db4444408d804a011c4118405058232741608a330a46423a012c0471046242c0238025011a222420e889708563cdc29888950c6a023e553883a811b011c1608d991111009602388231216011c0d98269036600940bc82a30806187448580471112107444b842b058e3cdc65e90090c9e147422e85af1126214415e8433218e1c0438185830d5a1b143448eab03d6457c317808d011e139c0ca811b037d009602388231216011c1c082691216011c0128381112e10ac1638f370a5a40243278895101234b436a4381858218f45be8888804b011c411890b008e06cc01282698186225a012c1b31216011c2018897111220242158f37197a107421990090daa04d401241b3808e0b042018c9d1111020612b8bf6808f0204023890b04d206cc1b380c3114906ce023808106ce228c0d9808084d30d9c451826906bb0d9c17ccf61113109a6200866b0e061a3c21941b3883e10041ae843281cf233c85d8818810302040d98047105a20c4152845e8103242c04080c30366011c20080e7086a047e20e841f1149039e20087031d56267c2b340918a56227a040c66d0366047c023890b086e1c0c7558091083a0202048c89f0f9a228a040c0e708560c5c21b87050d061c0c75586890e021b0477b8401082e0cd432a88c710be1e244578525145603544968c5906c2029c048826904ce0be435c8381010119563e6871d1155105e451871d11310f061a282a5160a0e965da88448367011c48581b3074a0f04061883287830e9421b87031d5620c441987c5217610ac79b8cbd12821ffa1d2c401083e10d438189a90dc21bec153825303de2a4441841b3823e0f0448580470caa1a6421b87031d5610b473c8bef17da252420b899708560b1c32783a507f6192c04381b2932f2334467906311611a6621b87030d321cc4153825303de265a34cc2c31e7e0e4a32ac4370e021d44485804708022eac34c84370e021d445d587030d1219542d443c1878e39e208fc90b008e083c1e0811f13531a244188ae31b2a1ffc4cec2a71333096458945a99fca20f21e0c4370e06242c10780c3008e16a41538b8b04b209ec1e089979522233a1e0c4370e021d441e087028b53030c2d48392928304d45634879817606ca36ac2a904be3d1a336c90b008e2bac3708aeb201210dc3818eab0e021d4420086d5175619b237dc81d0eb220ba370c4370e063aac3e246d5919a233c36a884a8d33214c3ac88a08cdb20f445186d51141195612982a7078116a621b87010ea22eac5da883c87831a245d583c11626228a1eec463063a0f72073c4370e063aac20080e70acf233c3e688c8877f127c5b9436f8ff61f343fb4345976a2122146c2ab0b3a1a645e28b8b04b209ec37d420d8b3a096430a41b595fe3bf41f083df183a2e82023c90b077e0a34023820d080206d41b78887055641c4391908f0b5e14742b6856b097213dc2cb859501be1c5c5c18d3b04f6183c17041b5877e242c146820d086e1c0c3448345036a2ed42a6c1ff178a212a0dac4370e061a24380875108020b045d5908f0a3a0f045848efd0c1206d21a2c833086e10041a285090e061a244ce851d0a990d1621b87030dc21a242008941133a0cd428e854d09c20d122a6c69921da159c06f854d0c1234ea2a6c0d5104d0efe02383bf06de0d9c43c43c195c6))))) (q (q (q (ReplayFast.packedGroup 6 0x21442d8ae306e630643e68803103a217c1b7842e810b100420f84330e063aac34487011dee1d445748ae3010a0dcc1cc87cd0c1a0294405460d8802107c21987031d561c043a8868915d202143e68373183220c488e882f21122e6c41340858d12021442282a9153a094c4168b13180a231c88e88c48a43107c306841f0802148445a8ab90e061a2454e82e68a43100445a8373183220a21ccc61f066a14841cc8ed68c1b1004306862b116a215c1b98c1921ea20a41b788b68c1b100421987031d5622d43e688b885cf2ba442041ff92b62074602885c81d70d9c50240e780ee0302046c025011a039c17380eb03fe164639787030d12450a0ffca1312aa2b8c344870303fd03ae20087c110d61cbc38180eb0dc10b9e2c882e68bd3157439742e78e321004173455d8aba1c0a2c8c7190f82183445c872f0e060d1434481cf86ce16a2073c08d085a04540e7872f0e061a24571859101ce04dc40c40e78e063aac07382a91db2233a2c8c72f0e061a2457187010ea210044ad85e90b22200a2f4c2a91db219b20e7c025117600948ab8401039e0aac09b902b21e210045748ae312e2253487a825312a5073e8ab8401039e10cc2a6c7030d121f120e7c401039e22dc87a8856839f0aa48ab8a9d082e1c0c76c87a0811b023401281ce83ff150c50641cf880207fc0e788bb0e5e1c0c3448ae90a99073e20085e9039e1cbc38087030ea21a244ad8ae915c620d45e28802839f10b408a8401085a20a445382c101aa423c391851d0b5e2fcc1e581ce8bd310b488e811483ff455c20081ff11761cbc38186891d562ba446780e710ea267442541ff880207fc39787010e061d44344895b15d22b8c075885f106a200c4ce884c81d71a2457185e910e620140758a4a8bd32c042c8caeb0d3107fe435840108661c0c3448ae915c6203c15488b913322102075c2551a5102362f480250802455c075859108661c0438186890caa1ae404681fe8cab1d4487a88088b231d6446640eba2ae100421987030d1203ac43a8401011a1952075d1570de210cc3808751154e25242dc8c0501d616424a4c42d022a2bac1e689c301be2ea2378c8b70e5e1c0c3448ae910e22bac42345e9804a1bc42f480f722ae252446688bb10c203b42de8d90929310043ac90f508661c043a8880990ae301440e4759916e1cbc380875112b62172378c0250de210048ab875908661c0c34481fe8eb310043ac84330e021c0c3a8868915c61f1460287fe8f8b2b8c40747598eb21cbc381868915c620523acca4115051bee20e8a5a8de300948ab84010de2233c43a8aa708660aa442586fb0e051bc620084330e021c0c3a886891d562ba43ac8809180a207c41886f10f89202643588b90de221023acc87111961bc442346fb84a62c4a378c2531a511b6e36586f11f2510d615b885082373bb416d40479b462192012c90b01de00940618897004a101402380ef1122046c44482db0a421c0c57e868910a2248488e86da804b009402380ef023500964a48025008e03bc44888971126222421b841d0e061c1404786890cc20a9c21a88950df6083a21aceab0dfe3b64404420f90122fac4454047804a2f9c0778897004a253c02384050e3203bc21a8759041d10d620f86af1115011e4a7843501de22241b5804710ed253e0778949004a2f9c44b4949929203bc202894092932bac077841f011d250644990f510a1083e10788088eb304dc44a44358eb2009407784050e322f9c44b841f086a24b6381868912432ba441d475981de00945f38897080a2484449875910a11b6e38186db1129248620f8a9d011d1f9e33085f88f131c0c511453385923dd21c2c53307091c9e15d88cc8e1b02cc05a801a81df03bc48546e18f821c0c38686e10cce2f947a846e18d1221cc5ce8a4a89fb0b3421590e10c9e176c29c862302fa0ac427e8b2b220118ee5da87e489fb0ac4166817d170213f41f380010512138404e8ea50c7601fc09a85990f5513f6166817d09fa352c752809d026a2eca35cc86110ea0adc6ce467795c6200a2e5cae312b23d244b74395a08a1f9a1aec85521ea22b20fac7f902562052077c0ef01860d7401282c503ea0dbc464837317160e4a1b7c41f058a0dbc88e8b8b072a105a2aec6890d310e5620087010e061d443448ae9108a20d482285a886df231c55c87190e062e4442441f581de030c1ae8025023e1c64061840103ea1f04173c6990d12172a0fac8491fca1a243818b7b114504de155902b058a05f458485090d72405a077c35d004a1b8416280ef026e07d41738373086e1c0c38286890cc207fc571842b0c9e16bc84b87e085cf0214344870311562d7444f41f58d1e07d209bc0ef026e0b14154817d05ce188c1b7839506e610dc38286610df61e241c9439591920e041ca436f918a23341b98381176a211a173c17d055203bc20088cf118e232c451842b06e60b6c1a287030e0e1c1475586630cc20dbc25590cf0aba17e209bc137201223240ff8373159504de052841d20122292077c401083e03bc09b842f03ea43d442d82e7100510be311841f058a1004154817d085e43d45538789106910be20088c510ba0dcc57e8521114104de20088c710be10bc46540ef883e0b1420080a5026e0aac0fa84330e061c14344866115c6021434c825303de1f8425585f90bf6) (q (ReplayFast.packedGroup 6 0x1b3458545a989f614343d3459da22204022c8c50d17a514ce41585331085157632f864e84a33f5c128454d84f614fe14181f313c1148654a86348a3f192c59944e589d6078c38d4135881a2bda03fc2b102fa069c76982cd0c4a2e0409a807f0a7214dc5dd83e70f65090e16685cf07be4384327853704851356408834711390cde0f181db11d905ee19b851f09ca05ec26a44ef87061a9a11fc383047d123615786d288a703dc6b442d38572075c169443988520b2c46886510f4a17742f0852d0ade311c092442f8b0e18c220bc7a711a1102e2cc84f687830f0418644019eda3cac2b743f38a621f221ebcec3040d0d1e20684ef01262b8c3718346878318141e043d182fa0b245bf43c1893a3c1c0e543a5800e02da1c9c47104450e462c485f4871f174464d43679e4614c429a8b6516e618fa107c36715d102361eb8668810b242c023c08d008e083c0428025085a03dc446838f1b062dd41e6438f81da21421b9c0d301aa26da107c42d011a023e5758114811b10140428025111a24b48b54047808e021444b4047811e02340238085004a083c1b789e513ae0214202877b13c50dbe20f82bf0b8a0dbc1eb8722808f0dcc1c7808d008e02141c88393019e10148b583d110c90e462028865157620ea1c7c08d011e02141c7840522d61c0438187510d120e442dc86971dae27ea1c8ca011e9228ea1c7c9ff0d6e29221b9c08d011e0214012820f947e27f4202877b145d02360428025041e2234042841f011a0f5c1b78850811b45ac0468850841f023c0428373112210148b587010e061d44344846912422a744114047880a023c042820f22d6224438087030ea21a244ad8469124221444118a9d008d083e20f8085004a083c521436f92b603b41b7408f880a0094042808f071e45ac38186890872353451e438f948a107c51b86d10a85083e3578a36811f0dcc042808f080a0e3c8b587030d1224845e2820e871f10148b587010e061d44344892110ca225c44a82a7071e256c428438f84aa2b6a047c085080a011c0478941112d023e042802522ae2bac0474373804a0214446436781a63df20a4c4f105460522173c2a91e8d040e076884c81f70f8c57f8509161203ec08187a6848303b42e28ec0839f20b40f087fe820711b42b7408596f20212052cb270a7e127c3af4085814a0094042859112aa073c5714085810a040c05280250482100420d84330e061a24163842d05ce0d9c6c180ed15d619da1b3cb8b07990b9e15380f7144207bc1298f40848302940128b110a9a105a081c0a5004a040a115c16b1b91040e08184010bd1040e588859d08021572075c2bd0455029605280eb0206242a086c625059a2e040be82ad15f242440598773089a306c5a84103810a0094216810304820434217410388020b9c20d84330e0a1a0c04282c717c6040c07683668207009407b8d691ab6040c0b287ef1afd0d9e200841b08661c0c376839110a90b9e0428025085a0b9c120842f06e622d2173c085004a0b1c5f182e6868b2c2457f83e308a60f7c2988f3685cf215c414889b0fe60d9c0a18df281d7009407580a5068a0b9c200841b08661c0c3448085004a09041c742e7810a00941208b1108020b9c306424182fa0aa416386250a6a2bbc591864d0f7e090422c4345814a100401280850a42106c21987030d120d141c7c0f7074a0dcc1c780ed1afd0e3e5748834868b100420d84330e061a2415482c71e8e16a41b3838f068a2bfc58483df1e6e193c2988f88871f100420d843306ce36543818eab058e0a9431784e117c621e482081a885cf1c0c34482e6846b2a7408a40a592162bac01280a501d703ac200838e839f1a243c48a04814b073c042802507e6021420d817d055208d41e0862b01490f06200841b08661c0c755817d055208d408683c087e72c440be82a9046a189420084170e061a241f989cd06ce33845da88f7139e00345cf8213017a12345fd42358c4a14d47a39171164608d20e7c085004a073a1c8c383072103ae4d680eb1769073e2008521071e2c040e7438f883610cc38186891495073e200841b08661c0c34481cf071d0e965748844871f100420d84330e061a242e58d95071e0e9431d81d91c3d0e3e1548401083610cc3828661071e0d1457f8509161203ec613857508150e3e39e838f107d172e57488468a43148458884168a431c0c3448fe51081102e2d78b6a87e72ba44dd43998e0a1984383866309561a7c5d885f88223126c1f940858a42021401281110732100420d84330e061a2416785ca873325cc37d8ae30d121c0c2a18a70822310040888399083610cc3818689052e316420582b713dd0e66399866c822310041cc88bb083610cc38186891a361a6431182970222022c41982890d451a66200841b08661c0c68d82ad119e3b64419466d8d5229c21ccc4010cda106c1cc84328cdb10044e88ae90d121c0c5118a5a8cab196437c460d95722dec52c45218a4202122cecb7b0a862932290c40119950e4e2ce87c286df1714854408d9a8a1c02042c08d085a021408a80250802455c219842d06de0e4c4648373073210be38c83cd1cf10e66381868915d2212a1c9c0f7080222ec41988c906e621840768c0d1ad10dbe464837315d60e4a042c08d004a10b408a841f0802148421987010e061d443448eab12b6) (ReplayFast.packedGroup 6 0x246485820d004a02448b981b3023a2334465819d883e1abc456411d812206cc048802522e610141b18547054606741609125158216dc2d88527023906760ce88188547047c21987031d561a24380875122c2160415190f51756274c42942a3823e0a8c3c688b086c7233c65888a2836700942158f37197a140c237856e812302441c08091080a0d8c0488399036622b434786ae83673d8444c836d03661fc21ccc42b058e101446588a306da0b6c1cc87fa870323144638f6111550d8e1b08cd122cd0be61b188a305f222821b1c77505b6020604088ae8123009420a85c101220d8c01284150b821014668844310310d8e01284150b820d8c048c8c905821014048908e86c7047c20282a119a210cc5bb88b086c3231c66888ce86af107c466434584fa09c483a43378b2e174454583b90a5a33dc09284bf0c210cd644f841d0d5e22aa17ec40307fe22ba0eac1d503b6074c40941d590de075440242e3a2e60212106c81b041a242c5ba8833083e011c0b988310d5e209a132c543104d0836485820d105e011c8b98264841b242c4178047041a099617e8830841b10144168415041a20cc20f84330e061a244138833080a316413289b3211d08368cb85c105c61604414820d104d0bf67b0882685c720b41b6882485372f2c3a9828684db0f1c54c40eb84da03aa140c36d0a4a07542b0426981da16f41d0426781da16f43348700848710b41e98e28814b029426e87c684270d5c1cf418787ee061a107c96721ea254208ec41f080a10cc3818eab211e187c15282810c5a04742c2420d81aa3eba0f3d01b002d06fe06a8a50833b0ab42859075030246340bdc545092615ba0b9c4151f7105168208016826f14d42b64133828a06fc2408172820b09cc649410187b2204207dc81107b2210a074c0090749036603c80770035003606c84430019023e0ce86f51fb1003600680d90562188c08a808f02fa257c1628708811f0454006808f20521dc2047c00d011e045407488591056230c45f87f5115222747af85bb084a14ac32387550eae1a243618c5904ce41fa074c0d91e2a0ac45cf82c707020d140378be31846336c1e685d50fe902a614b8f491d920b4a053c49b0249023e047800c811b023419b89a103ae24ca046c987142a0764484406f87ce0fbc2ae8b22801b210c037811501b204dc006911d048605f4158885903d20a7445487f5207e084c094845716290036421808d001a045403780d9026e02a442c82bf117a223c44e840d04190236006806f01b213f442c88bf113a0234459400d80de03640be81af0562188c00680b50ee614cc06c811500de0b140be800d016a1dcc2f281e705620f4422681a50252223c206910a80df036408a806f223a037c053813301ee444468680d31085029e06f884301a6029c2a088c3105622f42918d2503b21fd2053c0d3223a030c16380f722222f8c68088591056050c3fa406f822a01bc053884301b21b544158f5f01b202a430f8aff07fa1424158885903d21672054c29b1519029e421806f014e20ac45f8859053a06e4343912d111d029e461806f01b2045413491111086173c447406f81b20ac403780a70a122c2461390210a8a2ff2053c843111e01bc2068ae90d0e1d4445e882b1186376c5e4406f81b2045480480fb1086034c447840d15d222f4415877f113a1fd445f88b30d0e1a2c19a83690a4a12ac2108ef702f61a0c330836306c2083c08280a9014e0bf408080e900de1974171459d81a60a74885810f02521a1c81781a687af02ec0d54101873a0402149c29307ae0b52106d0bf2115066e8b9811481b308340cd80d9051b0abc5d6419b83362042120c2bb0d51066e06c820d03360a3408a419d884609020cdc8bf1152083406c811505422bac2d085cb0d0e1a343a886ab0bba0afc2dd8681111e024c2ce82c50fea22748558425070a191c28e856b169213840bb819b02d606722cec5a1057e1d44415859d1139177606c811515d621622d0c0d9041a168429088c28b43036408a8aeb22220a848c888a88b3b10944ea429b93ea1e0c53c424da1e609c4101cb95049a193a06cc8111086083408a80d922e6034c0f4829b0b961a2c35e83d90405036606c8858811b03b404640d9841a045440888430fea04ac14d9173223a034c2e5868d0d161aac35e8203040e09b42c090ed09c206740498a4701b228e2106c20d1179135612981ef1e72132478084950ebd113e4d389f5028624da046c0d316c616f4210820f011a19fa06cc58d01b241ac77390cc841b204408a85dd058a13545c5859d1186113c42c889d041a4112227c11509aa22fc227841503de094c3fa901303be12ac2d08e071e0217f43af420d915208343aa45dd8b3a230c415852303aa150471845cf881a083a2e5cbeb15c628e22cec8110b96173c4548beb01aa1a2c341859d0856062c22745cf970e21b22e5c08f10221356421844f082a0a6c08a91970b021fd4069812b040e1afc3328beb1151113e26a888e828f0adc14a82d1028e1b32171c2e30bed051e06981e9028d0f6609587f4831b063427d850d179e1c7c2cc8a9a831b105483b8b0717a6168429c85fe828f1aec344810f0216080c10283d9032e06340a341858b5218ca024c2cd0bc6113c02482730b961eac0c281248b971654799444f889e14e437245c58d12))) (q (q (ReplayFast.packedGroup 6 0x43a0fac1f50ff220bc107885c839f073c6508195192d073e6e1892f1c45055642f81cf0ff60554418420f8286367a105c2b9106107560ee88ee839f212409587fa839b26fc56e8a52838314d422085c9066906760e68153051506360f08818830f12dc44c4183857622920b9c1d5039d05560a187d6826f12847fa411d9d3a1d0a077c28b09bd02961fc818681030adc42f406f8e6e057424c8332803718941668b81055a028400d828908b1006e156817d014202640ff81ab17fe10c400d4067810a10b40fe802500ce0454156817d058a257c05082891579019e042890b00de019c8b981fd004a1c6404081ef0e62094c052819d1199029620182a722ca107c151408180ce07f4012871901022f9c210811d01dd02061ae8f6106ae1aba037c06722e6019c0fe80250e32232c202806f119e14d45f3842122e210cc2d781370e0a12a43f3406f880a107c052843280cf10b408a81fd004a1c6404281fd004a10b411a842d022a07f4012842d058a019c1e68b190102055426783c11d1a398c03782f902e6111c0e0406f854e18e41ec806f06d61fac18e8c7c82ab07f40128421085a2c6407b83cd058a055420284330e061a2410782e902e7308c0378e8c82ab0b1415382e1082a18dc19483d90b32082c10b83e90f5603341e887b502e50206033842d079a020473c406783fa009403383e7031a10b40aa83d30486133c17c81c11d1905560fe8025058a019c894853705d217aa033c42d00ce0f4c12184cf1d1a060c223840502aa07060b381711bf22f7c63e4183880a01bc0aac2670ab61072037c16d02e237248248c7c80cf0ba40fe802500ce10140aa8f01159a01bc05f83a50612099a037c1fd004a019c0aa8f010e6e2b3416282a705c201bc20283170132060c05a80bd11d607140e082eb074a2b9c5a8901504d1060e39b80c10d360cb41de4155880a060c0e581550e7602fc1d0826d061310741b68268830702f40c141558682072c060873b1dc62b34123832d073d01be7c78081027a387c6df826702be05b46f98fb11cfd019e0fe8025058a0a9c17080990c4618e420a863709c213ec2cc820b042e00046cb828f061201bc86b80d902e602ec3da815500cd05ce04c80d9018202d4175801a80df13840008317035e05cc7e681c1010239e4037834d074d0206202811f07ee10cc1b6808082e70c5c0c180bd07320cb40b94183823e101421983f70e0202043a8839506da2fea04cc18301660cec04c8088886302d429f43d1816a0f42210c41b1621083e3b4820f0d5e2fac471441d927a240c49c43f79192216c87a88c485f310143fb82f90fc10f9e29c85df0ca50f6e3da800286bb10141ae88b087b3111c2248590872b1ff41ca87f6848f30941238bb887a3417c0e581550515091e1238c2482e705cc47f43b98636397a1dac3e1213108ae1158e28874b0e946638eba874b38b466f8c5a8743390c66491231c590e7e7148dc919f63a3c65981950f310e660e581c709260a2a1c2cb4718d10dbe79c8b52841f083c48d436b805e42721b1ce1f1fde338a115c22b18f90d861c2845b15a62d121a2c02d20690bf66bc839d1cad09b65fd826684d302043a0892484cf10dc3818689080a099a107c92b124e1dd446d40818e061a24380875117c202041ff8beb041d099e13380d5120224a2133c10f0542238446990f511c907fe0be82ad183505ce67d8e6306b639e2048c2611c8d01be72e8cf3195a0ed4741402592160834012806f01220a9c5304091810a242c106802500de05cc12c826704d207fc136840322d61c0c755839701ee10b45ad880310c2458489285810b5e0242134c85f06de233a0ffc1ff05fa0d8466891891161099e5ba806e83ff216c1b788c880df0214037917305fa45ac38086f3072e10b41e6841b03fe2bac08e41ff919622bc1c182691c8e094c42f406f854e01bc0ff81ef04a6099c201913b22d5099e0378085080a45ac1b082670e021c0c3a886890dda30144588beb1e5e29d440c4267918a334446641ff83fe22c41b7885483ff106c39783830e021d4437981ff119a09a4430406f854e01bc201916b0e061acc08ec397085a0f3407b918910aa03b46c1406f872e10b41e68085054e0474129806f118e232c26a90a70ff502963818689115e2fac40b406f858e1894153841500de435405285a917e904761cb842d079a021420d80f7023a0bf446588af10be45ac1c18266823b105422190d51b061384076885b10060a0442940918c26185426283ca804b0094485811d012109b61a28b8a823b0b8c58880ef91721abc4534091841a242c0128085116a024445c80ef101e0a9c45a8405023a0964589875508d22dd445d411d916a1fcc0ec8cd111760b1c08e825310ae050c0d9cbe31bbd04763f988b5116e12ac0ec82a71c0e196c26a8f0116be215a077c0911172159c44d4091854e0244221880e812318e444d84e105010096012834101dd020652b8beb12d10096485820d012204740128173018609641538b8b04f60d1413681b3004a09b404043358ad615b425c845a8103107c17e8081054744ec2194081883e0bf440b888511460dac040843083670bf4467888703661a24381811f158a22920d9c9f911610476061802502e6047417e81b319a20cd20d9c8b113f20354357868b07b619ca08ec2fd06c1) (ReplayFast.packedGroup 6 0x7bc13045178656133a28acf6110e5106e275874b0f990cf6536823f14f50b4e74c8e950aaa3a0a044c17f012e022419e851485970a5c5a0423f85a622ac5c786b71e92035426a88c909de1a2c16588450dde123411f88c685a7003416982970836144e83385870e921bbc13445098b7213f615d8ba689f7104c36c44f39c5e44ac71644e59a521b3208ec11d0dfd137e7b68bc289b3111c28b44d581da216a104c1e90b1e3b8208dc00d02360aac270840f04121c645df83d0841305f415480a1034a0a2408d800d058a0b8410484c387a20aac25bcecd073d1206566822088b311bc23a856e813b0ab41478b510ef2027422c446b89d612d2234c2ab07321f341ec445984e632ea227d01b22f500960128994811b00940464441804a113a080c02502010036012800c886f00943dd4013804a004a219c0251fd510c60129110885b00946ed4421804a1ef220fc0251055107601289a486ef00941bb441b804a2a1a20ac02514610dfe012837e86fb00941be4407804a27ca202c0251471100e01288a887ff00944f643f9804a29da1fbc02511650f9e0128a7e87bf009443f43d9804a223a1e9c02510b10f46012884287830094436439f804a22fa1ccc02511790e5601289c4871b00944084375804a25aa1b6c02511f10dae01288ec86d3009446e4357804a1fd21a6c02512690c26012893285f300941ba42e3804a297a16dc02513450b4e0128a728583009444e42ab804a2302151c02511850a060128a8e82330aec08c426582fa444c769420d88d63ae20fac413087d06ce3138629024902a610685d3098606cc57a84c50792044c55883fd01521f8c40e8831105a208c40f82b709c902a657a84c3098a174c0d9820d022612a40fa82810546099443280a911150a8e4338bd70d522262140c8c710e622bc0ec898504db0a5c7fd8f4884cb099443788ab05320b4c76489f884cb076427583690a4a1c942af886922aa1caa0facaf5098a083408981f50ff61fa43fb87250fd907d62628907124607d448f420d87922ad20fac4c30366174c57a81f512fe1aa448b41f5898606cc2e984eb0f9a1d3c333871311ce0adc0d841b383660706166903c83672cc4871419b88e213220aac271199903ee0128bc91185035e0128a5f149e26f2042c08515a23932042c5810e222b447274067804a03ea023c0471256162447a40478b0e163447e402580ce011c20f80250d5e035c41f4025810a0094485917301ae2122012c0d7008e107c01282a31091009606b8845004a101404282f910020a8441e82db0e061a2462c883e808f035c023884a823f160413440d781ae107c553411b81423ba206bc405008e13647f24025808e00941068833083e3f94344870304c9009608d841f004a047c15180d71d6a1a1c3a88bab1131047e08d8025010a10b4202811f109233440cd8844823f0b0420f8fe515da1a1c34487510e0611a42a188ab10d245cc457411b808e047c4588025008e212c1ff8543217a1c0a023c90b02aa070404280470552006c221811b080a21144248ed90e060b6c41e418b814205f415481a50036410208dc04703820214050817d055206ac2708443080a0a747f287950235011e04281b3031610ac0238067108207d40e08085036601240238415232e1604033872f0e061c14376866104d227242c085fb095623d20fac155008e019c4224047808e06ce03381b3018607d413682810556019c4a6877513750aae0d980c3084207d4033826d0d5e1014140916b0e063aac1c6894a8503030c21081550d5e271a136c30903eb06cc06181f50236100c3b78fe50d121a44381874f05b60e344b141f58366030c0aa81f50806035c5b6916b14d907d63b78a808367019c0d98155069a06cc0fa826d0e3a019c21b87031d561bfc4a5426d80ce055438e89c683eb06cc18441cd81aa272a0d9c1550366046c06b81cd06da3b3452941b38236100c0d9868f16e107060aa81c1055607d41068085004a110c31c84e1108a20f4140880083eb0704023c04703ea062a0e0c025038209b406188491082462441f426d9092211c7b0883e83830704061811b1fca1a443a78b1d09c21a2438184030ede00940238155116a1bfc16d80c312c641048bd41c1823605540e041cd9d9a432c53d41c19fca1a443a786890e063b348658403004a29ec16d81cc8237055406988c7053a046a0d9c73521b105560aa80c300ce0b1c042826d06ce07040a28405159a2f8c0d987f306ae250c58d898282ab019c171815517ce0dac136884086d743940fac419154d05560aa81b3810a051413682c71002210480481b282ab09b41b58085028a0b1c804842b0ac6193c12f826703ea16bc2798155102d0dae45c8ecd116d0d7622d835486af1fcc407812b03a2364c0a18856868f219c1a38804869b21141b6883c867709cc8ad43358f462f42194c0d31355093612685a485f3028428982b11da509b63b7841b05f209b43b7830980ce212217cc06705471abc41f426d810a45cc48540178a16005c13380a11a9501fe31282cd03fe2e0403f870d09c2143c2a680011d6d06b616481ac847f101c11f426988123cba133c145159907fe04e81fe84a708344bd402583fa0092121c2c916b108d61ef8c00842f101c56f420f8ec636fa0d9c7e5106a08340a181d10365046e20288a30236)) (q (ReplayFast.packedGroup 6 0x3dc218800d03ee04041c681df01a6351c8288d0283ef2a240c580bb03ed08b606182c7045a10c407b8be3083e07646a8814307a508b6791863f077e2d9210bc2c717160e7a0fbc17d058a0aa4774802d04ca02c45a441db9d9a10720dec0d301aa252a023c5a708f6011c69541959526065464a8193194906560c881951b75068e566901080e701cc02441858666068c024417388b20bd20a3c4e51e35042e15f90608093042c02488628217044c1ef4049837a21dc0c2814707be0124246887b056a1aa2024c1850886042c2a38049059e208443d817310720ae459b41bd821606f43ef8806837b0614158834107be051c3ce827d153d06160858049037a06145cb874f0cce1c4c4104185830a21da0dec10b0092263c0ed820b0495061614b810b050a0ae40ed82d70d9a3aac44287d5163a201c270844e828f08b4443410b830a042c0a3804907be174c4be826d10f5051e0c28049045a051a085c185009208b40858147932228a415c826c8217085c0c283df037a2ad41e79009052e0b443668689051e0f8c29081470e2e2b8c08581f701162eb4283824c851f0b3c29b4217910606140de8217049709b45134217830a085c43d41bd85720a120c2c049030a06f4125898d03ae2442125c24b050b0124410424b84960ae40e981d7110a220c142913512b90a1644183df0722103c14b82cf11e609d44278bcd1ac61b3213ac2e50871092e024822d1322075c48a41bd845a221c1ef85d3109e0a5c0de83c5049506f61ef85d3109e10a40b481bd049721ec590887c837b174438783ba830b2204024814703a620820a3c3df20f2201a024c22d110e092c1ef842907d60b3444081e1037a2214209848d0c9e20e42d787df10ee012444182df028e16040c2884e849708b444382cd07be092c3ce8806849722141ef83eb037a2202118c50b0add08b615d86a910f501fe15d82990dba1aa40d885f5046213f403f8fe683ef26c48358a1c82d30f848bf4019884e006207ac0f50c5604e485c81f70226096c209907902d215ac2b68ad709ea12e4071827104ea38145a48b1e83ef05a42b6862b02720f2425f86090b4a0bba07ac22d0a0213d43b0800d08260a1414784b90c12183c27b863703ee09c4124824b00c203d2147c1690ad90a16116800d082605a421f83e90b9a13dc25c856c845b15ac0b4c16900190796069853282d30adc18a834d0a02141c0b4859503ca16d461041e5851e0d320b4c2b702d202f418a8ab5082618dc308861904e209d424d869b038e30420b4c34d056e13d428083150a5642e40f2900b01be068c38b81690c221d8407b837b1a1105a685c82b703ca0c54295900b03461c5c06f834d0a022ad483c851d0a8e16541168fcd21860ee41428bd51a1e345c0b48c2e8773348c68f8d110c4230ca0f2c34d0a020c5420982b7087e0fa485c83330b6a16547aa85cd03ca096a1a6c56f062b159433d822d0c160adc5649079163e381215bc2b70aca182433d42e39a06341c6858d05084232e215bc3c90ade0a3e2838f6c850b243c474890d122a235404781d3109e4474482425f8cf60032116c59b136907e665f8d6b1ae210846b641ed884614220dec1bd0d9a0b643f541bd85321a2462c887a819308ec03080c902b906e62ad8e9282830aec0a040c98192323c7d8823b00c2401425284a3034603cc06583b7084e0f7a064cc8f1f6208ec030869b03423c9c0dc878107da0fbc2138cc501923c0c0de8115001a111c16282a704b22e041479049227244f20dec25f001a111c22885ab0c2106e611d8061019603ca086c02d02290276160841f17560a8a040c5bb057e187c0f487510d8206e43628641045a107c0bb90dc80ff15c426985c30b25006e00d81bd111206f40fc811303fe18941668b810e1a05f403f801b055a0434044809d069a3bfc132808b081a0a1443989230102299414b81e303d90a160de81ff0c4a0b345c0870d00fe006c156810d1dfe09940458767113d06f60fc811303fe18941668b810e1a05f403f801b055a0434044809d069a3bfc132808b037a21cc44a8081062906f60fc811303fe18941668b810e1a05f403f801b055a0434044809d069a3bfc132808b081e06f4432843522b106f608681f90226006c156807f059a07fc3128b810e1a3bfc132808b02fa022404e834d037a21bc42d82b7062907e60ff8625059a2e04386807f00360ab40868eff04ca022c1cc81f9082a1d9c17141f985560f640dec40f083502763b9809c834731cc0de83b918d9011e02381f9127d00b60898aeb07a2068c12b8b0115d60e341ab806701a600b488741a383462bac1e841a3896e04e600682aa805b0624861904d20a216b409c802d1916065468e4199850a068c0b281988243104c0064117824231240af811683f318ac02389290b1e23ea07acb8303f203d21b4c36909e245e448c44f189da13ac46b43699122237c278893a869b0b24846402d9c1239240b681711b6200b46324309869a0da41b6911f0611094616482508a73034c42242d385a615242a5854f1d2514de4ee89f7144a0adc136453584c22f2a299c0d5072904860908dde82830a540a082d48a57109c1e281f48a4f0ae43f144db9b12320407e8d3e86ab136c1aa43b9863231ea15ecc3f0c9506f618f83b881d7050c15e86ad0d8203ac0de45258446) (ReplayFast.packedGroup 6 0x4a4202917b06e903162d381e501be34e202ac199018a01520dcc559037104ae0e8812a867f09c47e9433d86b20d6c674412b825636a2165c48906b2154c1654337884e0f148b1404781be011a17ec2fd1ced0c7e67c8cc1073a33b2182c2a502310be620582d085b7105c2968c3e83b70b6c0ed825285cf05a4213834f1ed902c611680b085970b2c18042cf80960d6c14a82f885973d8c18242af809a08a42e342959ec60c7a149c00705e909d67b0807e843f31dc73e831b1cb5080e6b78e37073a39120aac1ef055a0a240be81ff1a960b2409181a4826b04d410f4147976e0d5a067c2590e322c045c5827b1712044c09c80cf06ae051c15284f902aa056608c807e82ab131430c8617014e15b2067c2a91716044c09c825904f60ad41738b010e32033c0a3c15902aa3cf405f83d3083e0d5c0398be8819f13842078147019e2fcc1e587ad030e184a067c14709c214740c7821f0c26033c2d787ad1d7e1a1c3a882a30c8e108c1fb418f881e061e2c082a502ef18c43a6866513f201fa0a3c6090c0612e410f900f0ed604d68a58b5482672fcc1e48b0f1e7a135c0538bf6823301cc34040eb878627a203fc0eb101a034441f807f1156100c08980df10d2034c0f08d2681d7034441f8403045a22bc20780eb022621a408c85d3164a215208cc22d115e034441f8ecd115903ae45881870805034603f88ab08061fc4068880d03be03ac2148119055e1f6c3e588270a3e215208cc07f1156034440688af031e16fc43440eb8806080c458807f0269034603f8403045a0344413801b022622c419e886881a3100c11688af054a187420782ad0fe207f403f88ab0eee07640c7886902320ae445887451d8e1c6c36586cd0d9e138427584e909c61ab434486a511160284227917b028e3afc0d58af5025209840688177115a04cc11386c50b06195203fc40301d622c403f880d030f0464101407f81d622c4201811310d2061c03f81dd0fe1063e089840281d7100c0c7880d01d6080e0898868831f100c1f58827022621a43f881d70406063c70642038806044c43483eb104e1fc40eb82b920f222bc20787dd107d063e201811310d20fac41387f103ae10a40c785d301522d2c42a864b114e050c0768d50831f100c83c88af022621a41f588270572103c13a8260830f03ac45882bb030e2aac445418781d622c415d828d0a0e169441f80df0b02034c3648d41032e0a4a075c40307d6209c15c81d301d6061c1f1912f111616941468bad0a0e43cc41f82710596022c101418781d6100c1f58827115e22b43cd86cd0d123afc06880cf0572074c207871b22b2065c36786a5052a05e430e86db0d8a1ab42738ec70b0611943c2883f059e06243bb87f1066e04cc13086f9044e1962075c40307d6209c0e985d307e602a407a8855114e03dc45780ed0f221e6c44586cb15ea1fc444c830d01d6062c6ba4135823220340c388aa823308b445782bb067e01fc45787d10e9e2c7427081190116352c3f881d7104d01fe4578135101a103c14c82bb0c3e1ddc3858f931d8e1c6c36d86cd08ca139c3a886891d7e12cc44c80d1031e1094362807f0c8619142b986590a521be209ac8af05320aec09a8827166a226209ac33d115e005c445840f05761c2c09a871b173220fa19ec8ab115e0cf40f187f0867f1b7441f433d85323a8c44c43379d8e160424043338e9e199c78d83c0814f15d405341118222194218bca6b07d6266a0afce131bda057c6dc4075862e01d2194c31709590c7e18b8376863b0c5c1bf4305862e0df2181c31706090c0618b830285ff0c5c17f42f9862e0c02038c31705f10126038804880db01b4024431b863a012218cc31b00910c5618c804885f70c7c02442bf853a4422158c2bf1cbd069e0d382b085cb40c426f42df82de0f7215ed0e1057908362b2820c833712640cd42d788de2bca168c4fb00190b36246800c84ff42e400642138846084a11ac1b30f61088e0d98b4e842b08b440781e1167e229a061ca211f0502a611183c5085610fc111838f078a10ac2e883e117420edc0318f1904461744054827f0ba60854061825a81bb03a405b80dc842b0854111c0c30229085621585d10ba60f1410a8235087d08561e2842b0f52174406183c521d60cdc874827b04e209f41c790b904460b3430886170b3e085475c8ea5163d0b3605484930996167c1c94223a1d209f4138827b078a0cdc875838f2172174c21582cd0446086c2cf860b1d72192c7528e23048e0da2166c3c5066e0e3c2e88e05042b085430880a909263ca2085c357001a0aac08084ab13be100a040c10b07aa18b40408742857f36041ce8e8a856f36fc62f816b1c050ac67258e3d0aa6381a147c44d16510a168798310845b08b422182b102423bc42878cd2849b1d946b7424b8242262c00640b7802a004405b422d8562110c12684791e2e092c11682f684970484158824a849b048415886368497028419f40db82be036a116c009000e427c06042178a720ca40f1847a83f70dc402441a783f6069c70141fb8ab6154471f41f7867a283a0d3c54f1c15062e17d80488203085c1cf83d10a8e030c1638625001a08b40168913086203dc0fb815d1686004408082a902fa062c77f81fb2082069a0fdc02b03f63ae2080d0fd02020e340ef8d4683ef151c061822d005a)))) (q (q (ReplayFast.packedGroup 6 0xe64862810b0066150404080f906d5005657580330732027400a8d7f004b156c6b4401580c23622007c02d018a0ab40308033073200240078015021205fc14780af00a61f1c0ab80f301121504012809d06ae359c6ac81671b0d0226029800f002a03141568009051e04240bf82c704220b82029c0c502fe0ab404b81ab09c200b4019800d0556023420f8333163900b606282ad00660034016809901660222016c0c5006604541cc802d013a0b140be806101a602d40298fc9187a35a46c4817106ad034e0628115058a00b40ff817d055a1dcc5d18fbf04f2067c22b40c5818a003413a82aa818b03141cf40c381520e52051c54f1c61018608a802d01a604540519057058a2e2c051849902ba035c030822500660e6400680e10612030c6e740d7814612640ae80071d62415c0698115001a0aa438c8f81182a4204050820c81a700cc05180cf893211bc26440a3822a035c06780a3017e02f454480e504b204fc0d486b101a5039606780a3055202fc07281a504fa0b82072c0a301ae04fc072827d1715039605180cf017a2a2415480bf03560b84163853d01a5035e01980cf014602fc62380bd1ea6072c069c0f9083d033e05180c500660cbc26740c5818a00cc08a8e0d04ae096406b40c580660e641ab80c383be0e32051c1150146030c06280cf0be200cc1cc82a302020d5a067c02d006600341e980cf071a0aa42688a89023602ec13240cf801a0aac0198399023a0b02062c0a3018a18fc12b8033004a394a062c0a3019e02a41ca843101ee356c0628c3c819f00cc012854106da37fc64280c582ca0d5a061c2dd028d028e1ab8bb700660e6400682dd06ae045c2388f531846028c0408aeb03b607641b640a3806611c47a984d11599020620f8033073207646ef8e310a461102033c00d098500ce08a80c5010200cc2b5856d09c2019c0678259054e2e2c13d8139081e061c1b74067810200cc5f9835700e6019c09c80ff07a1019e04080330ada043403380e503d6415c09c83570ad613841e9841f0286028c1e8829f081e034c0c740a3821a107c04080cf04b205ec1c6406786ae028c0338033010215b425f808107a62c04575813b071a04ac1e840a3821a107a033c10d083e0204019856d021a089c82b80f708660d5c0a18d530c1e355a019c10d0a3a00cc0338357083e0a8c1fb83d3028608bc7ec4067810200cc08682c31602298412b8aeb01e2028c0ba8a2101860e4c1c681450c06019a0a2c29b06ad019e702814501a6019c6894145821a0d9c12940a38586298412b80f10bae2bac580874722fa3244122800f000e0384060824d066a028a078c27306760efc1244033821a020401982c314c2095c2ec82730676092407887468067020401984e10aca05243d7814504b2060430941498066135c040800d0292033c12c8b8b0a362a5c23b8cfe829300cc0a490c302ed05e65e590a5050d0526040813906ae0a9401987ad0aca052430883c702b1052609c82a5081e00cc2708178806702042b784bf0972068c0a481d1055200cc141827d09ba15f41708aa1024a182c2bf41d1a09a05da0a4c0810272043406781488347020479e8145019e09641538b8b04f6068a0a2c267028a05de0868357071a0f44095841e821b04340408f3d027205dc1ab410d8102043408a871903ca04e42708ebf0d221d3c1e883010102045438c81e5027213841e8840f054a063e104807e8303063c09c41798b0218c43a686651d6a0f420a4c38d083e05e41ec814903a20d5a0bdc1d11ba5020606282a3021a045409c839f07a60b0483287550d1202041e884b3011606041448305021a04e408a83d305820e7c83287551d5602041e88181163a138415386890966022c0bd81aa83030e3420786891d5612cc58e8baf032e2b346d4417b830205ec2b542d585320aec16a8fe70d9a0f545c243ab87a2186c03f43298dd60ca21cac43108a50e4e8428ad50add0c061d583fe852b0a54180439188ea334a1c7c3830cf10dfe1c38aa486eb23ec49f90cb12510db62a0837484a315a41288544869b0d3455740e387c6038a1b3c1d106d90c16154817d12be0b141088b0c82333c1c1d040c5822a031409c81190e6210c4152919100fd031608a8119027218ac06283670609031621b83cd01890c1608c80df03ca10c407b8d0c823304e408c811482ef0c1403f4119854a10ac79b8cbd02ee13842b784c100fe04641ab4177815205dc03f8587073d05de152840f02ed0df6011816b00e90dee4bb858712e90dde0fe80e0855f123c157430780a20c1a1bac0251c610dce64d81c116cd0dc60f08b3e86d31494131434d97b60bec5f84313989a144215fcc39062a30d214ec7511dae219a140c58105a107ee21387370f022a920f4d0f31f31073650b8a0f0a262842088c1110c9d066606981cc82530dcc11e82ef088e04a40cc84010a7106660fd8c7901fa0c6c6bf8e7906263972094cf2b06e6100429c81fb1cfd02062dd8589053e020207dc75101f5027600682ab054a10c42a380d700fe035462c8c17096a1a1c1cf84e109d613b43a880a907b20e340508d4b0139035e00681e501ae10dc06f85a71a85035e1e881e5001a04a41cc90cb080e0a745908c5907ce1a1c34880a90ea21d3c140904501ad04a61cc83f907fe0e5420784b503d20afc27084eb09da) (q (ReplayFast.packedGroup 6 0x1d5442f81a90d1227c2047cbf30a3a3cf4270802d01ea21cc43a81b1031d022e02480f1011e022a0cac1010b02017c0ca81ab01ea3cf45f984e10a3a0b5442f88b903530a5c0d441ab81ea00b479e887309c237320cac1010b02017c07a8f3d09c23734467405f80be023e07a802d17e614740ca81a3035621cc0478a85052e2c8453e408f811e22e20d5c1a3032a2fcc28e8f3d09c200b40d582d5036321ac047c08f00fd06ae01688750532068c0ca88bb03532c8403f41a380921db4262877d17e63cf401681450f5a0404007849d19ee096a0cacbf30a3a3cf4270802d01ea217c430818f85aa2132045c0f51e7a2fcc54b8c090bda17bc239810080bf017c03480f5005a255c340807e80bf022c2628049030a03045f9818f00be051c179418f809213140c280f51e7a2fcc22c8c090b6903be22d80ee830313146518bf282ff01240f4828d02fd04b62b7856b0982303a094ce6f1d0e0c64644410385f205da026c483095e3d9402640d381a621ac57086a9036229ba069c10317ca030e354807e8093030c069812d0092030c30780930c0e01ca042c4d511690126061818f010a08f479591450cae04a40244085810a06040c780c302e600bc04940858302063c061901b005a068c7ad847522f602fc04480c301a6204c45a80850329068e0c0818f0186024a0c0cfad05ae06041c2419187160d420c7c0d3018604b20c0c0d31442030c7c88180826b403c09a417b81ae031405940bb82f602ec71a82fb1c7102ee18d83191c79012605d80491a620c6469a40498176012417d8d2e83170d247b64181a0963ffc049c18b0126060418c8c80831739fc72e831b18f1060618a809282f7317c62e831518c5058647881d703ba251a098c3cf004f009c06280c3026200b40b0886f02eb22d411f88c482c3037c01681610ab2085c69b4161805a030c89040238046286c34a837c82630cac2b740279ca200b40618262803f007c0138c6f18ea0c5463f4027804e0bec18c8e64804f39ec18d8e58803f2474013817502c23c1c0978dfb003e0594715401f9e0e37ec609803520963e1c6c28e9b009a1a74786812d01ae0e8c07e8351203634f465a8dcb15b2007c22e844702620ddc18841758472300a0b0c02718fe04be23782931e15009e0978035123a04b480d8c4508c60ebc61d83ad1d360e8c06980d7072e2adc2548c1306a230ac783802718a20584026869d1e1a04c40fe813f19063ea4142413f8be6068a097c2fb1d0104b6187830d088e0a4a05dc2bf186d01ce196802f05ae3d6c84e84471f8e15bc0bd803e80db04fc29d404986360c5461b403f88de11f403680bb017e3b74096803f06320c54640403f85a636fc10f8c7900e6012418d8cf11c3600fc73d412d85a6024c6358dbf043e383c72c8ceb00e6012401fc1b7007d024e73382fb18e101b676e806d08de11e423e844f05a604b40a580931cd2399c70b8e6b1b7a329c0b6812e81270b4c18a80931d2638b46e8819312c9052e12f8dbf0ec63a141bd896c81270c54049412d85a600b401a80d3102606541078315010a2964049c3591d2902160c58a51071e281a036cedd1e1e11bc0d482d31122204c0ca820f01260c5418c823d185100d60968035005e02fc078909d1729018e15882fd0ab612c201ac06d018206ac01a802d025a0d2c80d899305ea3e442238185069a0c44783830d1f4e018c01483b3049a0214054826306260982042c06d018200d47c8818505ea111c1888fa700c61b5c096901b13261124783830d06960d340d580290766021462b80a1005a3b7416981cb0376063a042c02d0496051c085825104c20214143818080db31f403682fb00e602ec0e0805f2076406c7838f0b1c423a246578df51b8206440a5406d80e601b405d81c1207638646548e751e0e37bc1bc8e7317ba02ec02f800302ea18120e0ce63063239e20dcc49309ae3b9409280b501e603c4829414b8aa6052a0d5c09d2061068e2b882ae833f00b4437418f931207544a2413f823604fc7f1418780d2437c17d84da825b3cac177823d05e2111c096818481df049429780ee821302740848ed0830308841ba417fa2723f52006c1fb001905ee1b9800c82ef3bcc006417585ce00320b4c2db001903ae075800c826704cc006415d866e00320a4c3170019051e3c3800c828b05a40064019803200320a1c1f5001904fe0e0800c82770fcc0064139961e0032095cae50019047657a800c8237326c006411595620032089d03d001904361f5800c82171e4c00641018b66003207fc5d3001903ee349800c81f32c0c00640f3956a0032078c7a90019039e468800c81cb41e400640e19efe003206bc4270019034e1e2800c818b0f0c00640c38792003205ac429001902ce21f800c816310f4006409d8822003204bc0b1090d02360068c3f09ae105a044c4f30372155c73f408188760032033c0bf00c3003424f84111f9a0d540924053801a2e941bf40338396028477f80e705920572016c113001900561ac84890529003e556800d802a045400780c50066003415583d1023640942344015883e04e400a842d001e0f4400a803307323ad407d8686802b04e40628015005a2c0400783ab0781005600a802d801e019a00ac06100660e64054843101ee030c6c4855b1afd003e08a8aeb001e00b400a80410066) (ReplayFast.packedGroup 6 0xc7c042816708423552007c0d7070e014c87f800f15421cb2027c2e900ce026406c804f01ee0b24073832d05ae1752073c0af20822e04566404f817a00b4196809f01ce12c417487ab05ae06bc1a081030592070c07a9041159a02841168d4b01c6138423f810f020e013c18182cf0dbe0534086410f81a63582086c201029e335a083c0d31abd040e196809f09620ba416b834100ce071c0be8acd01eb36a42488c9f059e057c0b18dd481cf0ba43d5809d09360494784833919a9036e152829710e5027e04f82e90646036c07a812506720164190809d05d20bac0818721159e0264073410380b2310a063c0c7071504065ca80f081eb027c1918059094a0e82074c09d02f5032e04e812506720d72063c2610196031c082836881cf035c802830b0366117a071c09d024a13fc8c240db813e0c8c02c80650741034643581e3116902ee092875b0279027e05d8b69013e046205dc09f1e0e091a04fcf0722de326424b80d7013e11c408b409f813e133202cc059200502a608383da814b02946208da902e236ba052c0a518c605b462a40a582d641ea051c185018a02ea04fc04901e1023e78980888107387c0518e2c809f01440278d5080b7112c8064031805a020c452808f013e0a34018800100b617c41e79009021a219c5eb80a500fe111445140a593ce44d44f5409f8062000402d85f1079e402404781e7021a037c12e80a513b2279c4a8898101aa027a052c83d0f0601fa04fc1d31a39023e02d808f1ec2027c1378a2c813f029404f808f0002016c7b08ecd052e00c42f88961079e26e48048d6320ba279a052c05b011e3d840418a56811f027c041808f146a29ac07280a512d1023e04f8083011e052415c8d9a813f020c505809f011e282204fcd1500b5023e000812111b1020e041808f0062016c2f880c5005a027c14685070b4a43cc7cc856e813f3464048c2bb0185023e048808f005a280a047c091011e016c7b0802d1411024615d86a900b6023c0188a55145a1adc0a08a4d12c20314172408f8242020c0bd84008107016c31e802d10ce0a5c0f68023149900c602d80350002023c018824b0106024452a8a2d005a39e468c866b0fb1024602d8035000200c41258083005a090468c408394ae3d845354031806a000402d809f0062024452d4031810600b401880e5011e00d40008a05145e258c052c1831555027e0478031006a05dc168810308ea0e442cc84bb0f9e0612018c0350002016c0168030811f00b4047409194ae13bc4e0408f806a02740bd800100b617c4018828d04c6391a041c05b0d6e00b4433405b9142011e024805f006900c644d8867114a07b414c88a280471b1c35440198456008c6e44001810600b400c80b500be000425d856504c6046c32882bd04e2016c018850b159a0cbc3c7804681170d641af8ce480b704840714001816a020c0168019021a017c00080e704ba192c02d40018ada14c43be801909c2000405a8083005a04343248031013a140c285850708b608d4159857b014900c60458019021a0cb423a867d00620bda02dc179008e039402d408b816a0064086810b011602ca041c4590032138400080b5011e00b4086862500be05a413080910a5a14c409281f3013e044c13881350aee3e7c05480c10162020a054c4e1000203a4053c34f05ed027e048852d0a6204940f9801905f202d40b4805f005a098404780c509c200043128649014e15e404f82ad069e146a04fc0b502223cc45a9409180be00b405a816904c2023c00c810d023619442b6827b04e212ec19882f91dea348410e80dd157e0302047c02d016a0064047850502d2017c048408f821603cc016805f011e034404f8871021a232c449882f0f22205204fc10d016a006405980f307fa00b42708957021e1a443a7842f10e6082c0b0826c811f0354068408b87223c4c33e803181d2030200cc031005a0062018c0b5028605dc0134019803202d42b784c102d2017c130856b097604b40869057011601e41a28f8f01821e3c04f80311e6a093402380c5016207c47e0821b04ee3d0a045c56f065e15bc2608019016a05a402f8261021a415c06082f7014204f43c7805b80b6149c3f4405b8fd201fc58f826c803302d42b784c102d2017c13084bb021a023c089827b04e209f406e80e9016e016c054808b00323fd2054c02707ae3f6a047c10d01d215bc25d812d0bb604dc2b584c108aa049c053810d0116009c06e91368117042c05e8bc080bf017c095813b015213140248f3d169a3c4a02fc08b1e7a13840008bf300be023c0248145098a03d412a81010b0211cc3008139028e05740bd80190bda0f941fe80df030208ec0be8243052204cc0c78199021e1a2c35e8849040a081c13587dd01b61fea0c7c36517b2212a099c13310e504e6080858100be095479e84e1011e03d409c818f10e626bc1528bd8831f04e4080858100be095442582971e7a138407a8bd9119d04e679e81010b02017c12a84e1011e03d409c83651172017c12a8f3d020203d404784e10b0206a409cc873081e0a94099c6310e9a199475a88368203017c262877d020211643b0408f84ae022e79e813908e604ca02fc05f1e7a11d45f98f3d028e03d40d185ec80bf017c07a81950b5e3cf45f984e10a3a022c20c808f17ca063c45d81a9871e01fa0c7c2d50c8e))) (q (q (ReplayFast.packedGroup 6 0xc846bb848500160d046bf832d187a011400a8d8d010202c40628b3b21920e2c6c8845108aa3d0c0368d8f0a8e11842f983290639002e1968c3d00723434010808101620c846bb8045065636242428d7f018a2cec59e90291a9e05bc23186a115e2330c6c6808707f6011c31082df00160bb42a3855503120e2c28c8d8a807335fc1908d770656362401c8047064235dc1958d891afe013c6c585550c42353c39c8d72809f00e40408b3b167a452c1a74047a0520bdc6a784750c4215546c540418fa609a201ece811cd20c5474940379f663e94183402b805600cc000804e8057011c015809111760a5c01b88cf0a2601fa01bc8bb052e01fc62c84ef0d16212c377811f05a100ce01a802d006600f4020807f048200da020c031049603940008875100a21ac15085b91cf221a41c18c5908121bdc109403d805a010401e88728083024401a8001119e00f613a8032806f0004125838f117500ce0238035000200b4438802b8e4e030a006c00500b61144006802b00ca0bac56690410066056c10c86b48067061400281f3055a1154228844b006e19d4028822300ba070c019403784c20d0c7fe8c1f07ea15fa015c00500b60e92006c00500b60e82002c02b000a002404f8185001a00dc01e8fb10bce037c7d3825500dd00f60048e46806f0014004809f00560614237800d097a015405080e2801b00f4004802b000a027c175818508de00b404e8f01001a01041308061159a00dc0508155018202dc0bd90430bcd01860028009013e0614237803d1e02045a02acacd022d00f6004803d006901061318ad50f1d00f6004805f000a027c0c284bb08de032c1a580ef007a0a3489f80a1159a01047d3848b022d01060c28221022e3ec42f3403d800a027c02f8009030a11bc820802d04c612ec065834b01de1e3c06f8b73049900ae01a8009800a00440048041005a00040628049013a02041b0856d046215bc608849f007a41bc566802b0a0e0d2489c8055018e0fea020c009000a0e940408011009200b4006826304c203140048005015e2b340508155018202dc1c581090f3e0e8201fc1f7171e21ba008c009000a027c0494009805a0cac0248009001f124c7e14009801e0cac0248fc3092a12647c880091f5a3e8c0bf839b000a1e3c130826306d244f4626810503920104060400f8092145a006c00d000a0044007803f02a60544054805105d23c02007c005013e003c24f8151015201441958c3080a319c4052403f85920a1c3c781ad039211c424a828a80230014030801100c6027c1a0803f0f720114033403f8f72014401f4061819e0182033ce011c0600547054061801a00140529041159a07bc10c82ad018208b406e8b6e8023001404f8c31001e2d9c07d80c50e8e093c7a98061002219d40c84063800a027c1a08c5f18ba018c633848906b231542a98071140e298c3738f4d047e0bfa031cc5d18be30c462a800f015a30b4210832b18c5003e14390370f1d0036002809f00c6003c7058c551c020034701400f801e31743dc817102d638e40cd8daa80c7001404f8c31007a1ca47a9802708da11c45b3914d1fe22d5c3c78fa7038a3efa01ec005014a0a1c1748acd01420182007c00f007e014401e80a3034e2964503823f14c501465de82cb00d60144625403d83363c8415b803d059500fe633817102d605947258db3033637a2007c00f18ce38fc0b88165067a392c7588de8801f0d640458c5f177a05c47588e3c801b01141a08014800b00340078053000a017c00080bf00c600b403f803f0a2a21c2031c28d01f2141c098403f9b421aa2002c00d000a00b4031803f000a020c0068057013a03ec0594005813e003c02b8053007e001470c8341063a1b9c7a68e211c2202f43ae8cdc800b02f4006800f00a6015c04f803f116a0ba45fc8069000a03dc033807b0baa047456685410eb602ec3b084a680cf06846738e411c6e004c71d400580ee02a41748bf900d2019c04c832702ae0ac40b6800504062b3401b82370466028404d80cd02460ed204cc07b023a15046fb882c80f71754566822d005a07dc1c78681054a2862033c31f064e33640b38cf480c7078c0ec881e80af003c1968053806a013e02483ce807f0cbc00bc0350092133a007c00f002e0cc402484cf02fe00b42d280db02b1005e006809f001e0124062802d002e02ac7ad901b00e600fc5b383270b1614d200bc0ab0add003e06b80f0801b0b5c016800d065a014a006c00f001a00b401a82e900be14bc13080bd00c5003e0068017159a00bc16b8bcb00ae0d8403d400d813200b404f82d7017a014c19682e901b2003c0e58063009e019c1c3800c80cf03dc0d3808503f23572027c0bd013e0b5c0168053001e072c174806317be0cb405f869b01920ef48b8826104b609fc068827104fa019c39c8ccf09c2034c171804f01ce35846bd85511af9039e0738d650a9e359a073c5530ab6361a027c3bd037e013c1a982fc80cf09fc0d2806681a3026406c827f03962f7c19680e71dfe019e26c82d3039e204a031c1cb05920672029c0bd005e00d403d80491f523e9c02b901b067e0da45e5404f9422008c536400f801e026406c82c901ce0cb417482d700ce1752007c09d013e00bc04c832d05d2036403b80a90f56003c07b8fbb0d0a013c01682d7017a034417e80630562) (ReplayFast.packedGroup 5 0x1fc00384e101aa102425a8715119d002604e8003001205ec10a4009800e143403f822d0012012413f837101be06f469d4009845a002400588150e4e17145f5400b852e07b40c68b3e80130e5c11680b5011a03dc00480ed06e2200a003c07f001e004c0248003018a009c0bb8007005a002c006838f11720a5c62c86910e9e131c49840078026000c0138177018a0124007802d10e60a940e68013000e000a009c101002a003c009819e802b02fc001801506460222009c10b000606a40748023114d004603f82411191003e2b7800306560c8c1978014800f0cac0444005810a00fa001c0050006002c0494005806a46840024003802e00d40248003001e15aa001cfa31f22001c0018035016201241e7818b00520e9c002400b803200d419780191cf200647468019006a01e405e801d064a00d40088e1706c61214005801300620d04044808f0106025c08a8f08803b006405e8cfa80330cb40028053076201ca00ac18508de00d463e8e791cc638a402282cb1d220054747801900760384059803b006a2b343db8bc0803338a463e8019006900562b281b8802310847314005800a00bc01a80491f3e1cfc00a823d1eb60b5c80d80ab02e6113c1a0845d0896022405e80bf00ae052c18a8010802b00d47cf8e171cda0b5c7338461047a3d6c80d80ab0682112c6de803d017a02fc02b819319de1e5c6534011996e3a4c67e8dd100fa065c04a4005806a002400284a90126004400a84a9012601241e7901b072e0eb46448f0706221e2c6298fa9027e321a00ac00905f63e1c743801501723a1200ac2fb203636fc0b78049079e0e5c783813f1be5004600284a9012600d4004844700222b640c340118952024c25084a5093a11440148c79158632146298c890a9e005464384610be601340088f0f0f1500562238451009243cc2d183cf05de04840bb8349075100160048015190200740028f2a803b0054640803500923f0a002cc7908a212642498497092a00146298c8518e204a41148359073a00da00ac035002a39fc7d690de802b005418c8009006a3eb402480fd1f8a34ca00ac0150cae061a00ac035009200241e78c0b012600a406b83ad07460d4480d8e97069e32dc6e88f07003e37f42338197008500266bf8009002a00746bb831905ae30f200ec015001204ba00ac0091b120bec18a8c3d00b235da005c04b001500260048d8280170d6c14a400980160ba4190832d06560bac61e80811aee362459d8b3d00120d440538c8d1b1600746b44009865636241908d7700160d046bf832d187a011401c8d0d004200541c4800900ea19bc3748025063900561f8832b1b12)) (q (ReplayFast.packedGroup 4 0x4001822d001205d4448904f018a2f1c07988c88013001c00180eb0055001e002807f005a000c437805f006621c40628f6110d621cc277822d106e201416882a10b020102002c07f00020354016800710ca11ac0028872800f0024024807f00023d24348874f052e004400480490002002c4658893045a001a005c07f0d522cfc15a826b03c22974006822d00160b34400400980fe3d2434486cd001e0b643fd800900fe00047a486910e9e0a5c008cb05098e224a007c22d01e6002e03f8f490d121b3459f8c4f0319002603f80d50012002c006400980fe3d24348874f0d121b3416c8008801b01fc7a486890d9a0b643fd400980021f343f640078fbe2052002c22d068d0006016800110d20004016800510e61bf40034005800603a40048005001a001c28380f3045a0004016886f10d2201443a8beb0b720a74343400d800a0004016886910e20354005c27f03690016000802d009200144384009800200b44354005800200b4435822d000200b4434880509de0a8441b8281008100060048001000a001c2838010800b001c283850d005a000c05a811d01e60314046800480030024001800b000204741c04009800e1384001807f0012003408e8f490d161af406a86a9167e12d4135820b03c2232c40b8b1700362122006c0090017) (ReplayFast.packedGroup 1 0x3000201fc0038f490d121b34002840901aa2e4c38a885b01fe2322001c007000600cc062802a8003000400283808003001c002807f0812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24892 : (runProg 6 (evenMask 217) (s24892,get4 s24892 0) p24892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h84 h88 h98 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5209 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1327,Z5722,Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R (R (R Z6652 u44 44) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,(R (R Z7634 u28 28) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5273 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1492 93),Z5858,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2576 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z5356 u84 84) u106 106),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1787,Z6134,Z1787,Z1787⟩,⟨Z2771,Z7175,Z2771,Z2771⟩,Z3758⟩,⟨⟨(R u93 Z1077 93),(R Z5524 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6446 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2946,(R Z7377 u44 44),Z2946,Z2946⟩,(R (R Z4234 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5225 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1357,(R Z5764 u103 103),Z1357,Z1357⟩,⟨(R u45 Z2393 45),Z6704,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7667 u44 44) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5984 u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2615 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5394 u84 84) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1846 98),Z6216,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2795,(R (R Z7231 u44 44) u88 88),Z2795,Z2795⟩,Z3800⟩,⟨⟨Z1139,Z5577,Z1139,Z1139⟩,⟨(R Z2212 u44 44),(R Z6486 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,(R (R Z7501 u28 28) u88 88),Z2990,Z2990⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5241 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1401,Z5804,Z1401,Z1401⟩,⟨(R u49 Z2490 49),(R Z6795 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3233 u64 64),(R (R Z7712 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5305 u15 15) u79 79),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1568 29),Z6024,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2666,(R Z7061 u44 44),Z2666,Z2666⟩,Z3572⟩,⟨⟨Z936,(R Z5423 u103 103),Z936,Z936⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨(R Z2837 u103 103),(R (R Z7286 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3868⟩,⟨⟨Z1186,(R Z5631 u103 103),Z1186,Z1186⟩,⟨Z2241,(R Z6570 u104 104),Z2241,Z2241⟩,⟨Z3016,(R Z7546 u44 44),Z3016,Z3016⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5257 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5831 u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),(R (R Z6832 u28 28) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z7778 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5324 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6074 u44 44),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2734,(R Z7116 u88 88),Z2734,Z2734⟩,Z3672⟩,⟨⟨Z992,(R (R Z5481 u103 103) u106 106),Z992,Z992⟩,⟨Z1998,(R Z6408 u28 28),Z1998,Z1998⟩,⟨(R Z2864 u64 64),(R (R Z7335 u88 88) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R (R Z4190 u15 15) u79 79) u84 84)⟩,⟨⟨Z1216,Z5671,Z1216,Z1216⟩,⟨(R u109 Z2314 109),(R Z6608 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z7579 u28 28),Z3043,Z3043⟩,(R (R (R Z5193 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5213 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1335,(R Z5730 u103 103),Z1335,Z1335⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6666,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3092,(R (R Z7638 u28 28) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z244,(R (R (R Z5277 u15 15) u79 79) u103 103),Z244,Z244⟩,⟨(R u93 Z1496 93),Z5865,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2587 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,(R Z7819 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5368 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1799,Z6146,Z1799,Z1799⟩,⟨Z2775,(R Z7181 u44 44),Z2775,Z2775⟩,Z3762⟩,⟨⟨Z1095,Z5538,Z1095,Z1095⟩,⟨(R u109 Z2128 109),(R Z6458 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2959,(R (R Z7387 u64 64) u128 128),Z2959,Z2959⟩,(R (R Z4245 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5229 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,(R Z5773 u106 106),Z1380,Z1380⟩,⟨(R u109 Z2411 109),Z6725,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z319,(R (R (R Z5293 u15 15) u79 79) u106 106),Z319,Z319⟩,⟨(R u93 Z1528 93),Z5996,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2628,(R (R Z7009 u44 44) u104 104),Z2628,Z2628⟩,Z3528⟩,⟨⟨Z883,(R (R Z5400 u84 84) u106 106),Z883,Z883⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨Z2804,(R (R Z7241 u28 28) u44 44),Z2804,Z2804⟩,Z3823⟩,⟨⟨(R Z1144 u88 88),Z5583,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2220,(R Z6500 u28 28),Z2220,Z2220⟩,⟨(R Z2996 u106 106),(R (R (R Z7511 u64 64) u88 88) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5245 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,Z5811,Z1408,Z1408⟩,⟨(R u113 Z2507 113),(R Z6806 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3255,(R Z7718 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5309 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1590 93),Z6034,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2676 u84 84),(R Z7084 u28 28),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3613⟩,⟨⟨Z954,Z5430,Z954,Z954⟩,⟨(R u98 Z1956 98),Z6366,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2841,Z7311,Z2841,Z2841⟩,Z3876⟩,⟨⟨(R Z1196 u88 88),(R Z5635 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2285,Z6578,Z2285,Z2285⟩,⟨Z3026,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3026,Z3026⟩,Z4458⟩⟩,⟨⟨⟨Z141,(R (R (R Z5261 u15 15) u79 79) u106 106),Z141,Z141⟩,⟨(R u29 Z1472 29),(R Z5835 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,(R (R Z7790 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z516 12),(R Z5330 u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u98 Z1750 98),Z6086,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2745,(R Z7124 u28 28),Z2745,Z2745⟩,Z3691⟩,⟨⟨Z999,(R Z5487 u103 103),Z999,Z999⟩,⟨Z2033,(R Z6420 u104 104),Z2033,Z2033⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7342 u64 64) u88 88) u128 128),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R (R Z4206 u15 15) u79 79)⟩,⟨⟨(R u29 Z1255 29),(R Z5683 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),(R Z6622 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,(R Z7584 u28 28),Z3048,Z3048⟩,(R (R (R Z5197 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5217 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1344,Z5739,Z1344,Z1344⟩,⟨(R u109 Z2357 109),Z6680,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3099 u128 128),(R (R Z7653 u44 44) u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z5281 u15 15) u79 79),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨(R u49 Z2591 49),(R Z6947 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,(R (R (R Z7829 u44 44) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5378 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6168 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2779,(R Z7203 u88 88),Z2779,Z2779⟩,Z3769⟩,⟨⟨Z1107,Z5550,Z1107,Z1107⟩,⟨(R (R Z2158 u34 34) u44 44),(R (R Z6466 u44 44) u88 88),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z2968,(R (R Z7397 u64 64) u128 128),Z2968,Z2968⟩,(R (R Z4251 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5233 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1385 u28 28),(R Z5791 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6751,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3183,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R (R Z5297 u15 15) u79 79) u106 106),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1535 93),(R Z6004 u44 44),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2651,(R Z7017 u44 44),Z2651,Z2651⟩,Z3546⟩,⟨⟨Z907,(R Z5405 u84 84),Z907,Z907⟩,⟨Z1864,Z6260,Z1864,Z1864⟩,⟨Z2818,Z7259,Z2818,Z2818⟩,Z3843⟩,⟨⟨Z1149,Z5608,Z1149,Z1149⟩,⟨Z2225,(R Z6510 u28 28),Z2225,Z2225⟩,⟨Z3000,(R Z7517 u28 28),Z3000,Z3000⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5249 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R (R Z5819 u103 103) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z5313 u84 84),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6050,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2680 u84 84),Z7091,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3618⟩,⟨⟨Z979,(R Z5446 u103 103),Z979,Z979⟩,⟨(R u98 Z1968 98),Z6382,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2847,(R Z7320 u88 88),Z2847,Z2847⟩,Z3880⟩,⟨⟨Z1202,Z5642,Z1202,Z1202⟩,⟨(R Z2293 u76 76),Z6592,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3031,(R (R Z7556 u64 64) u128 128),Z3031,Z3031⟩,Z4510⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5265 u15 15) u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1484 93),(R Z5842 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2552 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R (R Z7797 u44 44) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z558,(R Z5338 u84 84),Z558,Z558⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z6094,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2754,(R Z7146 u104 104),Z2754,Z2754⟩,Z3715⟩,⟨⟨Z1008,Z5496,Z1008,Z1008⟩,⟨Z2042,Z6428,Z2042,Z2042⟩,⟨(R u49 Z2895 49),(R Z7347 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u93 Z1286 93),Z5697,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),(R Z6630 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R Z7606 u104 104),Z3052,Z3052⟩,(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5221 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1353,Z5748,Z1353,Z1353⟩,⟨Z2382,Z6696,Z2382,Z2382⟩,⟨(R Z3104 u128 128),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1504 29),Z5976,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2605 113),Z6953,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R (R Z7845 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z6198,Z1824,Z1824⟩,⟨Z2783,(R Z7220 u44 44),Z2783,Z2783⟩,Z3793⟩,⟨⟨Z1117,(R Z5563 u103 103),Z1117,Z1117⟩,⟨Z2203,(R Z6474 u88 88),Z2203,Z2203⟩,⟨Z2979,(R Z7494 u44 44),Z2979,Z2979⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z5237 u15 15) u79 79),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1393,(R Z5797 u106 106),Z1393,Z1393⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6758,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3208 u128 128),(R Z7699 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5301 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1555 29),Z6014,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2659,Z7037,Z2659,Z2659⟩,Z3560⟩,⟨⟨(R Z930 u84 84),(R Z5412 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1905 109),Z6286,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R Z7275 u44 44),Z2831,Z2831⟩,Z3860⟩,⟨⟨Z1161,(R (R Z5625 u103 103) u106 106),Z1161,Z1161⟩,⟨Z2237,(R Z6520 u28 28),Z2237,Z2237⟩,⟨Z3005,Z7533,Z3005,Z3005⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5253 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1452,(R Z5824 u103 103),Z1452,Z1452⟩,⟨(R u113 Z2519 113),(R Z6823 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3321,(R Z7771 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5319 u84 84) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6058 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2713 113),(R Z7100 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3644⟩,⟨⟨(R Z984 u84 84),Z5463,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1983,(R (R Z6400 u64 64) u128 128),Z1983,Z1983⟩,⟨Z2856,Z7328,Z2856,Z2856⟩,Z3885⟩,⟨⟨Z1208,(R Z5655 u103 103),Z1208,Z1208⟩,⟨(R u45 Z2300 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3035,(R (R Z7571 u44 44) u88 88),Z3035,Z3035⟩,(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1488 93),(R Z5846 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z6862 u64 64) u104 104) u128 128),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3382,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z562 u76 76),(R Z5347 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨Z2764,(R Z7156 u44 44),Z2764,Z2764⟩,Z3733⟩,⟨⟨(R u29 Z1044 29),Z5507,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2053 u8 8),Z6436,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u113 Z2933 113),(R (R Z7370 u44 44) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R (R Z4226 u15 15) u79 79) u106 106)⟩,⟨⟨(R u93 Z1299 93),Z5716,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2326 109),(R Z6640 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z7617 u44 44) u64 64) u128 128),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,(R (R (R Z5205 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5210 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1328 u28 28),(R (R Z5725 u103 103) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3086,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5274 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1493 93),Z5860,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2577 49),Z6875,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z5359 u84 84),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨Z2772,(R Z7176 u88 88),Z2772,Z2772⟩,Z3759⟩,⟨⟨(R u93 Z1082 93),Z5526,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2947,(R (R (R Z7382 u44 44) u64 64) u128 128),Z2947,Z2947⟩,(R (R Z4235 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5226 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R Z5765 u103 103),Z1358,Z1358⟩,⟨(R u45 Z2394 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7668 u44 44) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5290 u15 15) u79 79) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1509 29),(R Z5986 u28 28),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2616 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5395 u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1847 98),Z6218,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2796,(R Z7232 u88 88),Z2796,Z2796⟩,Z3801⟩,⟨⟨Z1140,Z5578,Z1140,Z1140⟩,⟨Z2217,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2217,Z2217⟩,⟨(R Z2993 u106 106),(R Z7503 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R Z4302 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5242 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,Z5805,Z1404,Z1404⟩,⟨(R u49 Z2498 49),(R Z6799 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3234 u64 64),(R (R Z7715 u28 28) u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5306 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1580 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2668,(R (R Z7067 u64 64) u128 128),Z2668,Z2668⟩,Z3575⟩,⟨⟨Z941,Z5425,Z941,Z941⟩,⟨Z1940,(R Z6354 u88 88),Z1940,Z1940⟩,⟨(R Z2838 u103 103),(R (R Z7291 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3873⟩,⟨⟨Z1192,(R Z5632 u106 106),Z1192,Z1192⟩,⟨Z2273,(R Z6572 u104 104),Z2273,Z2273⟩,⟨Z3017,(R Z7547 u44 44),Z3017,Z3017⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5258 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5832 u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u49 Z2526 49),(R Z6833 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,(R (R (R Z7781 u44 44) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5325 u84 84),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6078,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2736,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2736,Z2736⟩,Z3675⟩,⟨⟨Z993,(R Z5482 u103 103),Z993,Z993⟩,⟨Z2001,Z6414,Z2001,Z2001⟩,⟨(R Z2865 u64 64),(R (R Z7336 u44 44) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z1219,(R Z5672 u103 103),Z1219,Z1219⟩,⟨(R u109 Z2315 109),(R Z6614 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R (R Z7580 u28 28) u104 104),Z3044,Z3044⟩,(R (R (R Z5194 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1337,(R Z5731 u103 103),Z1337,Z1337⟩,⟨(R u45 Z2337 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3093,(R (R Z7639 u28 28) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z247,(R (R (R Z5278 u15 15) u79 79) u106 106),Z247,Z247⟩,⟨(R u93 Z1497 93),Z5866,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2588 49),(R Z6906 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,(R Z7821 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5374 u84 84) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1800,Z6154,Z1800,Z1800⟩,⟨Z2776,Z7182,Z2776,Z2776⟩,Z3763⟩,⟨⟨Z1096,(R Z5543 u103 103),Z1096,Z1096⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6460 u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2961,(R (R Z7391 u64 64) u128 128),Z2961,Z2961⟩,(R (R Z4246 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5230 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1381 u28 28),Z5788,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2420 109),Z6726,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,(R Z7673 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R (R Z5294 u15 15) u79 79) u106 106),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1530 93),(R Z5998 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2646,(R Z7011 u104 104),Z2646,Z2646⟩,Z3531⟩,⟨⟨Z894,(R (R Z5401 u84 84) u106 106),Z894,Z894⟩,⟨(R u98 Z1858 98),Z6244,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2807,(R Z7245 u28 28),Z2807,Z2807⟩,Z3827⟩,⟨⟨(R Z1145 u88 88),(R Z5601 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2222,(R (R Z6502 u28 28) u104 104),Z2222,Z2222⟩,⟨(R Z2997 u106 106),(R Z7513 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5246 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1409,Z5815,Z1409,Z1409⟩,⟨(R u113 Z2508 113),(R Z6807 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3258 u128 128),(R Z7719 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5310 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),Z6036,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2677 u84 84),Z7086,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3614⟩,⟨⟨Z959,(R Z5436 u106 106),Z959,Z959⟩,⟨(R u98 Z1957 98),Z6368,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2843,(R Z7313 u44 44),Z2843,Z2843⟩,Z3877⟩,⟨⟨(R Z1197 u88 88),(R Z5636 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6580,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3028,Z7552,Z3028,Z3028⟩,Z4462⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z5262 u15 15) u79 79),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1473 29),(R Z5837 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2549 113),(R Z6848 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R (R Z7793 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z5332 u84 84) u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u98 Z1751 98),Z6088,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2748,(R Z7137 u104 104),Z2748,Z2748⟩,Z3694⟩,⟨⟨Z1001,(R Z5489 u106 106),Z1001,Z1001⟩,⟨Z2035,(R Z6422 u44 44),Z2035,Z2035⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z7344 u28 28),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R u29 Z1266 29),(R Z5685 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2319 109),(R Z6624 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3049,Z3049⟩,(R (R (R Z5198 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5218 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,Z5742,Z1347,Z1347⟩,⟨(R u109 Z2358 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3100 u128 128),(R Z7654 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z5282 u15 15) u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1501 29),Z5964,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2602 113),(R Z6948 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R (R Z7836 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5379 u84 84),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1815 u97 97),Z6178,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2780,(R Z7204 u28 28),Z2780,Z2780⟩,Z3771⟩,⟨⟨Z1108,(R Z5560 u103 103),Z1108,Z1108⟩,⟨(R Z2159 u44 44),(R (R Z6468 u44 44) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2970,(R Z7489 u88 88),Z2970,Z2970⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5234 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1388,(R Z5792 u103 103),Z1388,Z1388⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6752 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3205 u128 128),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5298 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1552 u78 78),Z6006,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2652,(R (R (R Z7021 u44 44) u64 64) u128 128),Z2652,Z2652⟩,Z3547⟩,⟨⟨Z926,(R Z5408 u84 84),Z926,Z926⟩,⟨(R Z1869 u104 104),(R Z6262 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2820,(R (R Z7264 u64 64) u128 128),Z2820,Z2820⟩,Z3847⟩,⟨⟨Z1154,(R Z5609 u103 103),Z1154,Z1154⟩,⟨Z2229,(R Z6512 u28 28),Z2229,Z2229⟩,⟨Z3002,(R Z7518 u28 28),Z3002,Z3002⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1440,(R (R Z5820 u103 103) u106 106),Z1440,Z1440⟩,⟨(R u113 Z2514 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z5315 u84 84),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6052,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2682 49),Z7093,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩,⟨⟨Z980,Z5448,Z980,Z980⟩,⟨(R u98 Z1969 98),Z6386,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2850,(R Z7321 u28 28),Z2850,Z2850⟩,Z3881⟩,⟨⟨Z1203,Z5644,Z1203,Z1203⟩,⟨(R (R Z2294 u76 76) u106 106),Z6594,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3032,(R (R Z7567 u28 28) u88 88),Z3032,Z3032⟩,Z4606⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5266 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1485 93),(R Z5843 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2553 113),(R (R Z6856 u44 44) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R Z7798 u44 44) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5342 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z6098 u64 64) u128 128),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2757,(R (R (R Z7151 u64 64) u104 104) u128 128),Z2757,Z2757⟩,Z3716⟩,⟨⟨(R Z1011 u28 28),Z5498,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z2044,Z6430,Z2044,Z2044⟩,⟨(R u49 Z2908 49),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R (R Z4222 u15 15) u79 79) u103 103)⟩,⟨⟨(R u93 Z1287 93),Z5700,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),(R Z6632 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3054,Z3054⟩,(R (R (R Z5202 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5222 u15 15) u79 79),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1354,(R Z5753 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2383 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3105,(R (R Z7661 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z283,(R (R (R Z5286 u15 15) u79 79) u103 103),Z283,Z283⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2612 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,(R (R Z7848 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5390 u84 84) u103 103) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨Z2785,Z7221,Z2785,Z2785⟩,Z3794⟩,⟨⟨Z1119,(R Z5564 u103 103),Z1119,Z1119⟩,⟨Z2206,(R Z6476 u88 88),Z2206,Z2206⟩,⟨Z2983,Z7495,Z2983,Z2983⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5238 u15 15) u79 79),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1394,(R Z5799 u106 106),Z1394,Z1394⟩,⟨(R u80 Z2468 80),Z6774,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3209,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5302 u15 15) u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1557 29),Z6016,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2660,Z7054,Z2660,Z2660⟩,Z3564⟩,⟨⟨(R Z931 u84 84),(R Z5413 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z6290 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2834 u103 103),(R (R (R Z7277 u44 44) u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3861⟩,⟨⟨Z1167,(R Z5626 u103 103),Z1167,Z1167⟩,⟨Z2238,(R Z6526 u28 28),Z2238,Z2238⟩,⟨Z3006,Z7534,Z3006,Z3006⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5254 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5827 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3325,(R Z7772 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5320 u84 84) u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6060 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2719 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3645⟩,⟨⟨(R Z985 u84 84),(R Z5465 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1984,(R Z6402 u88 88),Z1984,Z1984⟩,⟨Z2859,(R (R Z7331 u64 64) u128 128),Z2859,Z2859⟩,Z3886⟩,⟨⟨Z1210,(R Z5664 u103 103),Z1210,Z1210⟩,⟨(R u45 Z2302 45),(R (R Z6602 u44 44) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,(R Z7572 u88 88),Z3037,Z3037⟩,Z4682⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5270 u15 15) u79 79) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1489 93),(R Z5847 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R Z6863 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3384,(R Z7803 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5349 u84 84),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨Z2768,(R (R (R Z7157 u44 44) u64 64) u128 128),Z2768,Z2768⟩,Z3735⟩,⟨⟨(R u29 Z1057 29),Z5516,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2054 u8 8),Z6440,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u113 Z2934 113),(R Z7371 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R (R Z4227 u15 15) u79 79) u106 106)⟩,⟨⟨Z1304,(R Z5717 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2328 109),(R Z6644 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7618,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,(R (R (R Z5206 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5211 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u28 28),(R Z5726 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6658,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3087,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5275 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1494 93),Z5862,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2578 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3437,(R (R (R Z7816 u64 64) u104 104) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z5363 u84 84),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1789,(R Z6138 u104 104),Z1789,Z1789⟩,⟨Z2773,Z7179,Z2773,Z2773⟩,Z3760⟩,⟨⟨(R u93 Z1083 93),Z5530,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2950,Z7383,Z2950,Z2950⟩,(R (R Z4238 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1359,(R Z5770 u106 106),Z1359,Z1359⟩,⟨(R u45 Z2396 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7669 u44 44) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z300,(R (R (R Z5291 u15 15) u79 79) u103 103),Z300,Z300⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5988 u28 28),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2617 113),Z7004,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5396 u84 84) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1848 98),(R (R Z6232 u64 64) u128 128),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2797,(R Z7234 u88 88),Z2797,Z2797⟩,Z3806⟩,⟨⟨(R Z1142 u88 88),Z5579,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2218,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2218,Z2218⟩,⟨Z2994,(R (R Z7505 u44 44) u88 88),Z2994,Z2994⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5243 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1406,Z5806,Z1406,Z1406⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R (R Z7716 u28 28) u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5307 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1581 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2671,Z7082,Z2671,Z2671⟩,Z3589⟩,⟨⟨Z943,Z5427,Z943,Z943⟩,⟨(R Z1945 u34 34),(R Z6356 u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2839 u103 103),Z7307,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3874⟩,⟨⟨Z1193,(R Z5633 u106 106),Z1193,Z1193⟩,⟨Z2274,(R Z6574 u44 44),Z2274,Z2274⟩,⟨Z3018,(R Z7548 u44 44),Z3018,Z3018⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5259 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R Z5833 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2527 49),(R Z6834 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z7782,Z3337,Z3337⟩⟩,⟨⟨Z512,(R Z5326 u84 84),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2737,(R (R Z7120 u28 28) u104 104),Z2737,Z2737⟩,Z3680⟩,⟨⟨Z995,(R Z5484 u103 103),Z995,Z995⟩,⟨Z2031,Z6416,Z2031,Z2031⟩,⟨Z2867,(R Z7337 u88 88),Z2867,Z2867⟩,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R Z1224 u8 8),Z5676,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2316 109),(R Z6616 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R Z7582 u28 28),Z3046,Z3046⟩,(R (R (R Z5195 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1342,(R Z5732 u106 106),Z1342,Z1342⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3094,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z5279 u15 15) u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1498 93),Z5867,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2589 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,(R (R (R Z7822 u44 44) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5375 u84 84) u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6156,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2777,(R (R Z7187 u64 64) u128 128),Z2777,Z2777⟩,Z3764⟩,⟨⟨Z1101,Z5547,Z1101,Z1101⟩,⟨Z2146,(R (R Z6462 u88 88) u104 104),Z2146,Z2146⟩,⟨Z2962,(R (R Z7394 u64 64) u128 128),Z2962,Z2962⟩,(R (R Z4247 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5231 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1382 u28 28),(R (R Z5789 u103 103) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2435,(R Z6737 u28 28),Z2435,Z2435⟩,⟨(R Z3181 u64 64),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R (R Z5295 u15 15) u79 79) u106 106),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1531 93),(R Z6000 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2649,(R (R (R Z7015 u64 64) u104 104) u128 128),Z2649,Z2649⟩,Z3536⟩,⟨⟨Z904,(R (R Z5402 u84 84) u106 106),Z904,Z904⟩,⟨(R u98 Z1859 98),(R Z6246 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2815,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2815,Z2815⟩,Z3829⟩,⟨⟨(R Z1147 u88 88),Z5602,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2223,(R (R Z6506 u28 28) u44 44),Z2223,Z2223⟩,⟨(R Z2998 u106 106),(R (R Z7515 u28 28) u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5247 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1410,(R (R Z5817 u103 103) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2510 113),(R Z6811 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3259 u128 128),(R Z7720 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z455,(R (R Z5311 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1594 93),Z6038,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2678 u84 84),(R Z7088 u44 44),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3615⟩,⟨⟨Z960,Z5437,Z960,Z960⟩,⟨Z1960,(R Z6374 u44 44),Z1960,Z1960⟩,⟨Z2844,Z7314,Z2844,Z2844⟩,Z3878⟩,⟨⟨(R Z1198 u88 88),Z5639,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6586,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3029,Z7553,Z3029,Z3029⟩,Z4490⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5263 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1477 29),(R Z5839 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2550 113),(R Z6849 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,(R (R Z7795 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z522 12),(R Z5335 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u98 Z1754 98),Z6090,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2749,(R Z7138 u44 44),Z2749,Z2749⟩,Z3708⟩,⟨⟨Z1002,(R Z5490 u106 106),Z1002,Z1002⟩,⟨Z2038,(R Z6424 u44 44),Z2038,Z2038⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7345 u28 28) u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨Z1278,(R Z5688 u106 106),Z1278,Z1278⟩,⟨(R u109 Z2320 109),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,Z7599,Z3050,Z3050⟩,(R (R (R Z5199 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5219 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,Z5743,Z1348,Z1348⟩,⟨(R u109 Z2363 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3101 u128 128),(R Z7655 u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5283 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1502 29),Z5966,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2603 113),Z6950,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R (R Z7839 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R Z5381 u84 84),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6184,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2781,(R Z7208 u44 44),Z2781,Z2781⟩,Z3773⟩,⟨⟨Z1111,(R Z5561 u103 103),Z1111,Z1111⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6470 u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z2973,(R Z7490 u28 28),Z2973,Z2973⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5235 u15 15) u79 79),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1390,(R Z5795 u103 103),Z1390,Z1390⟩,⟨(R (R Z2459 u16 16) u64 64),Z6755,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z7697 u28 28) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5299 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2653,Z7022,Z2653,Z2653⟩,Z3550⟩,⟨⟨Z927,(R Z5410 u84 84),Z927,Z927⟩,⟨(R u45 Z1873 45),Z6270,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2822,(R Z7266 u104 104),Z2822,Z2822⟩,Z3854⟩,⟨⟨Z1155,(R Z5610 u106 106),Z1155,Z1155⟩,⟨Z2232,(R Z6516 u28 28),Z2232,Z2232⟩,⟨Z3003,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3003,Z3003⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1443,(R (R Z5821 u103 103) u106 106),Z1443,Z1443⟩,⟨(R u113 Z2515 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5317 u84 84),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6054 u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2705,(R (R Z7094 u64 64) u128 128),Z2705,Z2705⟩,Z3620⟩,⟨⟨Z981,Z5458,Z981,Z981⟩,⟨(R Z1974 u104 104),Z6394,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,Z7323,Z2852,Z2852⟩,Z3882⟩,⟨⟨Z1205,Z5645,Z1205,Z1205⟩,⟨(R u45 Z2297 45),(R (R Z6598 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3033,(R Z7569 u88 88),Z3033,Z3033⟩,(R Z4626 u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5267 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1486 93),(R Z5844 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6858 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3373,(R (R Z7799 u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5345 u84 84) u106 106),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z6100 u64 64) u128 128),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2762,(R Z7152 u44 44),Z2762,Z2762⟩,Z3722⟩,⟨⟨(R Z1013 u28 28),Z5503,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z2051,Z6432,Z2051,Z2051⟩,⟨(R u113 Z2921 113),(R Z7362 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R (R Z4223 u15 15) u79 79) u103 103)⟩,⟨⟨(R u93 Z1292 93),Z5701,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2324 109),(R Z6636 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7612 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,(R (R (R Z5203 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5223 u15 15) u79 79),Z35,Z35⟩,⟨Z1355,(R Z5754 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2384 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7662 u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5980,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2613 113),(R Z6973 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5391 u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,(R Z6202 u104 104),Z1828,Z1828⟩,⟨Z2787,(R (R Z7227 u28 28) u88 88),Z2787,Z2787⟩,Z3795⟩,⟨⟨Z1120,(R Z5565 u103 103),Z1120,Z1120⟩,⟨Z2209,(R Z6478 u88 88),Z2209,Z2209⟩,⟨Z2985,Z7496,Z2985,Z2985⟩,(R Z4278 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5239 u15 15) u79 79) u103 103),Z88,Z88⟩,⟨Z1395,(R Z5801 u106 106),Z1395,Z1395⟩,⟨(R u80 Z2474 80),(R (R Z6778 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3211,(R (R Z7706 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5303 u15 15) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1564 29),Z6020,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2662,(R Z7056 u88 88),Z2662,Z2662⟩,Z3566⟩,⟨⟨(R Z932 u84 84),(R Z5414 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1917 109),(R (R Z6292 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2835,Z7278,Z2835,Z2835⟩,Z3864⟩,⟨⟨Z1169,(R Z5627 u103 103),Z1169,Z1169⟩,⟨Z2239,(R Z6528 u28 28),Z2239,Z2239⟩,⟨Z3009,(R (R Z7538 u64 64) u128 128),Z3009,Z3009⟩,Z4382⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5255 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1462 u76 76),(R Z5828 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2522,(R Z6830 u28 28),Z2522,Z2522⟩,⟨Z3327,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5322 u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u80 Z1638 80),Z6066,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2720 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3649⟩,⟨⟨(R Z986 u84 84),(R Z5466 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1987,(R Z6404 u88 88),Z1987,Z1987⟩,⟨(R Z2861 u64 64),(R (R Z7332 u28 28) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z3907 u15 15) u79 79)⟩,⟨⟨Z1212,Z5668,Z1212,Z1212⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6604 u44 44) u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3038,(R Z7576 u88 88),Z3038,Z3038⟩,Z4686⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5271 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1490 93),(R Z5852 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R (R Z6868 u44 44) u64 64) u128 128),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3385,(R Z7804 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z567 12),(R Z5350 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1782,(R Z6122 u88 88),Z1782,Z1782⟩,⟨Z2769,(R (R Z7162 u64 64) u128 128),Z2769,Z2769⟩,Z3738⟩,⟨⟨(R u93 Z1070 93),Z5522,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2055 u8 8),Z6442,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2939 113),(R Z7373 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1307,Z5719,Z1307,Z1307⟩,⟨Z2329,(R Z6648 u44 44),Z2329,Z2329⟩,⟨Z3080,(R (R Z7622 u64 64) u128 128),Z3080,Z3080⟩,(R (R (R Z5207 u15 15) u79 79) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5212 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1333 u28 28),(R Z5728 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3088,(R (R Z7637 u28 28) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5276 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1495 93),Z5864,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2579 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R (R (R Z7817 u64 64) u104 104) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5365 u84 84) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1791,(R Z6142 u44 44),Z1791,Z1791⟩,⟨Z2774,(R Z7180 u104 104),Z2774,Z2774⟩,Z3761⟩,⟨⟨Z1091,Z5537,Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2958,Z7384,Z2958,Z2958⟩,(R (R Z4242 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,(R Z5772 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2409 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7671 u44 44) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z316,(R (R (R Z5292 u15 15) u79 79) u106 106),Z316,Z316⟩,⟨(R u93 Z1527 93),Z5994,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2626,(R (R Z7008 u64 64) u128 128),Z2626,Z2626⟩,Z3514⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5399 u84 84) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨Z2802,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2802,Z2802⟩,Z3813⟩,⟨⟨(R Z1143 u88 88),Z5580,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2219,(R Z6498 u28 28),Z2219,Z2219⟩,⟨(R Z2995 u106 106),(R Z7506 u88 88),(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5244 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1407,Z5808,Z1407,Z1407⟩,⟨(R u113 Z2506 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5308 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1583 93),Z6030,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2675,(R Z7083 u88 88),Z2675,Z2675⟩,Z3591⟩,⟨⟨Z953,Z5429,Z953,Z953⟩,⟨Z1948,(R Z6358 u28 28),Z1948,Z1948⟩,⟨Z2840,(R Z7308 u88 88),Z2840,Z2840⟩,Z3875⟩,⟨⟨(R Z1195 u88 88),(R Z5634 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2276,(R Z6576 u44 44),Z2276,Z2276⟩,⟨Z3023,(R Z7550 u44 44),Z3023,Z3023⟩,Z4454⟩⟩,⟨⟨⟨Z139,(R (R (R Z5260 u15 15) u79 79) u103 103),Z139,Z139⟩,⟨(R u29 Z1469 29),(R Z5834 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2529 49),(R Z6835 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R (R Z7786 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z515 12),(R Z5328 u84 84),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6082,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2743,(R (R Z7121 u28 28) u44 44),Z2743,Z2743⟩,Z3689⟩,⟨⟨Z996,(R Z5485 u103 103),Z996,Z996⟩,⟨Z2032,(R Z6418 u104 104),Z2032,Z2032⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7339 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z1254,(R (R Z5680 u103 103) u106 106),Z1254,Z1254⟩,⟨(R u109 Z2317 109),(R Z6620 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R Z7583 u28 28),Z3047,Z3047⟩,(R (R (R Z5196 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5216 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,(R Z5734 u106 106),Z1343,Z1343⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6676,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3098,(R (R Z7652 u88 88) u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z5280 u15 15) u79 79),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1499 93),Z5868,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2590 49),Z6946,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,(R (R (R Z7826 u44 44) u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5376 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6162,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2778,Z7202,Z2778,Z2778⟩,Z3767⟩,⟨⟨Z1105,Z5549,Z1105,Z1105⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z6464 u88 88) u104 104),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z2965,(R (R Z7396 u64 64) u128 128),Z2965,Z2965⟩,(R (R Z4250 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5232 u15 15) u79 79),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1384 u28 28),(R Z5790 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6750,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3182 u64 64),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5296 u15 15) u79 79) u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1533 93),(R Z6002 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2650,(R Z7016 u44 44),Z2650,Z2650⟩,Z3545⟩,⟨⟨Z906,(R Z5404 u84 84),Z906,Z906⟩,⟨(R u98 Z1860 98),Z6258,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2817,(R Z7257 u104 104),Z2817,Z2817⟩,Z3830⟩,⟨⟨Z1148,Z5607,Z1148,Z1148⟩,⟨Z2224,(R (R Z6508 u28 28) u44 44),Z2224,Z2224⟩,⟨Z2999,(R Z7516 u28 28),Z2999,Z2999⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5248 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1411,(R (R Z5818 u103 103) u106 106),Z1411,Z1411⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3260 u128 128),(R Z7721 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z459,(R (R Z5312 u15 15) u79 79),Z459,Z459⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R Z2679 u84 84),Z7089,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3617⟩,⟨⟨Z962,Z5442,Z962,Z962⟩,⟨(R u98 Z1967 98),Z6378,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2846,(R (R Z7319 u64 64) u128 128),Z2846,Z2846⟩,Z3879⟩,⟨⟨(R Z1199 u88 88),Z5641,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6588,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3030,Z7555,Z3030,Z3030⟩,Z4502⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5264 u15 15) u79 79),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5841 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6851,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3353,(R (R Z7796 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z554,(R Z5336 u84 84),Z554,Z554⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6092,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨Z2750,(R (R Z7144 u64 64) u128 128),Z2750,Z2750⟩,Z3710⟩,⟨⟨Z1005,(R Z5493 u106 106),Z1005,Z1005⟩,⟨Z2041,Z6426,Z2041,Z2041⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7346 u28 28) u44 44),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u93 Z1281 93),(R Z5692 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R (R Z7605 u44 44) u104 104),Z3051,Z3051⟩,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5220 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1349,Z5747,Z1349,Z1349⟩,⟨(R (R Z2381 u78 78) u106 106),Z6694,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3103 u128 128),(R (R (R Z7659 u64 64) u88 88) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5284 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5974,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2604 113),(R Z6952 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R (R Z7842 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z830,(R (R Z5383 u84 84) u106 106),Z830,Z830⟩,⟨Z1818,(R Z6186 u88 88),Z1818,Z1818⟩,⟨Z2782,Z7209,Z2782,Z2782⟩,Z3774⟩,⟨⟨Z1114,(R Z5562 u103 103),Z1114,Z1114⟩,⟨Z2189,(R Z6472 u88 88),Z2189,Z2189⟩,⟨Z2976,Z7492,Z2976,Z2976⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5236 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1391,(R Z5796 u106 106),Z1391,Z1391⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6756 u104 104),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7698 u28 28) u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5300 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2654,(R (R Z7026 u64 64) u128 128),Z2654,Z2654⟩,Z3559⟩,⟨⟨Z928,(R Z5411 u84 84),Z928,Z928⟩,⟨(R u45 Z1879 45),Z6278,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2828,(R (R (R Z7271 u64 64) u104 104) u128 128),Z2828,Z2828⟩,Z3857⟩,⟨⟨Z1158,(R Z5618 u106 106),Z1158,Z1158⟩,⟨Z2236,(R Z6518 u28 28),Z2236,Z2236⟩,⟨Z3004,(R Z7532 u44 44),Z3004,Z3004⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5252 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1446,(R (R Z5822 u103 103) u106 106),Z1446,Z1446⟩,⟨(R u113 Z2517 113),(R (R Z6822 u44 44) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R (R Z7769 u44 44) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z475 12),(R Z5318 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6056 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2708 113),(R Z7095 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3642⟩,⟨⟨(R Z983 u84 84),Z5462,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1978,(R (R Z6398 u64 64) u128 128),Z1978,Z1978⟩,⟨Z2853,(R Z7325 u44 44),Z2853,Z2853⟩,Z3883⟩,⟨⟨Z1206,Z5654,Z1206,Z1206⟩,⟨(R u45 Z2298 45),(R (R Z6599 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3034,(R (R Z7570 u88 88) u104 104),Z3034,Z3034⟩,(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5268 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1487 93),(R Z5845 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2555 113),(R Z6859 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R (R Z7801 u44 44) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5346 u84 84),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6106,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2763,(R Z7154 u44 44),Z2763,Z2763⟩,Z3724⟩,⟨⟨Z1042,Z5504,Z1042,Z1042⟩,⟨(R Z2052 u8 8),Z6434,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2927 113),(R (R Z7369 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R (R Z4225 u15 15) u79 79) u106 106)⟩,⟨⟨(R u93 Z1293 93),Z5713,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2325 109),(R Z6638 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z7614 u44 44),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩,(R (R (R Z5204 u15 15) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5224 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1356,(R (R Z5761 u103 103) u106 106),Z1356,Z1356⟩,⟨(R u45 Z2385 45),Z6702,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1507 29),(R Z5982 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2614 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5393 u84 84) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z6210,Z1837,Z1837⟩,⟨Z2791,(R Z7229 u88 88),Z2791,Z2791⟩,Z3799⟩,⟨⟨Z1128,(R Z5571 u106 106),Z1128,Z1128⟩,⟨(R Z2210 u44 44),(R Z6480 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2987,(R (R Z7500 u64 64) u128 128),Z2987,Z2987⟩,(R (R Z4282 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,Z5803,Z1396,Z1396⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6794 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7708 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5304 u15 15) u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1566 29),Z6022,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2665,(R Z7057 u28 28),Z2665,Z2665⟩,Z3569⟩,⟨⟨(R Z933 u84 84),(R Z5415 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6350,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z7282 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3866⟩,⟨⟨Z1170,(R Z5629 u103 103),Z1170,Z1170⟩,⟨Z2240,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2240,Z2240⟩,⟨Z3011,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3011,Z3011⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5256 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5830 u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2523 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R Z7776 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5323 u84 84),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u80 Z1644 80),(R Z6070 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2731,(R Z7112 u88 88),Z2731,Z2731⟩,Z3651⟩,⟨⟨Z990,Z5477,Z990,Z990⟩,⟨Z1996,(R Z6406 u28 28),Z1996,Z1996⟩,⟨Z2863,(R Z7334 u88 88),Z2863,Z2863⟩,Z3963⟩,⟨⟨Z1214,Z5670,Z1214,Z1214⟩,⟨(R u109 Z2313 109),(R Z6606 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3042,Z3042⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5272 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1491 93),Z5855,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2575,Z6869,Z2575,Z2575⟩,⟨Z3432,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5355 u84 84) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1786,(R Z6128 u28 28),Z1786,Z1786⟩,⟨Z2770,(R (R Z7169 u64 64) u128 128),Z2770,Z2770⟩,Z3756⟩,⟨⟨(R u93 Z1076 93),Z5523,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2056 u8 8),Z6444,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2942,(R (R (R Z7376 u64 64) u104 104) u128 128),Z2942,Z2942⟩,(R (R Z4233 u15 15) u79 79)⟩,⟨⟨Z1316,Z5721,Z1316,Z1316⟩,⟨(R u45 Z2330 45),(R (R (R Z6651 u44 44) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3081,(R (R Z7629 u64 64) u128 128),Z3081,Z3081⟩,(R (R Z5208 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24892 ok24892)
