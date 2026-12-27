import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s19797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94560953024528) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 138001058463756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12618104422856248672326) (lf 3211535)) (node (node (lf 109960357789828) (lf 1135019264605519888) (lf 109960357789828) (lf 109960357789828)) (node (lf 11437260579116744491030) (lf 138004279394384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15369543845) (lf 3457353)) (node (node (lf 3691241495) (lf 963862685005905960) (lf 3691241495) (lf 3691241495)) (node (lf 516127) (lf 108861046964236) (lf 516127) (lf 516127)) (lf 139104396091597) (lf 4496539664)) (node (node (lf 8486285992611741450374) (lf 8855337974269622157364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 135252279689334) (lf 128106595147913) (lf 128106595147913)) (lf 7852433461) (lf 963864884028997667))) (node (node (node (lf 7158066364012550996100) (lf 963862685005709328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 1130494776941264932) (lf 131403384938639) (lf 131403384938639)) (lf 778315) (lf 3522847)) (node (node (lf 9887797121270128132100) (lf 94563637493790) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651826838) (lf 76974940848136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911015) (lf 3539291)) (node (node (lf 253979) (lf 7527055302971760164908) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 90169885884436) (lf 1728707) (lf 1728707)) (lf 7584211047) (lf 117653516083216)) (node (node (lf 101716705222823) (lf 8855401025763917086774) (lf 101716705222823) (lf 101716705222823)) (node (lf 42336231399437) (lf 1099008063262589036) (lf 42336231399437) (lf 42336231399437)) (lf 7986667575) (lf 900818886352863267))) (node (node (node (lf 13221601413) (lf 95663149137936) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 138001864065092) (lf 3691421747) (lf 3691421747)) (lf 106994141370981130044981282) (lf 3391789)) (node (node (lf 11745222795) (lf 900819985864507422) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 12349145096) (lf 1548459) (lf 1548459)) (lf 132506789388457) (lf 3408241)) (node (node (lf 1400995) (lf 9298059827641410191404) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 792724804888477732) (lf 1630279) (lf 1630279)) (lf 62129856946257) (lf 112161125400606)) (node (node (lf 8560118005452542083208) (lf 1135039055815114816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129756131000460) (lf 13153992772) (lf 129756131000460) (lf 129756131000460)) (lf 1711436585663037532) (lf 112161125400640))) (node (node (node (lf 10134610055) (lf 1080963973643681808) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 138005085356148) (lf 101716973740197) (lf 101716973740197)) (lf 7047258149) (lf 3408193)) (node (node (lf 14161191059) (lf 112155823800350) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 90169349013516) (lf 12685058221) (lf 12685058221)) (lf 68726792478765) (lf 3391869)) (node (node (lf 8412526040113757855906) (lf 900815588623450158) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 127554355527716) (lf 40136939708425) (lf 40136939708425)) (lf 1085498367919587504) (lf 900827139132686376)) (node (node (lf 11068532857727317475340) (lf 1130481580922486792) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728595) (lf 3219847) (lf 112155823800355)))) (node (node (node (node (lf 1138821) (lf 4295213072) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1130533258238197772) (lf 61026049777679) (lf 61026049777679)) (lf 118211661586583) (lf 3522833)) (node (node (lf 1006739467) (lf 1080981565829988368) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 138005219033168) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 3457357)) (node (node (lf 47832447049751) (lf 8855337967672552390696) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 8707908114877520871436) (lf 175926223028284) (lf 175926223028284)) (lf 139104127590573) (lf 95668450738192)) (node (node (lf 22542605918217) (lf 9298077846437966217268) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 108863462965318) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 138554908754148) (lf 810743593928343587))) (node (node (node (lf 2483101701) (lf 810742494416699408) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 1130534359360454692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1728715) (lf 3309861)) (node (node (lf 11610988677) (lf 900815587817930782) (lf 11610988677) (lf 11610988677)) (node (lf 12416630964) (lf 792724803009429512) (lf 12416630964) (lf 12416630964)) (lf 9076870068535266164902) (lf 3195235)) (node (node (lf 1548429) (lf 9297969755648862617644) (lf 1548429) (lf 1548429)) (node (lf 55531042086981) (lf 9932767252) (lf 55531042086981) (lf 55531042086981)) (lf 7449927727) (lf 138546787147792)) (node (node (lf 128104447402121) (lf 963880277192015936) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458639373) (lf 1044942878038360132) (lf 51132458639373) (lf 51132458639373)) (lf 135805928259766) (lf 1135006073083625524))) (node (node (node (lf 1006706695) (lf 98960341893136) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 138004279984232) (lf 12148170899) (lf 12148170899)) (lf 1876131) (lf 3457327)) (node (node (lf 44531361898509) (lf 1080963973643681822) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 107761266884616) (lf 2056383) (lf 2056383)) (lf 1049465172316979368) (lf 3506545)) (node (node (lf 24741763391493) (lf 9298077842039919706156) (lf 24741763391493) (lf 24741763391493)) (node (lf 14430052551) (lf 91270471270436) (lf 14430052551) (lf 14430052551)) (lf 1657386792662171728) (lf 10939432990)) (node (node (lf 3154485291) (lf 1080973869248577608) (lf 3154485291) (lf 3154485291)) (node (lf 16040648847) (lf 13288210502) (lf 16040648847) (lf 16040648847)) (lf 16980549869) (lf 117658683621440))) (node (node (node (lf 13355901063) (lf 5637668880) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 1130531062973005892) (lf 134702591025317) (lf 134702591025317)) (lf 7852564549) (lf 3522881)) (node (node (lf 945853788350218387) (lf 117653516222494) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091053) (lf 8707610877302113878028) (lf 16980091053) (lf 16980091053)) (lf 62129722466349) (lf 3506557)) (node (node (lf 1368103) (lf 7896125293534955274286) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 96768163971110) (lf 57729796874309) (lf 57729796874309)) (lf 13651122103080490516530) (lf 92364614426664)) (node (node (lf 95119232770189) (lf 1130494775062216712) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 3449251) (lf 1080976068271767619)))) (node (node (node (node (lf 1138823) (lf 117653515780112) (lf 1138823) (lf 1138823)) (node (lf 131403519221931) (lf 1130531059349127182) (lf 131403519221931) (lf 131403519221931)) (lf 118211594469526) (lf 3408153)) (node (node (lf 11476787339) (lf 92363272028190) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 1130537662458789992) (lf 101717107859607) (lf 101717107859607)) (lf 7986798631) (lf 3391829)) (node (node (lf 100065692762246) (lf 8855355982071061905448) (lf 100065692762246) (lf 100065692762246)) (node (lf 21475369020) (lf 101166882078734) (lf 21475369020) (lf 21475369020)) (lf 9298240007368016167084) (lf 4496818192)) (node (node (lf 1333088032240467976) (lf 900819985864589366) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679563) (lf 129754184122448) (lf 1679563) (lf 1679563)) (lf 138554908639412) (lf 918829992434565166))) (node (node (node (lf 2483200005) (lf 918828887084204048) (lf 2483200005) (lf 2483200005)) (node (lf 132503030849709) (lf 1130511269750145062) (lf 132503030849709) (lf 132503030849709)) (lf 6241820749) (lf 3309863)) (node (node (lf 1171471) (lf 98960341893150) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 891809492369981448) (lf 499763) (lf 499763)) (lf 7047258153) (lf 3178857)) (node (node (lf 10551960982613777399822) (lf 900814488306450476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 90170020102166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194343) (lf 98966985670686)) (node (node (lf 128104447385737) (lf 963882476215304256) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 127555697705040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 206716105818216) (lf 100066497560630))) (node (node (node (lf 2617368583) (lf 963869282075574288) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 138005085290612) (lf 16308920467) (lf 16308920467)) (lf 1990891) (lf 3391797)) (node (node (lf 1225023080250851340) (lf 117653516058654) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1126004373065187498) (lf 127552476479496) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7449960491) (lf 3375481)) (node (node (lf 88255274414894044026257412) (lf 7527082325669036064814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 1044931881579905060) (lf 118210990497927) (lf 118210990497927)) (lf 16175194349) (lf 117653516083230)) (node (node (lf 11611234443) (lf 1135019264605585484) (lf 11611234443) (lf 11611234443)) (node (lf 15973531790) (lf 15838576720) (lf 15973531790) (lf 15973531790)) (lf 210014640521278) (lf 138549404860480))) (node (node (node (lf 1140924423) (lf 918844280247222288) (lf 1140924423) (lf 1140924423)) (node (lf 9002857885867424759972) (lf 1130538759554515012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443580645) (lf 3227973)) (node (node (lf 5704687637) (lf 1135024762163740702) (lf 5704687637) (lf 5704687637)) (node (lf 4362592303) (lf 11812306956) (lf 4362592303) (lf 4362592303)) (lf 110016382146554406048989228) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 9298122879135705120814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 1098975077242667046) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16577880243) (lf 1080971124227833896)) (node (node (lf 103915728511117) (lf 137997836746760) (lf 103915728511117) (lf 103915728511117)) (lf 64327135043605) (lf 3383707) (lf 131948912214083)))) (node (node (node (node (lf 1204363) (lf 810740295393411088) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 137998642053140) (lf 105015240155279) (lf 105015240155279)) (lf 778333) (lf 3408159)) (node (node (lf 24740152582149) (lf 1134999473395925022) (lf 24740152582149) (lf 24740152582149)) (node (lf 7010591510958326464662) (lf 1130537662861443182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257863) (lf 3424599)) (node (node (lf 1543675913) (lf 8855401018067335692328) (lf 1543675913) (lf 1543675913)) (node (lf 680003) (lf 12349194254) (lf 680003) (lf 680003)) (lf 9298240007367613317292) (lf 10939432976)) (node (node (lf 97318121824421) (lf 1080963973643763766) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663115) (lf 15839133804) (lf 1663115) (lf 1663115)) (lf 974935) (lf 963865983540813870))) (node (node (node (lf 10000343173) (lf 1135001672419213328) (lf 10000343173) (lf 10000343173)) (node (lf 131953275027628) (lf 1130531060959739942) (lf 131953275027628) (lf 131953275027628)) (lf 6376054815) (lf 3457321)) (node (node (lf 25839664226311) (lf 963869282075574302) (lf 25839664226311) (lf 25839664226311)) (node (lf 417835) (lf 1098975075229401096) (lf 417835) (lf 417835)) (lf 7047028777) (lf 3211631)) (node (node (lf 352291) (lf 1135001672419377196) (lf 352291) (lf 352291)) (node (lf 918844288368394372) (lf 12349259798) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911023) (lf 4496818206)) (node (node (lf 128105521160329) (lf 131948912214080) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886822541) (lf 15973417070) (lf 130305886822541) (lf 130305886822541)) (lf 2072827) (lf 963870381587324982))) (node (node (node (lf 9597689991) (lf 900819985864507408) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 16845832272) (lf 64324987297813) (lf 64324987297813)) (lf 1876069) (lf 3359035)) (node (node (lf 1543675923) (lf 109956800512030) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 78074720927756) (lf 8389140541) (lf 8389140541)) (lf 1941613) (lf 3539321)) (node (node (lf 99517145063557) (lf 95663149285422) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 1044936279626416164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177961) (lf 138546787147806)) (node (node (lf 1417261) (lf 1080981565829988436) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 135255500439656) (lf 62127843418129) (lf 62127843418129)) (lf 2064624) (lf 109956800512067))) (node (node (node (lf 79791760605864921497911300) (lf 1135017065582231568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633258023) (lf 1130534361642156102) (lf 65424633258023) (lf 65424633258023)) (lf 15906676933) (lf 3227975)) (node (node (lf 98966046916740) (lf 7379508369780556333096) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309023) (lf 12349177868) (lf 4228309023) (lf 4228309023)) (lf 139104127639725) (lf 3539327)) (node (node (lf 100616656707719) (lf 98961684168756) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532530700077023240) (lf 1507504) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 8389566579) (lf 810742501865848876)) (node (node (lf 8707709976289488486564) (lf 1130534357481406472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544308434414017740820) (lf 3457291) (lf 1135024762163740707))))) (node (node (node (node (node (lf 548871) (lf 95660598870032) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1130511268005314572) (lf 1433647) (lf 1433647)) (lf 12617996332616565440534) (lf 3244303)) (node (node (lf 900812293645844612) (lf 117653516222480) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437512784544503578646) (lf 138004547862608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1892455) (lf 3490121)) (node (node (lf 5838725143) (lf 1134999473396121640) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 9395896332) (lf 12819292335) (lf 12819292335)) (lf 139104396091565) (lf 92369915805712)) (node (node (lf 8486322021408760414342) (lf 9298059832039456702516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 891820490170613828) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 1080958476085649452))) (node (node (node (lf 1089541) (lf 1080956277062172688) (lf 1089541) (lf 1089541)) (node (lf 7010555477762724118670) (lf 138000521789476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 778267) (lf 3178789)) (node (node (lf 11610988683) (lf 963864884028997662) (lf 11610988683) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 792711608869699592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781959) (lf 3318163)) (node (node (lf 221195) (lf 810742495222071340) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 11812372500) (lf 1613893) (lf 1613893)) (lf 62129856897071) (lf 131952334995472)) (node (node (lf 97318121824393) (lf 9298122883533751631926) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 1099009162774216814) (lf 59928820162629) (lf 59928820162629)) (lf 135805995245751) (lf 918833290969448500))) (node (node (node (lf 11074183301) (lf 963865983540641808) (lf 11074183301) (lf 11074183301)) (node (lf 3557187603) (lf 138001998282822) (lf 3557187603) (lf 3557187603)) (lf 1892581) (lf 3457325)) (node (node (lf 11745222791) (lf 918834384642424862) (lf 11745222791) (lf 11745222791)) (node (lf 2056381) (lf 1044936277747367944) (lf 2056381) (lf 2056381)) (lf 132506789159081) (lf 3441009)) (node (node (lf 1466531) (lf 918828887621337132) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 828753601907441700) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129856913489) (lf 112155286855710)) (node (node (lf 8560118009301034123400) (lf 918844280784126024) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040681671) (lf 127556503011396) (lf 16040681671) (lf 16040681671)) (lf 1711436585663037500) (lf 112155286855744))) (node (node (node (lf 11208351879) (lf 1135007169977434128) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 1130512371275055172) (lf 103916265447589) (lf 103916265447589)) (lf 7852630117) (lf 3440961)) (node (node (lf 12013723795) (lf 963882476215304222) (lf 12013723795) (lf 12013723795)) (node (lf 1548469) (lf 8707601870102859120652) (lf 1548469) (lf 1548469)) (lf 62129722662989) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 7896107279136445759534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 129753378816036) (lf 57729796874311) (lf 57729796874311)) (lf 7986913395) (lf 918826688060915747)) (node (node (lf 11068532865973856059404) (lf 1130484879457419272) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5839167571) (lf 3260675) (lf 112161125466188)))) (node (node (node (node (lf 1204357) (lf 109955994861584) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 1130537656284774412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 135804116164759) (lf 3277077)) (node (node (lf 2885804043) (lf 1135024762163740688) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957911) (lf 16846225512) (lf 101717107957911) (lf 101717107957911)) (lf 7986864231) (lf 3490125)) (node (node (lf 84023517546408279781031942) (lf 9298059825442386935848) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028284) (lf 792723703900438542) (lf 175926223028284) (lf 175926223028284)) (lf 130307497500845) (lf 98966985670672)) (node (node (lf 57727112241189) (lf 1135006070466052148) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325832) (lf 13288996934) (lf 127556839325832) (lf 127556839325832)) (lf 1135041812513980596) (lf 95668450885678))) (node (node (node (lf 4630585349) (lf 819749693805658128) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 1130537657895387172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056403) (lf 3326245)) (node (node (lf 13758472325) (lf 95663149137950) (lf 13758472325) (lf 13758472325)) (node (lf 12416630952) (lf 828753600028393480) (lf 12416630952) (lf 12416630952)) (lf 1908841) (lf 3228003)) (node (node (lf 12617678988) (lf 819749694476828716) (lf 12617678988) (lf 12617678988)) (node (lf 46734412128261) (lf 134150351650836) (lf 46734412128261) (lf 46734412128261)) (lf 13503521126143666995246) (lf 92369915805726)) (node (node (lf 101716705222821) (lf 1080973869248479296) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551661581) (lf 1062957276547874884) (lf 59928551661581) (lf 59928551661581)) (lf 135805928128694) (lf 100066497396790))) (node (node (node (lf 2617319431) (lf 900818886352863248) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 138004548419692) (lf 16308936883) (lf 16308936883)) (lf 1925351) (lf 3309875)) (node (node (lf 44531361898505) (lf 109955995140126) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 8560172030501967134728) (lf 1466539) (lf 1466539)) (lf 1080992019110232232) (lf 3539313)) (node (node (lf 88255274414894044227608610) (lf 8855401020266358947884) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503794375) (lf 8560036937906308562980) (lf 15503794375) (lf 15503794375)) (lf 1657386792662138960) (lf 5637693470)) (node (node (lf 7181017131) (lf 1135017065582329928) (lf 7181017131) (lf 7181017131)) (node (lf 15973564614) (lf 127556637229126) (lf 15973564614) (lf 15973564614)) (lf 1139548161054703804) (lf 117653516083264))) (node (node (node (lf 13356032135) (lf 117653516058640) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 1130533261996294212) (lf 134702591025301) (lf 134702591025301)) (lf 7852564517) (lf 3547567)) (node (node (lf 1220629) (lf 131948912214046) (lf 1220629) (lf 1220629)) (node (lf 2072765) (lf 101166882062348) (lf 2072765) (lf 2072765)) (lf 68726792429645) (lf 3539325)) (node (node (lf 88859811120685952419553314) (lf 8855355985369596788782) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 11812519974) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 107213658685480)) (node (node (lf 130303739125925) (lf 138000521560072) (lf 130303739125925) (lf 130303739125925)) (lf 16309182611) (lf 3482023) (lf 1080976073842098252)))) (node (node (node (node (lf 1204359) (lf 131948911771664) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 1130533258372415502) (lf 105015240155303) (lf 105015240155303)) (lf 135254360342678) (lf 3424537)) (node (node (lf 13624270987) (lf 900812289282998302) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 1130538761970434152) (lf 135802102669479) (lf 135802102669479)) (lf 6912794663) (lf 3424597)) (node (node (lf 117657878806662) (lf 9298077839840896450600) (lf 117657878806662) (lf 117657878806662)) (node (lf 565315) (lf 96766553358350) (lf 565315) (lf 565315)) (lf 8855504637150434525356) (lf 109955995164688)) (node (node (lf 1333122667058085924) (lf 918834384642506806) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15772262603) (lf 134152230699088) (lf 15772262603) (lf 15772262603)) (lf 2023543) (lf 95663149309998))) (node (node (node (lf 4630683653) (lf 94563637493776) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849705) (lf 1130512369261789222) (lf 132503030849705) (lf 132503030849705)) (lf 8389369941) (lf 3326247)) (node (node (lf 17043571204107) (lf 900818886352863262) (lf 17043571204107) (lf 17043571204107)) (node (lf 499755) (lf 96766150705160) (lf 499755) (lf 499755)) (lf 7584161865) (lf 3211625)) (node (node (lf 1335331) (lf 918828887084367916) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8560027923010472411158) (lf 125907840344261) (lf 125907840344261)) (lf 132507192058031) (lf 100066497314846)) (node (node (lf 101716705222793) (lf 1080976068271767616) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827939107644646129676) (lf 129754720993360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 25233899636) (lf 100061195821110))) (node (node (node (lf 4764852231) (lf 1080962874132037648) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 138005219508342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925283) (lf 3424565)) (node (node (lf 1225023080250851336) (lf 131948912050206) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548349) (lf 129751499767816) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 3408249)) (node (node (lf 99517413531813) (lf 9297969756748374245422) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 1098975077108449316) (lf 15503909063) (lf 15503909063)) (lf 132507192107185) (lf 131952334995486)) (node (node (lf 15772000427) (lf 8855401037858544992332) (lf 15772000427) (lf 15772000427)) (node (lf 130855441318030) (lf 16375513168) (lf 130855441318030) (lf 130855441318030)) (lf 210014103650366) (lf 138546787147840))) (node (node (node (lf 1140924421) (lf 109956800512016) (lf 1140924421) (lf 1140924421)) (node (lf 9002857885867424759956) (lf 138001997496390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15638241477) (lf 3293509)) (node (node (lf 10182981059645083369476) (lf 7379472340983537303592) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592287) (lf 1098975075497836556) (lf 4362592287) (lf 4362592287)) (lf 132507057873101) (lf 3441023)) (node (node (lf 100617059377319) (lf 7527091336166825705524) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101424440460528091144) (lf 1044936279760633894) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16309182643) (lf 1134999476013858856)) (node (node (lf 130304007577741) (lf 16845438984) (lf 130304007577741) (lf 130304007577741)) (lf 12544308438262509879364) (lf 3178761) (lf 138549404860500)))) (node (node (node (node (lf 1335435) (lf 92363272028176) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 1130533258775068692) (lf 131403519221903) (lf 131403519221903)) (lf 761939) (lf 3440927)) (node (node (lf 42332338626565) (lf 94562295316510) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925158) (lf 1130538762373087342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257831) (lf 3490135)) (node (node (lf 18790662164) (lf 9298122875837170237480) (lf 18790662164) (lf 18790662164)) (node (lf 1614019) (lf 108861181181966) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 5637693456)) (node (node (lf 101716168335525) (lf 7896107283534492270646) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 15973351534) (lf 1679437) (lf 1679437)) (lf 974903) (lf 1080959579020197934))) (node (node (node (lf 11074084997) (lf 95661806960656) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027624) (lf 1130533259983028262) (lf 131953275027624) (lf 131953275027624)) (lf 778271) (lf 3506473)) (node (node (lf 25840603766799) (lf 1080962874132037662) (lf 25840603766799) (lf 25840603766799)) (node (lf 11584834534455200006170) (lf 1107982274484158472) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 108807456308923179341512744) (lf 3244399)) (node (node (lf 417827) (lf 7527172396562072010796) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1107986673470193686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080995317913796782) (lf 109962102112286)) (node (node (lf 6789194545579406164104) (lf 138546787287104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129756131049668) (lf 16376070260) (lf 129756131049668) (lf 129756131049668)) (lf 2056435) (lf 1135007172595253302))) (node (node (node (lf 10134560903) (lf 918834384642424848) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950764785700) (lf 2056376) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 7315726437) (lf 3391803)) (node (node (lf 3422740499) (lf 963880277192015902) (lf 3422740499) (lf 3422740499)) (node (lf 4094074925) (lf 6125057699778824273932) (lf 4094074925) (lf 4094074925)) (lf 68727060930667) (lf 3187075)) (node (node (lf 99517413499013) (lf 963865983540789294) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 132507057856689) (lf 810740302842593320)) (node (node (lf 59926403915789) (lf 9298239994716249522262) (lf 59926403915789) (lf 59926403915789)) (lf 62127843385361) (lf 3162371) (lf 1080973869248479299))) (node (node (node (lf 110512261111943) (lf 112155823800336) (lf 110512261111943) (lf 110512261111943)) (node (lf 65424633258007) (lf 1130537660177088582) (lf 65424633258007) (lf 65424633258007)) (lf 15906676901) (lf 3293511)) (node (node (lf 1237015) (lf 7527082322370501181480) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1062950676525318156) (lf 516151) (lf 516151)) (lf 130307900154029) (lf 107213658325027)) (node (node (lf 127005875314855) (lf 963869282075672628) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 127555698294888) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 68727329415221) (lf 819749701120606252)) (node (node (lf 8707655931444491223180) (lf 1130538755527983112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12544308438262509764628) (lf 3195149) (lf 1135024762163740739))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98959536406544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 137998105182220) (lf 61026049810447) (lf 61026049810447)) (lf 12618104422856248672278) (lf 3457297)) (node (node (lf 109962438189190) (lf 131948912214032) (lf 109962438189190) (lf 109962438189190)) (node (lf 11437512780695877238806) (lf 138004682096720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449944167) (lf 3539273)) (node (node (lf 5838921751) (lf 7527172394363048755240) (lf 5838921751) (lf 5838921751)) (node (lf 12819284142) (lf 127552744914956) (lf 12819284142) (lf 12819284142)) (lf 132507057627309) (lf 94568939094032)) (node (node (lf 8486322024707295297670) (lf 918833285667848244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839325892) (lf 107763951337540) (lf 127556839325892) (lf 127556839325892)) (lf 139104664576181) (lf 1135001675037114412))) (node (node (node (lf 872488965) (lf 1134999473395925008) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 1130512369127571492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 680011) (lf 3195173)) (node (node (lf 13758472331) (lf 1135001672419213342) (lf 13758472331) (lf 13758472331)) (node (lf 101717107974313) (lf 792723703497785352) (lf 101717107974313) (lf 101717107974313)) (lf 16577781927) (lf 3514795)) (node (node (lf 1220749) (lf 7379508371979579588652) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 1098975076034707476) (lf 46734412161093) (lf 46734412161093)) (lf 7584210991) (lf 131948912074768)) (node (node (lf 101716168335497) (lf 918844280247222336) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 107764488208452) (lf 44535388872717) (lf 44535388872717)) (lf 135805189939383) (lf 98966985932852))) (node (node (node (lf 13221666949) (lf 1080959575597105168) (lf 13221666949) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 16845766736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1925349) (lf 3506477)) (node (node (lf 95667109314694) (lf 100061195714590) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 1107986672530669576) (lf 1564851) (lf 1564851)) (lf 1080992019110461640) (lf 3457393)) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 7231871364596804927524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722695761) (lf 112163272884254)) (node (node (lf 8560118009301034107016) (lf 8855355999663247949896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13624729743) (lf 129755526299716) (lf 13624729743) (lf 13624729743)) (lf 1711436585662906428) (lf 5637693504))) (node (node (node (lf 13355835527) (lf 109955995140112) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 138001863278660) (lf 103916265447573) (lf 103916265447573)) (lf 7315693637) (lf 3473729)) (node (node (lf 14161207443) (lf 1080976068271767582) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 792724803277864972) (lf 16980091061) (lf 16980091061)) (lf 68727060930637) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 8855337970971087274030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 130852890460196) (lf 44535120453641) (lf 44535120453641)) (lf 7986896979) (lf 918841537642201128)) (node (node (lf 11068532865973856010252) (lf 1130485978969063432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 5704933395) (lf 3293443) (lf 112155823800387)))) (node (node (node (node (lf 1335429) (lf 112155286552592) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 138000521609230) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 135804116066455) (lf 3162391)) (node (node (lf 80396297311661228071944203) (lf 1135039055815114768) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015777091735) (lf 1130533264412213352) (lf 105015777091735) (lf 105015777091735)) (lf 7449927751) (lf 3244369)) (node (node (lf 118209782145171) (lf 918826688598081576) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 828752500919402510) (lf 175926223028284) (lf 175926223028284)) (lf 139104127393965) (lf 100066497314832)) (node (node (lf 57727112241161) (lf 8855401024664405458996) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839309448) (lf 1062958375522631750) (lf 127556839309448) (lf 127556839309448)) (lf 138554908754100) (lf 900815587817930787))) (node (node (node (lf 2483134469) (lf 94562295316496) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1130538757407031332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056395) (lf 3162407)) (node (node (lf 13758734477) (lf 963865983540641822) (lf 13758734477) (lf 13758734477)) (node (lf 12416614568) (lf 101166882029576) (lf 12416614568) (lf 12416614568)) (lf 7584161895) (lf 3309923)) (node (node (lf 10551816850382935736334) (lf 7527091331768779194412) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 55531042021381) (lf 6125057705276382412822) (lf 55531042021381) (lf 55531042021381)) (lf 16175194347) (lf 94568939094046)) (node (node (lf 101716168319113) (lf 1135017065582231616) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 13289062470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 135805122822326) (lf 900819991971561526))) (node (node (node (lf 4764803079) (lf 918833285130780688) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 138004682637422) (lf 12282388627) (lf 12282388627)) (lf 1990887) (lf 3326259)) (node (node (lf 44531361882121) (lf 112155286831134) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056371) (lf 108860778528776) (lf 2056371) (lf 2056371)) (lf 1080992018976014504) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 9298122878036193493036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 101166882258980) (lf 13490512007) (lf 13490512007)) (lf 1657386792527921232) (lf 117653515821086)) (node (node (lf 90068884478223274941366282) (lf 9298239987019668127816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13557612686) (lf 129755660517446) (lf 13557612686) (lf 13557612686)) (lf 7986864223) (lf 131952334995520))) (node (node (node (lf 7305658333200028598407) (lf 131948912050192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 1130534361507938372) (lf 134702322458773) (lf 134702322458773)) (lf 6778560549) (lf 3178821)) (node (node (lf 5704425491) (lf 138546787287070) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 891809492638416908) (lf 1564735) (lf 1564735)) (lf 68726792429613) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 963865983540953134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1044931881714122790) (lf 57729259970569) (lf 57729259970569)) (lf 16443662547) (lf 963862685005709347)) (node (node (lf 97318390243469) (lf 1130511267736879112) (lf 97318390243469) (lf 97318390243469)) (lf 1089988771729391762) (lf 3514795) (lf 1135019264605519939)))) (node (node (node (node (lf 1335431) (lf 138546786844688) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 138001058529300) (lf 97318524477583) (lf 97318524477583)) (lf 135254360244374) (lf 3522841)) (node (node (lf 909820592747806859) (lf 92364614205470) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802102669463) (lf 1130534364192292972) (lf 135802102669463) (lf 135802102669463)) (lf 16040927463) (lf 3490133)) (node (node (lf 117659959222418) (lf 1080956277062533160) (lf 117659959222418) (lf 117659959222418)) (node (lf 581699) (lf 11812323342) (lf 581699) (lf 581699)) (lf 9298240007368015970476) (lf 112161125400592)) (node (node (lf 1333122667058085896) (lf 100061195796534) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13758980235) (lf 135251742343248) (lf 13758980235) (lf 13758980235)) (lf 974963) (lf 963865983540641827))) (node (node (node (lf 4630814725) (lf 963864884028997648) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833321) (lf 137999850012710) (lf 132503030833321) (lf 132503030833321)) (lf 8389369933) (lf 3375401)) (node (node (lf 25839664226315) (lf 918833285130780702) (lf 25839664226315) (lf 25839664226315)) (node (lf 516147) (lf 11812274184) (lf 516147) (lf 516147)) (lf 7584161833) (lf 3342697)) (node (node (lf 303139) (lf 94563637657644) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 8781388851895389683734) (lf 112713432342661) (lf 112713432342661)) (lf 16175194287) (lf 4295254046)) (node (node (lf 128105521225897) (lf 1135019264605519936) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114897932) (lf 135252279214160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 25233899624) (lf 963870381587218467))) (node (node (node (lf 2617434119) (lf 1135006070465789968) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 138001864130628) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3359031)) (node (node (lf 1225023080250834952) (lf 138546787123230) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575925) (lf 9076842994153359736840) (lf 4362575925) (lf 4362575925)) (lf 15906726091) (lf 3424633)) (node (node (lf 95119098552453) (lf 900815587818078254) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 891813892295540772) (lf 14430036103) (lf 14430036103)) (lf 16175194345) (lf 131948912074782)) (node (node (lf 11745452171) (lf 9298122895628379537484) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 16509747280) (lf 62127843418185) (lf 62127843418185)) (lf 1720439936224313406) (lf 918844280247222307))) (node (node (node (lf 2751602697) (lf 963880277192015888) (lf 2751602697) (lf 2751602697)) (node (lf 9002857884217955877012) (lf 1130531063107223622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15638241445) (lf 3162439)) (node (node (lf 12147925139) (lf 783718698434543656) (lf 12147925139) (lf 12147925139)) (node (lf 532543) (lf 882806691430170636) (lf 532543) (lf 532543)) (lf 132507057873069) (lf 3473791)) (node (node (lf 96218610196615) (lf 900818886352961588) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754491495030974873608) (lf 1107986674543935526) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 9224480056519836713138) (lf 1135014319756378152)) (node (node (lf 130303739076749) (lf 1130531058946473992) (lf 130303739076749) (lf 130303739076749)) (lf 12544200348022960848916) (lf 3211529) (lf 1080981565829988387)))) (node (node (node (node (lf 1597579) (lf 900812289282998288) (lf 1597579) (lf 1597579)) (node (lf 105015105872015) (lf 1130534358286712852) (lf 105015105872015) (lf 105015105872015)) (lf 761931) (lf 3473695)) (node (node (lf 42334217707533) (lf 900814488306286622) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925142) (lf 792710509358055432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577847527) (lf 3359067)) (node (node (lf 18790662152) (lf 783720897457799212) (lf 18790662152) (lf 18790662152)) (node (lf 1630403) (lf 9530114062) (lf 1630403) (lf 1630403)) (lf 7584211051) (lf 117653515821072)) (node (node (lf 92919941079177) (lf 7896125297933001785398) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 16376004724) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575) (lf 1135002774548742190))) (node (node (node (lf 13221568645) (lf 900815587817930768) (lf 13221568645) (lf 13221568645)) (node (lf 131953275011240) (lf 1130534359494672422) (lf 131953275011240) (lf 131953275011240)) (lf 843877) (lf 3195179)) (node (node (lf 9961376916589078724614) (lf 1135006070465789982) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1564861) (lf 882806691161735176) (lf 1564861) (lf 1564861)) (lf 132506789404873) (lf 3285391)) (node (node (lf 1351843) (lf 900814489111822380) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 10066984982) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974385) (lf 109955995164702)) (node (node (lf 8560118009301034123428) (lf 1080981565829988416) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713499443340) (lf 16510287990) (lf 112713499443340) (lf 112713499443340)) (lf 2056427) (lf 109955995164736))) (node (node (node (lf 11208302727) (lf 100061195714576) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950764785684) (lf 138004280049768) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 7852597349) (lf 3350935)) (node (node (lf 10134659219) (lf 1080973869248479262) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 792723703766220812) (lf 8389107765) (lf 8389107765)) (lf 62129722712141) (lf 3219847)) (node (node (lf 125906229502117) (lf 1135002771931004974) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 108862657576996) (lf 44535120453701) (lf 44535120453701)) (lf 16175177905) (lf 92369916002344)) (node (node (lf 11068316684945203691532) (lf 137997836312584) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1513254010118275088) (lf 3187075) (lf 1135017065582231587))) (node (node (node (lf 110512261111941) (lf 963882476215304208) (lf 110512261111941) (lf 110512261111941)) (node (lf 65425170161703) (lf 1130538759688732742) (lf 65425170161703) (lf 65425170161703)) (lf 16443547845) (lf 3342663)) (node (node (lf 2080563219) (lf 900812289283194920) (lf 2080563219) (lf 2080563219)) (node (lf 4228243487) (lf 882782498147827724) (lf 4228243487) (lf 4228243487)) (lf 132507057823949) (lf 112161125400643)) (node (node (lf 100617059360903) (lf 1080962874132135988) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 129754721550444) (lf 128106595147973) (lf 128106595147973)) (lf 8389566549) (lf 94568939257900)) (node (node (lf 8707709976289488486540) (lf 1130484879725854732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1761367) (lf 3244301) (lf 1135039055815114819))))) (node (node (node (node (node (lf 1106053) (lf 100059182252048) (lf 1106053) (lf 1106053)) (node (lf 61027123585063) (lf 1130531059214909452) (lf 61027123585063) (lf 61027123585063)) (lf 135804116164807) (lf 3490065)) (node (node (lf 109962438189188) (lf 138546787287056) (lf 109962438189188) (lf 109962438189188)) (node (lf 11437512784544503480342) (lf 138005084799056) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7047274567) (lf 3391821)) (node (node (lf 30238650327059) (lf 900812290088566824) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223028284) (lf 129751768203276) (lf 175926223028284) (lf 175926223028284)) (lf 139104127590605) (lf 94562496643088)) (node (node (lf 1384489) (lf 8855355988668131672116) (lf 1384489) (lf 1384489)) (node (lf 110514207752328) (lf 13154779204) (lf 110514207752328) (lf 110514207752328)) (lf 139104664461493) (lf 1135001672419401772))) (node (node (node (lf 1409359877) (lf 783720896249823248) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 1130533259848810532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12765570287955020955674) (lf 3260709)) (node (node (lf 112711552835723) (lf 95661806960670) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717040857256) (lf 828752500516749320) (lf 101717040857256) (lf 101717040857256)) (lf 15503777959) (lf 3162467)) (node (node (lf 1548437) (lf 7527082324569524437036) (lf 1548437) (lf 1548437)) (node (lf 55531042054213) (lf 12349243412) (lf 55531042054213) (lf 55531042054213)) (lf 7449960495) (lf 138549404860432)) (node (node (lf 128105521160359) (lf 109956800512064) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 13154844740) (lf 59928820162573) (lf 59928820162573)) (lf 135805928259798) (lf 963869282075574307))) (node (node (node (lf 13221798021) (lf 1135002771930857488) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 2056368) (lf 12282405043) (lf 12282405043)) (lf 1990885) (lf 3359023)) (node (node (lf 9346855575561) (lf 963870381587218462) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564843) (lf 882780299124572168) (lf 1564843) (lf 1564843)) (lf 1080992019110461608) (lf 3482023)) (node (node (lf 29140078370853) (lf 8855355984270085161004) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 7305658340891777351716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1657386792662171752) (lf 5637431326)) (node (node (lf 1400875) (lf 9298077857433082495048) (lf 1400875) (lf 1400875)) (node (lf 16040681615) (lf 134153572876356) (lf 16040681615) (lf 16040681615)) (lf 1711436585126035516) (lf 117653516058659))) (node (node (node (lf 11208417415) (lf 112155286831120) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 16845930564) (lf 101716973625493) (lf 101716973625493)) (lf 7315693605) (lf 3506497)) (node (node (lf 14161436819) (lf 1135019264605519902) (lf 14161436819) (lf 14161436819)) (node (lf 1548461) (lf 7231871351402665394188) (lf 1548461) (lf 1548461)) (lf 68727060930605) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 9298059828740921819182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 101166882275366) (lf 57729259986953) (lf 57729259986953)) (lf 7986896947) (lf 92369916166184)) (node (node (lf 97318390292621) (lf 1130493675550572552) (lf 97318390292621) (lf 97318390292621)) (lf 16309215443) (lf 3350935) (lf 963882476215304227)))) (node (node (node (node (lf 1597573) (lf 5637390352) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 137998239399950) (lf 97318524510375) (lf 97318524510375)) (lf 135254360342726) (lf 3375385)) (node (node (lf 9597722763) (lf 783718697226534942) (lf 9597722763) (lf 9597722763)) (node (lf 135802505339063) (lf 1130534363923857512) (lf 135802505339063) (lf 135802505339063)) (lf 7449927719) (lf 3375445)) (node (node (lf 118209782145159) (lf 7896125290236420390952) (lf 118209782145159) (lf 118209782145159)) (node (lf 21475369022) (lf 90169483231246) (lf 21475369022) (lf 21475369022)) (lf 9298240007368016167116) (lf 10939269136)) (node (node (lf 57727112224777) (lf 9298122882434240004148) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1441872) (lf 1663051) (lf 1663051)) (lf 134706416615604) (lf 900815593925050414))) (node (node (node (lf 4630618117) (lf 900814488306286608) (lf 4630618117) (lf 4630618117)) (node (lf 97318524526761) (lf 138000521805862) (lf 97318524526761) (lf 97318524526761)) (lf 16778936522) (lf 3227943)) (node (node (lf 918828891447050372) (lf 1080959575597105182) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516157) (lf 882802293115224072) (lf 516157) (lf 516157)) (lf 7584161893) (lf 3342691)) (node (node (lf 10551960982613777399830) (lf 7896026213243641315372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 828752501456273430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507192090799) (lf 95668450738206)) (node (node (lf 128105521160357) (lf 112155823800384) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 1507408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986913385) (lf 918834390481076278))) (node (node (node (lf 1543626759) (lf 98961684070416) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 134152230699035) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 3375413)) (node (node (lf 1224988445433233416) (lf 5637668894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056363) (lf 9127460872) (lf 2056363) (lf 2056363)) (lf 7449976939) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 7379508373079091216430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 11812503588) (lf 127008023060679) (lf 127008023060679)) (lf 132507192107241) (lf 117658683621406)) (node (node (lf 11745468587) (lf 1080976068271833164) (lf 11745468587) (lf 11745468587)) (node (lf 15973564558) (lf 15570108496) (lf 15973564558) (lf 15973564558)) (lf 210014640652350) (lf 131948912074816))) (node (node (node (lf 1122313) (lf 138546787123216) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 1130537660042870852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906709733) (lf 3195205)) (node (node (lf 5704425477) (lf 1080981565829988382) (lf 5704425477) (lf 5704425477)) (node (lf 4362592311) (lf 96766419140620) (lf 4362592311) (lf 4362592311)) (lf 68726792233005) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 8855401021365870575662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 1062946280223637542) (lf 57729796874249) (lf 57729796874249)) (lf 16577880275) (lf 963862685005930536)) (node (node (lf 130304007577765) (lf 1130512367248523272) (lf 130304007577765) (lf 130304007577765)) (lf 46734814781461) (lf 3547567) (lf 117653516222499)))) (node (node (node (node (lf 1597575) (lf 774711497837576208) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 1130511268542185492) (lf 131403519221927) (lf 131403519221927)) (lf 1108003719927611542) (lf 3359007)) (node (node (lf 1155085) (lf 963862685005709342) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1130537662727225452) (lf 100617327796375) (lf 100617327796375)) (lf 16577798375) (lf 3408215)) (node (node (lf 117659959222406) (lf 1134999473396285480) (lf 117659959222406) (lf 117659959222406)) (node (lf 614467) (lf 1098975075632054286) (lf 614467) (lf 614467)) (lf 9298226494919463764140) (lf 112155286855696)) (node (node (lf 1333122667058069512) (lf 963870381587300406) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1925323) (lf 15570698344) (lf 1925323) (lf 1925323)) (lf 974951) (lf 963865988708352046))) (node (node (node (lf 9463472261) (lf 1080958476085461008) (lf 9463472261) (lf 9463472261)) (node (lf 97318457409704) (lf 16845684774) (lf 97318457409704) (lf 97318457409704)) (lf 778327) (lf 3424553)) (node (node (lf 17043571204103) (lf 98961684070430) (lf 17043571204103) (lf 17043571204103)) (node (lf 516139) (lf 1044931879700856840) (lf 516139) (lf 516139)) (lf 62129453998121) (lf 3244397)) (node (node (lf 319523) (lf 963864884029161516) (lf 319523) (lf 319523)) (node (lf 1026932878649893058) (lf 11812388886) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040943791) (lf 10939269150)) (node (node (lf 128104984289417) (lf 117653516222528) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 15570763880) (lf 130305886871693) (lf 130305886871693)) (lf 25233883240) (lf 963870386754863158))) (node (node (node (lf 4765048839) (lf 100059853537296) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 138001998348358) (lf 29140480991253) (lf 29140480991253)) (lf 8929278100447367282850) (lf 3424567)) (node (node (lf 1204243) (lf 918844280247222302) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 792711609138135052) (lf 4362575917) (lf 4362575917)) (lf 9224444023324234301610) (lf 3449251)) (node (node (lf 125905692598437) (lf 918829986595995694) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 12349374500) (lf 15503777927) (lf 15503777927)) (lf 16175194289) (lf 138549404860446)) (node (node (lf 15772016811) (lf 9298239989218691383372) (lf 15772016811) (lf 15772016811)) (node (lf 44535388905489) (lf 134155988795496) (lf 44535388905489) (lf 44535388905489)) (lf 2072817) (lf 918844280247222339))) (node (node (node (lf 4899086345) (lf 1080973869248479248) (lf 4899086345) (lf 4899086345)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3211591)) (node (node (lf 12147925125) (lf 9297942731852075089960) (lf 12147925125) (lf 12147925125)) (node (lf 4228309039) (lf 101164465651724) (lf 4228309039) (lf 4228309039)) (lf 139104127639757) (lf 3506559)) (node (node (lf 127005338443943) (lf 918833285130879028) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532526851584983048) (lf 12349472848) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 2007157) (lf 783720904101576748)) (node (node (lf 6936768500368374268044) (lf 1130533257969762312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12544308438262509879316) (lf 3326217) (lf 1080981565829988419)))) (node (node (node (node (lf 1335443) (lf 92364614205456) (lf 1335443) (lf 1335443)) (node (lf 131404458746023) (lf 1130537656821645332) (lf 131404458746023) (lf 131404458746023)) (lf 778323) (lf 3490079)) (node (node (lf 9887797105876965343236) (lf 918828887084204062) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076626847213796245654) (lf 630578719991365640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040911047) (lf 3391835)) (node (node (lf 18790645768) (lf 7379481350381815316524) (lf 18790645768) (lf 18790645768)) (node (lf 1663171) (lf 127552879132686) (lf 1663171) (lf 1663171)) (lf 62129856929839) (lf 117658683621392)) (node (node (lf 128104447402149) (lf 8855355989767643299894) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 16510222454) (lf 59928820162635) (lf 59928820162635)) (lf 7986896951) (lf 98966985769012))) (node (node (node (lf 11074117765) (lf 918829986595848208) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 16845832368) (lf 1466419) (lf 1466419)) (lf 876645) (lf 3375405)) (node (node (lf 9961448974183116652550) (lf 100059853537310) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548467) (lf 101164197216264) (lf 1548467) (lf 1548467)) (lf 128108608430249) (lf 3375473)) (node (node (lf 1368227) (lf 8855337969871575646252) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 135249997512726) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856946281) (lf 109964249595934)) (node (node (lf 8560081976655523119240) (lf 1135024762163740736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129756131049612) (lf 108864805060676) (lf 129756131049612) (lf 129756131049612)) (lf 2072701) (lf 109964249595968))) (node (node (node (lf 13355786375) (lf 963870381587218448) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764670996) (lf 138004548485228) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 7047258181) (lf 3375425)) (node (node (lf 12013707411) (lf 1135017065582231582) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 828752500785184780) (lf 8389107757) (lf 8389107757)) (lf 68726792478797) (lf 3375485)) (node (node (lf 6641602578041397330052) (lf 7527172397661583638574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 11006509092) (lf 57729259987013) (lf 57729259987013)) (lf 16175145137) (lf 900812289282998307)) (node (node (lf 11068532865973856059428) (lf 1130480481410842632) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12396716465226405969936) (lf 3195139) (lf 1135017065582231619))) (node (node (node (lf 92368171745412) (lf 1080976068271767568) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424633159703) (lf 2056272) (lf 65424633159703) (lf 65424633159703)) (lf 16443547813) (lf 3375433)) (node (node (lf 2080563207) (lf 92364614402088) (lf 2080563207) (lf 2080563207)) (node (lf 516143) (lf 107761535320076) (lf 516143) (lf 516143)) (lf 132507057823917) (lf 10938990608)) (node (node (lf 127005875364007) (lf 7527172400960118521908) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 134152768061556) (lf 110514274869385) (lf 110514274869385)) (lf 8389566517) (lf 900814488306286627)) (node (node (lf 8707709974640019669132) (lf 138000521592844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426780905495) (lf 3162383) (lf 92361661333520))))))
set_option maxRecDepth 524288 in
private def p19797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a94345465d8d4a1a0a2f1c65d0bc5179635185e48cf71a8c33d408d8d8e0232344c6c70d111a0636386808c731b1c31c46058d8e1812329c6d70ca518de36b86368ad31b8c2b445f98dc617e215dc6e305751a1e37186868c7b1bbc31e465b8d9e1a320e6c6dd039917ee36e85fa8bb71b6c2ed45698d9a15a2220c6af0881193635684408c971aac22044278d42109a31ec69d084d17e634f84268577196c15d42458c9609122f1c64d0489073631e81cc811b17e404640058bc600122edc5db000917962f2800498c7016c652446780ae321a150c31d05410536233814c9883015c63145e1863617822bac31b1881135e2dd8574830304fc0c04167827a059a0b2c13d02c9058609e816082c704f40b1433986360ce219fc31b067d0fb62de84d686b30c741ac42538286094a190c32107d9057e09e815e8b9716e42e5433b86360cea19bc31b066d01a62518068987f019c61f4c2f863630ba663c00b022517fe2ff866c8403069449441fb83f60b041004cc58a6a1582041c03d06fe020a661c4d30a1d2ff611d8bfd04791b8618186e0998300f403f4cbf80ba069435a46338cba18ca65ec395077d32ee14482d08123031411b8c69047602442ae81fe997306cc03f4cb787220efa65ac059010132ce24e85a698bb317425d4c81990212ea658c429082d32be1c883ca830704fc0c181810512083a35ac13f0d691a46371869086630c4c198416f826e05ba21fc43f097524a609f8928992303040104929852224a235ac4a5192117de2fb86b5097501a618e8069081a0d622ffc6db0bfd1aee36786ba8cb31bbc32c82ba992712646494cad85c209d221ec43d068532ae09f8928995300e4040433d86360cf2653c03900fd325624b84c68cdf19bc36e80571929329601b807e994700dc040460d8db61832650c429081d327e1c883ce993b133c278428b85160b42642cc850cf5324e2398c92993717242ec46a98dba1aa42204c99827e060a14ac29505550df624c837d192f11cc2644c958cee318a649c37d098932461498182991f0c4c0158330991b11bc2ac84c4991715642634c7f98fe143a644c1d705a1321e09b849302dd30fe24d8c3e83e306cc04241e783e2079c1684c858d4618c2641c4510a75320662786b098ff11442c44c57863a0dfc62b4bf586362fd2150c4a300be0d6214fc29f058a0a8263ec03b00be020a301c6cf0c0531ee0058007022131e6003811298470d24207492980d6308a2c8c2d905aa0b5c4944117806e01fc00880ae822b045c00981148b1b0e441e645198b22111c2c645158a32111428a4c77886a02741da84ef03c61b9c321c6c70c8531d61e883cb01260312639c1c9041931c6181829898df110c636c4450a752fc65f8820c8d6b197435a414d826a00b40ed814c98d7037407c4c69811e03122d6c08f015d16ae2d5844d0b59195e36b865698cf0c6c223833e8ceb0c6c240833e83a305040e88020809b013433a4c65802a115a631c49306870c541a14c61862a015c1a24c5f848e0b4242ac13f0942115a2f9c62d0be5213e62f88550afa213a62fc57f0b02221a62ec62d0d6119d618a834300f219d436d85f28ddb1bb4377868e98b70dbc1b189ee98b30fcc37286938dae1a4a62bc03d0679315624a84c698a70bc41844c518dca1b562d985e98bd21b522e1c2d90b850cbe189832e989f1b6c33a4c4d826a0532625c05b0101312616e85c2988b16ec62248238972208a623c31308be0da41974c458ada10ba621c1cf0122031217cc12105f204040974c3785e230da1dac2df09de171a1d7c3af083a0ed25f6c43509ca2fb20d6c4050d32186a04fc3a5013d021e09e803b08fe09a40d68164810b021c00380848bc3011419c45df800a17842ef46138dae184a620c473066d30fe09f8291034e060a61ec461029930ee12782d09873091c14d4c35986a031261bc2d9061930d600c811298670c6c09e8047004130c6204842e985f1204023833a8ce71a8c3394c2d8222006406246258dba189212ac255055118ae06f82d08bcf179c315420f8426083c1684c2b87220ef2614c51b0451061609f818481c7038c08846bd81ba04422fec6cf0bf9182e35e860a8d6f1b3c35b4c278ad61622612c6dd0cdd308e253818298431adc36786708c831b8c320469b8d4a1a6a34cc5e90d3118a633986a30c51307e33786dd0d6530762bf82dd0b89306e36285489833194c36b86e4982f073c11244cd892e1312265c4cb0886133260ac49d0b511b1637686ef0d7d17ae2f586c498272f8c36f4c1185460b2c1164c0f8282050c1684c0d839e07f232ac5b905d214342e545f18be219541414c0b8bd61814068460797ee0c222f6c5ed0c0d30260a982e103ed301e16c82d71281301633086518dc61942601c31f064210ba600c3e307ed2ffe1f184048dc3091c5fe46118dc21b8c3084bfd839e0b841684bfb81d6046a5fcc57f0612170c5fbcbeb0cc12fd623e833c97e7188c316c6db0c591a9e188830e8cd30c242f7c5ef0cd117762ee86a708812fc62e986f50c931b1c32446478dde191a5f7c0dd00412fb62a485c70d822fae37186e097d30484179830d02622f9e32f86178dde185a5f2c6f70c3f1a9430f4be38dde1bb25f0c2e103f12f7e18683118dda1bbc32f430f86220abc1874bdd87260eea5edc2ef061d) (ReplayFast.packedGroup 6 0x112c28b8560884b0b5c67b439d884a0e741fa422b86aa0f4a113c22b058e089a68ac3210ade0a7a689c5d119023352184c30906230c442e84d118afe16044e54d0f83921a8a686c3e901d1342e65583d08d271a4c3724d098a4a341e180843b0ba5341616d814704bd340e1cc80949a0311ec0b14c83889a320a67fc4350b8d33f62d98c810ba130a60588c2884b70ae412d4cfb8a4a173a67cc0eb07ed33de0e481e2876b10d41da4cf5856a0972679c35707a11a4e34983f699e3179432644f589fe13d422b4cdb886e336a677c2f50ba1333e16e85830b89101634d84048d83306c2a48421199e1b02376c3e30b320fdc37685d099db054c1374ceb8a4a174a674c4790679339e30385c499cb164c07d829e982310ec6084bef886616cc5f785c499c70c24670cbf70b8d337e21483be98330b7460c85c499bb195c30d4b6d83122db266dc5990ba1336625a854c99af054c1384cd58b0216ca669c063004133462cd8c110afa321260dcc1b0ba5333e34383b099970c042e88cc197ca04c260ccc1904b932ee16381f8990f10cc2be85c4990b16cc640c5e90de5311e2d085d0850704141414c1185f6166c2e84bef8bd21b9234dc69b0ded1ba634186e896cb17a42db4b638086057a5b0c0fb0b260a725aec17304452d6e23a816096ab181430e4b4b860632ec1164b4988ea00ec0b14b4780c22fba234c3f108d1035e03180d6968b196431f81e284ab09540a741af808606ba59ac19f02c91a9624080470d4909b6021847f04da0592599c04106712cc623e833e965f1204023833c804b009424280cd0a8617de2fb8078868712141a14b2d808a2fd2590c3c5085d06be0d78475161f099c0b2448d88da0cba026c48d004a0334026439387260fb2586c0410d9d060e03581828be7123c02580cb041201e42f9816c9617129c0c04ae1865e307c25d4adf88fe059256ec24706060a724b1c2e1181921d623a81628d5f11b4626862906611a9664c818102ca1b840b1467d8902059233bc2c703f917fe24081628bf707b40b145db8702021221fc03b00fd06a602c8cc0834714142b040d784421aba05fcc850c5d027e1f5857101d1014e587809f00ba2d7c0d181a9194a2b7404f81a303520174652849b0302080c21f838306b62d7c06b805316b62b8404483a5005e02fa0d1c1a3013e01740d280d7068210fc03f803d0709068e0d18b4c87730ee419f41a381ae0d0404f805d03461b1c1e8455b83ae115a1efc429079d035e5a7809f00ba068c5af80d701920f7a06bc09f087e035c5af43df994a2b8206bc96301ae2d741c08b6081af01741ad8b4f03461b1c6528b6515c2150c31783a507bd027e04f8b4e817b1254237854f098d027e5878b49087e02f41c183810d4a0d6c5af8b5d16b6310433b85fb013e2b8401b8ca5002217fc06b81251641035e6128033065e11945b1855b03e608f205ec6a5017a2d2421f835b188219f4319849300a62d5c155827702e2082413b8171040621d45b240bd96be10fc352835b017a2d2c5a3805f06fe176a05ecb5f087e1a9406b8b6112c62cc45ae805f194a2b8406480bc81af318c06b4add81922b8256dc05f00fd1ab61d18c4687bf1ab41ef40d79692258c02d8051026e2d8406b8ae092c72d741bf8b5a813f032404f443d87220eea04fc089005e027a05ec051017a03f421e48758aae08ea21ec31300a204dc21e40bd811202f4317485980b601fa377c30d0622174a2edcca515b603245a28adb190e304206bc313011218bc017866d0bb6035c08946dd8ade32ca352c6a5169d0d0e1a1854319011a960d98b568bff0e6c1d180af03e62d8a21ec089005e17fa05fc43d017d10fe042843f034a068c5a6462f805e1b7221fc43f169d11a62348330887f332c21f8b0b087e07c4586443f810a2d3c21f8c4b10b206cc3528b5f0c5e21d401b8081002218bc4b1818711b604145aa86ef1685258e08180bb12c608bc2c680ae90b306cc597443f887e0212300c601017d10fe02f8359090630b43528c4b16be061c21f8add00be30b41ac8483030e10fc150829f1946216443ac0c915bd216643a810510b12b760d9805f010200dc56e862f90ea040c405443f96662cb459a80510412150c0b6862f0c5a1aec358843f0a55333615e82a28d9b00f419dc47306751a965af86a50d9a2d3c665c1b701091a963528cc9807a331e02f80808bff17fc36e4c11805e1b741ee86ad8cb619c2352c6ad00be1a945ad836916c10e561ca80948cf30c0c608460385960a8a21ec6010c06309433c843d065d2b760648adc8bff176c33640bd8bfe02f2643cadb074a2d12625c05b198e312a642cc1f186931de61a845f00661acc612833098cf185c0974c3d87320f3a61ac45f097530b624f83588ddf3104371cc8508cd1b761d28c468db711e419d46d788520f32367c47306791b365ae836316c11b1e10b86af89420602356cb5d06ba2d6a355c4a706b11a9624c8358830706840c146a385be31da350c00b18cd19d602386748d3f0184616469d80c230d234ac05919711a362d78bb68cd704d461e412d824204b2098c1210261052e09a814a82a304d40a8414f826a053a097c121025d05c609b8170868b0c541a2416d826e05b20b5c13702d50d1e18a83468c4319ac31046158cd61852304c66b0c111a2e35286948d07)) (q (ReplayFast.packedGroup 6 0x385270bc3491b653856075812a9c27146c05882269a17342c1134e1183aa340a707c141027e0892692cc911a4933762f5854696fb2df45a681db15d50a0666e82809983341c180843b1981383623d8510991316f46444e0b8a6e14e422b4ddb96da089a692c2271a4a05f4010427b85f610ec667827b025d359e2dd8d6695df128464c4aa39bb62a8c06380cb15dd2d965b286629c1315e42ee4d1b85c6346a703cca7194a04aa141c59d050505661f4842e81ef0b8c07b81589c0b03ac08f46c1813a13a421886c09c07186c309811a980315dc0758c00880b10dc2d08c4707c604142024b6188760c0430b8be316c13806137847f04e537fe2c984169bfb0e5c28b4dfb85be321a280c5010b9537e666d86f70c3e352213cc2ff0c8e09e22f3c2f50619052e2f3814a9bef01840884df580ea047a6f9c05900fd37c617f8525041937be1ed80d49bdb10642e94deb894616a25b6c4a50b512d4617f86171ac92d0620f869107ed06b61f1843903592ade0e7822f03f11b061ec82ff0a4a1b020e0c4ab03812a965528b5116da2ada552caa5031a063c5a046cb80ea0652304c6090d9615326e5c05f07a133ee02c805d04452aa62cd85b285ef0bdc67d4aa5954a062c554415b85c2056c6e54de9894214ea6cdc59301f6366a6f3c4330b81379628d8d069bc716646654de186960f426bac4f51aea115a6efc3911bad3666180843b1b32341a6e4c3011b912c4e123829895af0f641d84aa395462b5c0668b129bbb15541e84ddb95462a740648ab29bb3016c0884dd786920f2a6eac05900fe374e00480c49ba30f6c259854a821310e41808c47021236626e7c2fd1b89373617f8cda9b9700dc0fb4dc9839e088c60b80b10a36371e5f28d369b8b14946b28be597ca341a6e1cc7b10b1347627f8d1c9b8302a40fb4dbf815a36ba6dec59301f60a8a6ddcad10abe2ad26dcc43b05f136de0568cb69b6b318c2084db38dae1042177c2ef060d36c616c85c49b43146c6d04cfb8b3633ea2eac5930a3617526d7c153046a07ea6d6c4d903c536ae28281fa884b109416b86411b2d36a61a5838699e714e40108c9119e5369e23d82749b4b075c6ba4d6b9ad610426d1c349070d16c62bb85b082b305641374da18162327a6cfc34907a136761a8841484530b1416582289b37333c6cccbe5025d2d866678b61025d365e330830c9ae7050c6b94c299a0e30a469b4d9587562e926b2c43b1ac909e613c820a9b2735b40694d91815a04aa605cc0b0c39363e17e81309b1b2fac2e34c91818632425f7c57d17dd346e07b8d1a9b1731a400385ac9b1307fc2ae81f69b0f16241394c21984213c26c2c0f501ee0082096cbe70259360e5f381309b030fc463b4d7f864210ba6bec2cb0582156a6bdc2cb058209c26bcc24b09ad35de02181629aeb0e5c1f64d7384920082211c05d084535c669c82749adf15dc13a4d6d8bda199a6b5c429079535a6020838c8ab7303c2ad82d09acf092c1684d65817604c2697c31f1a5d358e69982f89ac315bc22b4d5f845e0aaa130c26105a10e4e0e983929abb0bcc098466985ce02b40fe42b785b20ed435186eb056e19a22fdc03f0bf5334e1708153046a334c13a4d5b8bde0c3a6acc429077533fe2728cfe9aaf07ec0ff81cf0475354610686470cbd14b6296853108ad34d60a981c49a3b0b84118815d039e07e2299c349082914be297853308ad00961b7802486870d8c1a14ceb8aba326a20ec4891a690e7620e839c8307129c0c140bf86d202fa66bc47d1a391abe17f8cea8bc70b8466b4245806a1aba091c13b04890236091808c839b04ec2f1413982720732667c43b1aa1311e17d8c46891b00d4246416188fe058263fc433199d11a60198468966b11d459a4bf985b22fe25ddcbbd0b5e2eea0b3c47b02cd2d2623e8c7e8bff011c2ff41b183622d22366c3830d991aae03586aa9aab16e417585cb0a0e13dc21783e708ad096e180861717c610ec6a8812f0b2603ec20941dd84b607726a9c6eb0bde30da6a8c3010ba131c60b98c70988f10dc6234d4f886e0bd42cc8311061d353616b83069a3b347419b4d4b8946101c1ac442380b2089a114c249045106b60d6812e84f32f8c2e985cf084609e432c4b5582622d540694d498872040c0974b5d86062d72669c2cb057e054c0fc4229844a08a40478cd29a8f0b646434d4587b20342143c287079d350e0228ce8850f31a403283ca82cf00fc0fa8166850b0a1c15a828498ff011419f4c5d88ee31fa1a1c057068505b662e816c9a8301641e64c65802e31921dcc47900820ee269fc45f065d34e601f8d389a7b126c2634d3b808e340269cc47b03ea058a680c1ef1a012fce5f98c4c9a6f10ec0984d3588b6063425d4d3397ce0c2a585c06b161534c63218664982310ec6088be505f101361b2804c9a5f0c741e54d2d833e131a665c43b1995322e22885168cf71544288463188de322a225c44b0a2d179e2f38440868f18c433d83469a570bcc18546a5894e01ac352416184d20582694c4f309fa115a693c6570cc534960ea82288b0f16142c384569a4701d406a4d21889a110c2c74d1f82562cb41e04d1d88fa2cb419e8d1b815604aa0f2c429082507860f282b303c1345e1198d169a332f8c30b83011a0e04c428d80b107a532c665883d29a2f05cc1134cf78886) (q (ReplayFast.packedGroup 6 0x7b408b49e3835e316c02689e3150606ac1368a870b72287e1d58a1d922615f44864a01805e3ada4f1c1ab0086160e6808a44835f01340d783a3074a278c2c149fd88ea06ac4fe8a0893c7010c0d5847513c634e44fec5fb1495278e0d58a091a0227fa2c1c3a50746160c50081ab1a72297a2c1c1ab04da0d044f685b914ba099c23d8a9713c623e20d7c04d18b60d044f681ab120a24342c181af13c737a41c4458398b606ac2dc89130afa160a47dc42d1a8201fa2c1c04d035609b4530427386823a5a026cc5b03562864139804d121a06ac2dc89131ba615f450f427383560e8c1d28a1b1a7227f2026cc5b1432160c2dd85b90b1228641a089ed035616f42dd82c30b720b3409e8a1f04e623e40b2800f007600fc22b89e3071227f402684951439160e0d582c30b720b3423d847f1c02286c50f83a3121a244c2c188fa9883313c2de85bb0ec2115c2528c41146123e648589070b0623e26f4c03b04ce394a587c59f0d5129ce2de82171bd129760218b0e93db0d6c7578ec5185e29744f6836506c229924f6c9f106ba27b252eceaf06b63b146178a5d13de298c1b58a729d8b0d6c5978c5b835610b41de8d3907750d9e62d89f106ce29ca757c35b0356021271bca7514d20d745404d3b9b02292263ec1ab085a34ec75783be94bb29741ad8b2f14cd29562d78a551ba629ba278c4cf0a7e13c252eca5d06d20db41ad81ab18fa27c20b8c1370ac609fc220863302e129760d58d8114ba27d41ad8c7c9b0304f423a8e3694bb0dac5404a1594ba29545308a150a8a3602761c02b0d5935d62de85bb063a35d2760c543149937ae2dd8dea9c1b117c1b68c8e94a716bc52941ab94b606ac5234dd38b7616e41348dd28aa7154c7064ebf8b76169c2d483fd04ee1b8c6304e378b7a16ec18e8e369d7b00fc0f685ac9d7711fc75cc5bb0b72162275bc3ab065d38362de85b903de383275aceb506c60da45314eb594e60d7c5324eb3949a150c52244818b7a16ec09e831b0902115a0b6c48902d93ac60808e0305f10546018846b02a12b7e1348ade9d5f07b42ff4c6189263182756c03502a10c4617a84370622179a715c077102d092e715830e8453092c705822899c30b642738ce11a99391e1808cda8d2731fc2c186929c2303047084da584a2391a29bc5371b49077616d81dc9a3310ec68c46ed886e1bb2755c0610189344e17a8d129ae70b8c6c28d7304e93aa66fc88909d4f2b241b48ad09d4b09c4596826e9d470b7c2e24d8d85b23632750c2f31a913a7e1da882c9b1f02ec6c74e8f885a0f3a6bac4a708ad074e22b81d31ae93a367468ac91d1e2b4274ec59b13213a6e22183589d330b942e540198032002c0574e91827a3a4274bc42d07953a561b68bc09d1b3a345e1836117953a4e5678b3d02322ca2748c14103f13a3e1af8acc9d1b0d9c1b68bbe8bcf0b642f34d3f986a307c69f4e8b95561582744c2d905ae2292743c2f519cd1a2e34586669aff0b942c385ca96d72d3c5b58189156909261248d7e9917111c6454d7f859a092c6bf4e8585c635cc1398271027a3612741c2fd11e9112e221844a9b2b002400380c49b0711e42b04b739b2a2eca5accbc9179e0d9c5674b4399420f2a555c479066d098e1798d8284c3098c1304aa796b22a9c0c5818f15552a9e553818d16852d665ac8b7303122b0a740c47d0b1139fe5b38aad031a2dea73ec359089a0c82203c407164139ee16b82d90f0939e622684430b1139de2828db699cf0b6467346079a8e0b643034e7597d60ed25cccb9915e2076c5a7456b84e615ac6c34e73966e2ad408c8b228dab0c3c36a86629ce312ac2da4e6f85ae0b6441c4d939b260c3a6c3ce011b0d247648e82df12b939b617a8bdf19b5337666e86f498db315424a8c6c9cd7304c2e34dd388fe162a00ec523003a115a6e0c0591ba602020aac1551b81358600c8013018931966018d61085d0076632801d018939a60a1801f002a044c1514c81990216d26c8c2e71b21399e03380e29acb0bfc6b24b6186062d82729ce53194d399616a825c8923010c0fb448f891e12442e7406d86aa01b2731c2d50619398616c85c69cbf01042d64e5d87ce10ba72dc0f104b939661eb80d49caf10d460e4e558a0a19a2729c01301f137e61808df89b3702a40954c7197d633fa14dc30302e60c0421d8c711b360a6a693c2ef1a4e0a12728c2e905a1393e072842e9c9b07dc26985b388f6143a291c01b002a0312256c523095a152a2cec59d0b6538761808e1c9c9708bc0b983031b91392611781730606305a377c2f50ddd391e1f584d69c8b16ec12882d09853185c5f18c289833160c21980f11831390e16a85e69c830d241c54e3f8b3216ca306c2dd19fd15ee2bd86a8821718340854e3d812e3622715ce2b0cbd38e630b8be31a6e341c0588e38838301bc0a281c09c770e4410b83ce9c73146c1164e378932115a71ac58107ed34862b58d210b5138ce0b986789c63086c11c4e2988f638a2717c03f1c5b11d40b24e2b8c2e34da714c03b02c92d8630b8be316c20b2c614c3011851389e2c98cee8cfb011c33e4e258016004c03f4adf807e2b7a0efc2d703bd031e58e8b03018e2b3a711c011000e02ba710c43b060204ba69bc3011a6d387e25e834b071138761858be71b71386e29a8c9e9c330d3c1c54e15812e) (ReplayFast.packedGroup 6 0x271c3ea89050cda063452b8a331ba6127453d8a79099e1214704404d807600bc531802b14fe316c4f681ab027a11d40438a7708ca0e8c19786710d6e01340ec826914f2086c29e8c5484d3150464e404d805e298c53f808714ee0e8c01d802b13da1194197866d08ea0c4c0d585bd0b7604f45ad8875001e115c0268a7b04d2295a10dc5bd0b76125422b85550fd5021e62d8d40807700bc0d5808713de00ec47d41af82c62902043c1ab010e27ca0b0c6c7017f085474740a18356021e01d8ada809b120c24a8497093629e453e8a33099e158c09b85dc80671074517402f98b602fc0178a05148a0d042168582805f316c0198a67017e06bc5408341010e01340178a83090e0c544f681ab01422d8c1338a588143117c500867307562a1c2dc8a1907e2250c3f089d109c215e4326404d82c62912017c1d914ce02fc0d78a8108be27b4541802f150a133c29f804d140a0eac6108a00809b02fc026408980ba01fa017c0bf005e2814026c1ed148900be05f8a8303b2299c0d78a8108be00cc1a089ed03560b3c21682c3012e00bc1d58a0103fa19c424e85fd146a06344f88a59009a283c04480a0810f117c4f681ab085a11fc52281630bf62a0c50283ab140219c435b816103b213c4542849d146a063404341618356058452c408793e2021c52c41af86823a5c05f83410aaa16f424a842d0a760f3410d8a44817f299c62d8341035616f421685bb027a09cc05f8475092a115c0078875035e155429d83cd01ae086c52582c9074637243a241af8b7a16e42a7850e817f299c0d581af07460e9405f8a8d1a72281a05fc66f04e6299c0d783a3074a155c62d8341085a136c5468a090b0602fa0d7c27314ce316c2d986951492136c546846513da29cc51c81af1d7a154c50346958b66316c1a089ed03561a544e28389007637cc0d7469584e616cc3378a7318b6136c0198341085a151451d818d13ee297c02683cc8cdf02fc13945b384e6155c52482730aae02fe1a0842d079a06ac06b8a2f006606ac0c680be8b0700fc0f685ad0799154e3378a00817f02fc4f544db8b7a16e42d941af868210b41e641638b7a16e423d81ef0a2d02fe02c843e809b00ec34a40338066058c50b804d024a280a026c033009a29a40d58163142e010c5328c5b068229046808a6b074e151448885571d2d01360198c5b0b7a16e423a804d14d602fc28741638066316c2de85b902c629ac23d850f0aa209ca0b1c03314ca316c4f681ab0b7a16ec2dc813d09b20134534848708b6151425d86b102c61d844858905121213bc1d388f3140607b42b084db1882215453881af1461136e4f681ab0b7211fc0ae88f914dd058e019804d14d2121c4f68a6506820e240b1844308fe136c53885531d7e28c22a9c0eb197e285226dc033009a29a422d848713da29942a284bb0d620d040d5842d035e09cc518849d81ae0f320b1c04d006629a40b18a5514e106be627862d08ce1684630416380660134534845b14ca16f42dd813d02c6115c252849d14620d0c5364163809a00cc534845b090e27b4532854509761ac462d8315035616ec2dc87750df61d9426f85dd0af21624537404d8066316c0d585bd0b7616e409e8475017e0134538849708ae1dd43b284e50ee1045e24a8e96809b06ac019847514ca316c1a0804d074e280c2fd8a40817f0d042aa8e96809b164c215840f0b0500ce62d831513da06ac2de85bb0b7204f40268033017e119408b847502c60e8c48289130eca1d8c19784570cda120c24a8497097a24442a084db153616542ee4163822e11d405f804d18b627b40d5813d1d7216f42dd85b9150e29841f88a1d122e1dac2728457097a245208bc0bf009a00cc62d89ed035616e408b847f02c6121c0d78a8707e2245c48684e518ed06be3568c1f035d058e5408a9107460fc44864117817e1194026803318b60c544f681ab0b7a16ec2dc813d022e058c54083a312261d943b1832f1222136c22b866d0a82120c3168a8f0bba215424e8a391526167c2334163822e02fc62d81ab02c60e8c2a2891082c7121c05f8465009a00cc62d831513da06ac2de85bb0b7204f452285fb0aa6281429f83ab14022a1448987650ec619b426d84570bba12742ca8a88822f02fc232804d006627b42dd85b90a7a058c24384bb18ee1acc1f88c250d5a045a0b1c53d017e1194026803318b60d044f681ab0b7604f454083a3120a1d9419783890ce200ec35b816303b232742968a8e8aa7119424384bb0d6630943568a01140902fe0268c5b13da16f42dd85b9017e2a0c23d850f0a7a1564540848718ee0fc408bc589150d02fe0268c5b13da06ac75d80bf0aa6045c1f889070ed6278c4fe8a8c93c706ac2de85bb0b7204f469c847b140e115c25e850e8aa703ac1618097025502fe62d8ebb009a06ac24389e3074a02fc486854307e2294454c8553152d278e0268c5b1d76121c4f681ab022e0fc44868c7707b2207a2c1c599121d06be24385451869045e0d58a971a72282a026c1ab009a010c62d834113da06bc08b89e3140a287c1c489050756160c5414a1f835609b454385b91a82287c5414d4188ea16f42dc85590a1d278e0d58d391506278c5224a618b72241c2be890a93c7316c1a089ed035616e42fd81ed08ea0e24485890509de23ca08bc1af18b606ac52289e3140a)))) (q (q (ReplayFast.packedGroup 6 0x4ba2fac50d0cd117ce21985f88b670bcc6998d8e8b07197c73141899192160c0c489a08b0723242c1865f0b0f185c5f1825b1a6e341c21480b10a360f3a2c1c30f133115ee12d865e8af336cc1e880fb0ae3146c6cc455b8b021bb22a9c2d919c515162868db68a830d24208452f839e028c0608d028a5b35b406a44f585e606b6701812e8313040c1fe811507fa16ac2cc8b3e8097040c0d64029805206240258bf302dd13c624b857100a9134e36b8c22893f134c24f805489770b64695448988761202242c33501560ef2240c3010c2e2f8c69b8da10ba511f65fb811688bb01041dc833f08fa172a007c00f168d08a6007822888af003c742441d801e35ca0e9c00f03a50d9e0078d7e8687003c6c2427d801e349212ac00f1c150826007852c83a3003c64841a1801e33ca0ccc00f0ab506360078d7c82db003c27a416b801e35520a7c00f0a5d05360078d28826f003c2c340bf801e074202ac00f08ad00860078020808f066435240358f16353c3cb402d807a0ce2000c00114b5000e040803902550006017845d0002118422d81a1144633ac5134001800200d405f845d008e00b451b8277005e015400186b30d621894627814d026e28b20a6c02f1bd616ac1fe8c61144a04de0148254800712242dc80030975015601a845d0002011c2cd802c808f00bc0c6818f144100b6000845d017e00d41b3802f0b7200b45148a3d0912012c0b7862d0bb21ac429e8046805b000422e80bf005e16e42428055009605bc016862d14462d7c3588543083a17642ae8a2680ab00d451b402d890a05bc31686b10b72011c001c53d0bb10006278845d017e00d41b3802f13d627c44f489f913ce2774244854308c2062c02383430d661ac44f786250c5a08244f08065005a025c0b6800100aa053c33589e500d227ec001814d02d5000e16d8003026e09f41208b0f09a2133c5a2416d805e279c0c58489008e1acc312802d00ca11840b6814d840631a2016c02f13ce16f421685b913be00b40a6866b13ee07642ae84810a2113c622e80bf006a0d9c27881f1005e28bc5228a23149a2834760846103160826104805102d913c60f88059005e28bc5228a2309123b040c5804701021acc01e8037184a290431789fe88bb13c454540bf89e22a2c52381f1017d0d9e52385b90aae17620d0c02f08c2117451540bf93e60dbc53f4035806a291c2ab8a72806b13c401a80bf1d66292201ac4f1006a02fe05f8e96826b39d433040359d2e00bc5118135149a29242428461148a068409f85b91aea0d9c0c381a5008e27ac3598625006a00a40a78a4108fa11e45288a4b0ac2133c4e687db0af500d60178a23008e1acc31284610b7200d457083a31496053c23b8d1114a10d9e03586ab085624a435a841283430d9c2a080bf149229141b48a40817f068405f45419d6a38da1b3ca47034202fc2a08367150227d41b28a74817f02fc5854541807a017465c44f189e2132c2af8a4689e306d452344db80be328a24ec4430b4d121e61b8be71ac90b0616582c104dd120628a8479077911fe0a381e088d3002c63c446588ca11a458183a315fd11a61d383ab178111965e88b07074a2f1222fc13508da00d4678442585ea35321eec07501a50cbe1808d48863f01d45aa431b86362d32134c2cf04d10c7621983e301e21a4a18dcb6703162dea177ce6b1a0d0a4e17a842484e70bcc6a64269805e07e210dc2d919fd06be6388660835703c47584163823e184c331830a82c33a840818e0282bf0bac095411785b20bba007c117001e155469741178bb216e4601400f863a0c6c1c2800f0f7e003c18e831f1a5e0f3428d80b10e7e0bcc6e3404d9826351a00bc04d1715003e007835b002e020418e831b022e2b24566835d159d045e18e831b022e0d941b58bbe822f0c7418d8bc106c22f22050c24705c233b2043c23112c501e601b8d68809b2e7c1ff8b36808f118425d403b807a2fd2019c6a5005f00cc01d89eb014200bc0d5804711f500ce037802f0902013401d8d3b022e0e2c019403b807600ba026c06f005e1204255803306960e2a01dcc7d0ce900ce597802f835600bc0198b0b00d605840178d81149204f401780331aea11fc0d58cab14a228fc1498a52806701e45208a7f009a27b401d802f1b0201e452485451d863094359803280f301340178d81007629fc4f6807914d200ac23283a3065e19c432d83dd005e360401d8a7f18b6032c0668a111d7a281a03cca6714fe01342a2803b13da3b0c61286b3083a28da026c02f1b020c7401d8a7f18b627b40d585bd0b7604f4026808714d62a3401583a5141200fc0b18a95093e115c23f8a97035e28ec0c6804b14963af40f68a1302be032c03c85f5184a11a450d826714bd06be043802f02c62a540d5806b0d8e292a0b1c0871496021c0178163147606ac585851b017d058e0438a7f009a29ac1d28a09005e3604546803b0056316c4f6818d0be6284c75e8a4a810f013453f8c5b035634e40b18087074a27fa043cc5b035d013601d806f005e36041c6802f1b0200ec62d89ed035610b4482804d02c62a340c68a3b161601ac3638215079d01360178d81007604f45248a4b031a11ec6ba8a2e805f316c017804d14ee058c521404d805e298c0268a7508be29fc01d806f07120c4c62d89ed035610b42dc83a31d86) (ReplayFast.packedGroup 6 0x196e1738c0e83ff19c411a81ff05ce1d743c5870f028204f439b80bb1aca187430280751c7a033a0ffc6ad0e1207fc3ce862d0ead07fe3568671046a0bd4384800d002a1dd403f8777086a3a1c2a9857709b207fc092865b0cd60ab43b847778e82121c3c84775815a14140ff4771827e04f438fc55f154d1c2635687090e4e30dc32f8be30c2e114c227844908aa007437f8e211a0e040c28d871f0ed70f7c12d46718d5a19c439387050e1e1bfc3848c370cbe19845f583b509121c52338c2390d5a003400d85570ed619c405784550892114c227801d193d1dae3be876b0f0919c611c855d0aae1ab422a844908a6113c00e86710f161e7415b8c9f0f2119c63b887d10eae39ec33847719a1e1dc46878487196e1d023b8cc9f0f811dae3bb84870e591d4e5f1861708761d4c097476581f637fa3adc4e5086a0bd42a941ff828204f417381fe8ea7339466746ad803e1ab438786ff0482175c391415782ae2ada3a4c1750186089a3a2c5991902336a39fc5c918b91cee1268d0c8e5f08c4606470d85d6172a144c291051203a2352c2f31a9a1a9467046c7964e0464560427d860609f2023c02f008d13c60a184f0872700e442c42c388da3ab20a8c25902a10636163818c84d30b0c13442cf89f60e4a13ece0f04f9074e10481d2842b085471d41a1889e0682130c02f04c10636167818c8c5f093c26b426d85d6195428680ad1b2209b46ab457b839e3952291c2f31d05144609f8e6884af095c32c403585d200d2281c5b91ca1045e3ab87410e66045c21a8d8d0cc114062808d2a860b0a943ad424198221c34181870903131a9c68441118482399201ac5031d21007e2eb873f0d5a00d4181801f031230443a9401f803e0054181811108aa113c2d482ed061e197c5f183050a2214cc291859b0e65148e18786650d02197c5f186171a0e092c6dc851b01621eb465883db096601dc1bcc34106f114463178df918221eda269c34909a50c16181830f0cbe2f8c00f80150222115422785a905da11240068ccf0b9e18bc399851b0a2208646588349098a020439d84b300ee2b5201ac73f006a15dc18285930da90c1639f86ad061e198c3098305006a0bac224813f08aa050c09e8523053e03ec2c78bfb04dd148e3568453089e14ec291803505d6003400d857b0e9209ac09585c91d22327c057457b8e8a00d635682eb001a007c2e58035047207cc095857b0e9203e22bdc00d003e050c09e827101f100d639f8453089e14ec01a857b0ea61b1c125457b8a4a2e6a01ac52308a6113c29d872f006a0c3c1ef857a8e7f175c35682ed0e6e304439f83030f551d6e60887aa8e930c14152823a8e7f1e2c38787cd1b8a1cda398c0bb04c51c662928d988e17337468346fb828604f4358c2e104dd19ee04b8c2a8cdf1d6c667465b828604f46564625854a1892317ccdb0e9d140632f861717c6089227ac6b1056a3062112cd371c26341a093c12716f20894152870d002a007c37f81110cb508963a2822484cb122432f4225824e1bfc1128127001a007c07c870b0e3216040788b2a844b08940938b79028604f415282e304ea03ac27a870c844b049c38742078392149413c412796f2049c10382250a0203ac132877b0e5a13d6080843b09e90996132826b0cde113c22a862e8cdf114c22487b10e660bcc6a686070cbe1eec2e585d70912144a280c5010b72081c1728c0f05da0894093800d003619bc3bd8d4d0cbe04ac05784890e6519be280820705ca050c09e82750aee08942cd86d48cb7040459b462f8b5214462cd8b9e8a03081c2248455028604f42c482e304e90c1e1c381b907090a3e171812a844b049c3d58c110e6d081e09382a916f1049e5bc8449027e050422a82a5051e1df43cf862f0d5a1f442c5857f024e1e2c11282070282050c09e8a51060e1402103c453089219ea093c6ad05b6114c224813f0282050c09e81c916e22d4c5278a5105a204a4093873f0a022c9462485110aa2095c36f8ba3040e1962317c01500360c0c39b80c50f1602ec58a45018e7e2e82147cb79054a0a3a183c12905a10a3e224801508aa006c14786ad0b22162c28082f3060e197c317866f0cb603143bb869381762c5a317c6ad089211542c585010c5e04a437d8c0e8c5f0bcc31787a90c0e1e92317c2f3027a1acc2bf873f17f114063568141028604f439687310eae15fc1878a510cc20b445f581290e7e3122147c2ed051a0a3c3178d4d0cbe198430b8be3002a006c18180c5001a14043978d4f1a0e1e5c28d8c9f196202bc3c88349013a02043c78077153914065f582d7002a006c18180c5057a003400f8d650e921a4c28080af0ec703e4095450188a6113c2248455193e14ec2c785008e93321c3a447618afe1e8a37dc6fb14a11d6e2cd87ba8e8b112422a858e8e7f2bcc0ed8b528df71bec3d485810fe51bee2bf857d0f491bb62878e908dd71eec3bd82b70f5d1b1e39180bb0f351ad61208c188d6710ec17982d5027e05047318e1d0b66197c3dd879d060638e2358cc7f0dd617bc73146ad8b720bac60746a58cbe106463346958c1603ca349c3030eae1e74338c43b0b6519be3bc857f0f0919ae3ad857f0ee519a671c865e84c7098c187465b827e050471c462f86061cb43bb862d8176092a14cc2bd053118960b98c388bfb0d242c645fb9a66)) (q (ReplayFast.packedGroup 6 0x160418a830a865b2d843a9817304790c66175845d02be01145a4833f08f21c32189c2d508350826078820883ff0d540404119823207fc3de83130f860cb41eb8710862704641b387cf0bae1f4c18983190f8a15f421983f30d1e122439c4367823207fc3de871107b60cb608c871103fe100c3de43158d160c12104c581060904660ff811904121f5c39e826584ca0c3a104c32d0e020cb418983150e960d9c3ac85d70eaa12cc1ed8208865b046419687e506e2046419687e906ce175c3f6432d86e6175c73b871505e60cb43c3437386e20bcc2138545065a1e0a1b8c11903fe0dc41b9871686e30dc422a85450e0e0dde132827286e312cc189831507b60dc21bac26506150dce03b83db06260c545678bc919922f0218bc5e1166604aa08cc2f506ea0ddc3f8875508760c4c2188319062e048431e868f07ea19fc0ff87db062a0fe408c872507ae0dca1bbc37703fe1f6438d83d70e3607fc3ec840386260c545e08bc9199210e21bbc37506ce100c1b383770bae1d621bbc43105ea0c4c18c8315062e048421d863d0bf219fc34786f107e60fd4667837707f1115638d83670e51114e19c8337000e3a6a227c07702c5109e3f883670ff9100e0ff87db0bae1f7a1bbc5af02320dda1bac40305e610ec227843103fe0c4c18a84270fb21c6c03b8dcf16aa1e4c058830f0cbe199430b8be30d0238846dc8d07199e0dd407d87b30a36164c25b8e330ed1113e18b8319080610ec090863d0893197c187443980ee2b3a1b8c3711ab61a12213c3d507b21c4a20ec65d0d91100e0ff873d07aa0c4c18a870100ee12cc187840306e9106e0788162880719743334209979e2f246498bc083ff07fc201875908361c043a181ff04120c542eb875507b2353c3a883491791106e0ff85d704120c541c88d4f0ea20d242fe8dd70a8a38c45c541b3836a06cc1c6440384120bd410481ff0c0e1d2a104c73903ff08241c181ff0e41082621d82090bae0e0c20181ff04c61f2a201c43b060202c405d81ff0f321f2c3fb8c11061e1ee432f86650c2e2f8c31c812f0ba6333c07d851b0b2638cc33c876f07f705a425a86ca87f3048418c8317084e1884097420984120e0c0ff87fa870710ec1808343868602c40988ccb0c3e164c37b8de506920c466508dd6841310ec10441ff862a07fc1884209870604841fd8209086a0c5c18c85f307f10fee17982d91b2d0e0e0908319062e0e0c18086f10c32333c0978d490b2603ec29987ca87f30b64695865f09021f92188c12106320c5c21c85f90d2e0c421c1c5f30f890d9e18983190afa10cc62c8d4686870d242bc41ff83fe1a6c723432d84ca3532188c319062a040c201430587f2106c1fd427f824a124407c426183d2098212ac1451add09060e782bf049a07e4397803f002908a60b9850084130c5c18c85f883ff106c20c85990801074e27b801a83a3152c3628d06831700f41c186ce82e308bc5ae40d3896a01d466c854b023a034c0cb81950b6e16d42678521009e11ac0b8416d8bd618e430284b500ea348c66c81db032d05ae0218e2c8133139404c400d801a127a007c00d001d053e0068228829b003420e4143801a074a0a0c00d06cd04fe0068c64827b00341a14137801a0952093c00d0411045e00681d080ab00340b64035801a05aa010c00d029d007e006814c803b003409b401b801a015200ac021001b003400a801d030e01fc00e801b027e04f45b5401d8036062c09381410286007400f80350a061c3c39182410dfd00762248455022e162c00d818b024e114c227827f0fa207fc5288b7f0552196c387873706061e2c00e869284ff045c13f801b0316049c17387751d221364182831117ee179a188ce610b8610d43b043058e4e1d5c35987a8822f09fc00d818b024e05040a1813d17c20b8426c850506220a9419682750aee0c1418781170cbe19845f18beb0b8619ba182c18b060a1cda196c18b0036049c0a0812518110c460c581410036049c60481250df509fe00d818b024e09fc00d845308920b9c05686ec84ff006c0c58127028204f417381f684330bfc5f841ff8afe1e7a0c5c18b003e1c0a0c5c7730e561d7417982d9061a19845f58d470ecd04ce17c8be717b5041e0e48df0813310d42a9401b83fe19ac29a80990e6e006c1c883cf0162086469b8ccb0c3e164c37b81070f92311c28887aa803707fc335823101321df4119875d0e1e19c43568453089204fc006813d0036145c05787c109de02745718ae90abe062c584409983fe19ac382867104621ab41888098820f19ac1c881ff0a6a1c243bb409985b20bd4186866117d6197c09f800d0282006c057872d1c720c0c375812117c6185c17a82d90a7a080c224813f001a04cc69b8e21199e341c13d80b7016609fc083848b0b3e1964268852b0d7204e415b86fd0bbe1aa43f1833f01320cb4573472d8e820ed439643118ce2179c32f8be30cd607fc29a8771193e08643bb874f0622311c2c985110e651dde1c8844f0892003422a81431bae00040cc8129067a30aa3b8c6710e2b09942f347058cd607fc29a8671046204fc0a087050bce197c3308beb076a1c541c886ff1c721c2610c83ce8ce307fc33586ad0fa20bd41188e7b0f0a04fc0a08d4d0cbe1d5c71c8e1d06061eea335c6ad0bb107fe35681ff0bb104b65ed81010259) (q (ReplayFast.packedGroup 6 0x33641d580d4891716040788e64844b12bc271854c842f147c26e85488307166c4cb41498b36268208cc5290a4e046464e41238a2e159a002c005137e048c13288f08263136421e4123800a26fc47882f30242022c4ea87f9026210ec09989a30606060c4a682d71a9a197c332861717c618e469b8e211a0e333c05880b7016603ec07e851b0b2619e4719816912363a3c03a8191028e05244c7851705c6091c1688595038e048c32c4183800a022c21d813313460c0c17381cf1c96246c03a830f0496197c33280b1185238e43028231042e05f44ed83d901aa025c09583d11d1e329c0c18abe826323c43168970825b0bcc096408d88760bcc04c843505b2154c673830d09d6137c32f8be319de341c245856309cd00160468131000a089417a8d4d0cc22fac32f82d9190e12de24488e8844b179c24f865e809f10cc73040058116023409884b7044a0bd410182d9061a197c33086650cc6185c5f18beb0c72184c272853d0a6a14ac15b87e711c634dc6678e210162013c059859301f603f468b8679121e05a403a8191028e05246438df50d2a0012295c2f505b20c3432f8be3128a1e0445184351a0e333c2a98ce7099e122c2b184eb09cf14ac35d857889cb0bd416c808b061a199431c866117d6197c5f18617044a14542728cff128a238c27386a51a6e341c66780fb0162146c2c98e330cf208f4487816900ea06542a18b90844b0b6411282b7133a38744714225925e38744514131811a04c4112457b866610f2159c5bb187504c617a82d9061a197c330861717c62fac6db813109b2146c6f68e60826336dc64f84d90162398420c8433026223a20b2c04302c9089604684b7011615ec045823105ea073c16c830d0cbe08944718e1d18520c0c4ce42258a6a0bd416c830d0cca18e4302865f17c6185c1738231039e10d42a984d90e5e07e42b08097028a0acc2c58c291a6e089418180b1033e342a2c5c4ab11b6130c44b8075032d15ee17a81cf05b20c3432f86650c2e2f8c31c857b13a6238c70e8d071a6e267428d80b10606392c11683fb87f6243a2bdc2f505b20c343308beb086a33fc673857d13b1046635b857881a704640694005823200122bcc1190c95159e08c864c8883046422045658232177228bc1190bc912de04684b70a2e181c4b64517896e022c243860711d113964e982b7129512de17982f11159127e24488a28903122445688ef11b614946e8445f996e33a4615439f89ca2b5a15dc4b503290ace03b8e5884f716bc2a541cb80ee37ba0a5c07707b612cc30480d48273302c69b408d8902023473b893705be234424486df190e26da046c481011a046404588d1087626c421a81210a6a04e449b83b509de027436f86e70c2e2f8c32186891c4234dc6838ccf01fa03fc05880b309160f3c1c783b30c7a078435185650396117a09cc8d1136210d41738231039e0aec36f8c1d182225ec09c8996811b26c408c808b12b6234405d843502421f1c21d8d651822332c30c861d0c3e265c2ca85970d222fac37b8c1d1a0e149c0a5827b0b8a170415984eb073e0e8c1d3864d0bf2023424f89b702320c141f280ef0bc9127e30280bb00e2033a13dc57d136d052e08c897b048e343c49b84350f8e09ec48082a502a6178c5af85770b8213ac0a5448188ba12044de88d1096e127c288c4890dbd12de26c84e71b6e24da24fc9b7086631fc2e3897b05be346c49b80ad1b2236dc2978c2b027a33a40618491869a1632240c08b137a26c41ec89bd136213944db846b8afa02be5e8873f17a501e603c80af0b5a30f222ec9bd11a2022c6e7895a884f08c42bd431f815a36aa17ec2f1039235446a642bb8c2e30a46dc8303132d09ee05d82fd063d09062cd88c6840b015412041cd81e238d2045c08b1021036e17a8bdf0d5d022e045884301b6222468486f90bde0c3c43540db88ba0464213808b108610ec18081210e3a21ac2f38d5305b2197c330861717c6388469b85d10ba6122c102852704f60aec06d85671cee21f421a8e611b62118c2208c1d0399109e045884308760c0441a886b1a9a197c30b8be31a6e174c68480b10a362224213845d8bae222a213cd4d0cc22fac1da8c9f10f909ee18081210c2e2f8c13d86588327091c152829a8273073c18186e11b92359c134817f00a9022e21d83010272214443582d5061a197c33086650c2e2f8c32086510c72388469b85d10ba603ec05885930a36109c44582eb0b36217c7198679104205a40c9808b106907760e7826d045e17d20c9c147032616bc6828e1503b911561ac80130641109e180885110d60b54186866117d6197c2448e5710f904e621d830105c604e444585b91822217c18182470dc232241688835038e0754435830f05ae197c330824b0dde17ec5f186410162146c07d85d10b2619e40bf817d0282007409e84d904ea05140ef41398602109c435408b8bae22242dc81891086073c21d82f3024207641258133061e217c32f86e10606185c5f1885105a238842e982d5047e03fc28e8659011604e2213c607110504e609c860088370f9c6bc432d9a9a0cb432f440383ca0f3a188c3490ba6174428d859306210fe624b837186e6131a1b3c2eb06e2335c1b3815e87eb0294055801486e711c4237870c8433072410c4371808a2cb4674870c86cf0ee4386431585aa) (ReplayFast.packedGroup 6 0x1c054851e84df0414081880683ab07542c741e1848e0a940a9826f1802178a0e0c09d09d215340f081c101a9177e31580f88bbb0e9c55045d385e6358a2e2c3e10c79170e16b82d5105116b600e82748b4714dc00d459f9d3e21ba2c7c30318bd162e0b9860316b9081601782048af32f8c30b8d191c42333c214876483ef0b9c0fb44af808a12ba04ac0bf01290e7e21a839e88af320c22b4297852e399a2a4c37f1991150e02c8ca482e3073c0b8453b86061892195c2f30bf50ca6377824b0cbe146c104c0b10ed5048e104832b0652048a295c4e90a9114a616b8c528a4f37741d645218296331a28fc13d02bd052e01b814a88af31bc0064205839e08121fdc3c71c910b0624c840e8073054c69a8039037a017422b80a307f5056e5dd8bd6807300e4160815a8a2f00f419f450b81ea049468644fb86e613120fbcd91015a07da27ccb1501962ad2258c4b10829139e24b84c689cb016c70b44d5816e02cc28b43c7878e0e5a102c17d05a2093c0bf820489a316044764497869e125c20a44bf9cfe2c2c1c544b788e631520a1cda5028512c61f385a8895f1b6c59685ca89230f9c24844ad81ea049424fc10d0e7512462d1862e8323064420a4481870a12041c5448d86a612541e54481807a2cc222ec06300b2070a216c4d5079d0fee0a98d7b181107f6634806106aa10520fbc1f714ba07f423d81f6875f10b46eb8000812b005407a809483ff15040ff8410875b0e1401e838a872f056408b4395824e0d4c65742db869235aa15ccb2f03f50a6e59183f1170d09ee01e86da84bb163c2b6840e829b0534053801484af0e2c1c38473067d06666c880ad0722066212ac69103990926087810d0029090e0a9823517c10906129844d1931085e434886f18fe21220eec2470545074628584fb003505360a680148397073c11781f683330ef46a183be83230f9c60a4155869e12fc1c2414d817e0e52088c1cf045e04420a5c03902bd052607c80150146057a09dc4dd0e19044617381548217109c0ee40f58146139a076c24d0a05036e4da89af18fe25da04dc1cf046207da038c013000e03e2013c0050bae026c03888ef04ca009a069c5810b6d02e61758655015a143468f407181360014013854501160c3c32f849f05ae198c30986650c0a1984328864109120bd41cd84b701b603d41ad80b91172122c18a80f10b02044412f8243091a058c08d866d00e2042a05cc0b901a614dc0a040d381da029404b80b9072212142dc842f09b2141c27b81e1003a006c0a283eb01a6053207ac8db06ce19ec0e540db804e026c002854501160c3c32f84b7093e0b5c33285eb0cc21a4424486470b720e4421783e10472120445680db020e106405881cd0b1a327c45c834b190614ec190844509ee2f7407a80e518ae39ca076cd1b02be384407a813d01a7045c24840b9869614e4657409b804e001404588d1137a0bac2a28937136e1224368868f0c9e18fc31a860f0722026c4bd82db041203c42c0832304ba30ac1dd82b9012e36b204dcc11132e373c4ad82490326240425a80751bea065c2db80eb04a900c633c817f0331009e04d8005004e23bc0a5808b061e197c5f18ccf029223bc12580b1061e197c5f18ccf0b26185c71080fb1a0e146c71989190cf205fc0be81690b2e165433186130cca18e405980b702420bd43fa80fd00ea06540c884b1023e00c41e7851707320e5c2b384af09a2263416a825681370014013814b0116026c471843b18220c3c131899d0cbe1994058861717c618e47108d07199e03ec28d85930cf238cc1fd409b85ea03b417582f507b2080c2dc80b9061e198433286630ca2181431c85eb0c2617a406981d1013604ec24587a683a322e444b81d101e2122c66a81730606046c11f8dbc81730f6417a8203061e198433286630c82181431c85eb0c2617a406980b9013630443da81930ed902e61ec81d106061b8412380b91145074612085ab17a906ce0be867881db23a43f7809a81730b4416b80b5838e138a013c14b0116009c4b7830f0cbe2d444774027804e139404540278296001404582f5004e373c3ca809b88760f64187824b0cbe199405b80b30c2e2f8c30285eb1c42174c667822501fa148428e85950ace145c039809b01a9009e45685250e9a0bd41ec830f0cbe19843328be30d0e18142f586af0b9e12b410b82250a92152c21084190b2a159c26c867303a2025c0d98d4501aa0eb401380b9016a3834076851683a31c340af8b4908c906ce2cb85950a4a0f64187865f0cc219945f186870d2218142f586af01aa072c10b82250842106420f856704f60eb433983f7191d052e468800508ba0c044d889bd0116074449b84e908760f6460d851b013a04e40588c110296265c4d483cf07a237841cc8397069a12bc4bd82db036608f41568b7683670c0c18084e908760f6460d851b013a04e40588173044e08b40e382cb09c60a6c32281b30d060eba257c2eb048e064c09e801d028235c40af41d1937a10ec18081cf13620f642dc84f90dc20c0c7258901055a12d403a81d116aa146c058822d02d2065431d86370bda1b0c18c84af174913e64cb85ab0b362e546af8bb4862b03c418a42cf859e006a275ce110029139e054801489cb238c6e78968875f0c8c1d744e3813a13a40f144dd8a1213e400d44af80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53608b814c82a3188c0a8432d8b3a171414142e18a7a0cb2099c43b026509c65ac827105c22b3224ec4470939148e1198cc4892b125443944c7893233da25dc5751d1512564d3866d1395113e1738d9a882b0c3c602848a872b13f41ca801e84ab160417d859b155233f4369841904a904d616b813506150e760928e110279074e28381d286530e441f683ba85e3136429f85b10e19028615280a083c30bc40f04309898e36a426542e186c62b42138c36f092906be16c81ae84d70394089425f97562ecc1d28afa83c30bcc44741af835e12ea0efc5230c0d06b64d980ff139e06b44cf82f50c0e275c472843b03c2077c13141e185ea03c416a8e430b02344c18a844f02c6198c2cb807500e617a469f85b683bf03fc472843b0e6225ac2dc81930dc2244411e894700ea0b5c2808601156906b660888e482f70b840f040ff81fe204a0bcc2f5061100c6181803081ff05e44368885005703c42c082f305aa10ec7218d13035a1984331831502c6165c07f86510bd200ac12f80d308da17da0bcc86d060205e441b82711a9905e60bd826305c6077c0bc826b0256304443082471bf2022c285830f0bf6197a0bdc26305c6077c0bc826b025637e40458c1110c210ec07d810f065612b416b883682f305e413181df1bf2022c6088861060210ec34a80fb02f505e61318c1110c20a940bc427183be15dc1808263182221846fc808b0cbe198c30b85e91c4216dc07d8271054a19c417c887684e3098c0ef8df9011630444308301087605e40bdc57719fa164c14f8add161610520bcc2631822218434a80fb03be15dc1238df901160c0421d80f705f221dc67e8593053e05e40bd888517ea0204303888d09f616820efc2631822218412382e30cd2223474c84d906520a940c985e304e2211441b814503bd0ca66fc808b060210ec1ce883705ae0ca46a6439d84c619a44468df9011622142dc8c1110c21b8432a823b10fe0c641878b870862197c3308b9d171e0fc412d869107391a5671086938c2e1122334c2f30c0e221215ccaab05710de61bc86690162092a1bcc68d06f210ec17980771c56064c41485c31cc61bbc125832b0cbe146c058869286f30c3c1bc865f07b60f54244883086f30c3c259865f0cca15e434083788cd31a3410882f305f10846181843b05e623cc0c98173124a0b5473186690656140432f82110d2703ec5f18e271c651a366a780268be3166c17d857d15522fbc2f886d08d1712d45b2830e82c303c40b044578722163422b83ce8c03052c044457f8afe180231ac39f0dd2183227fc2470606322421c801d173910e618185a50c69098e45d85d9087625f442982f3061e098c32f80b10c2e2f8c244812f19de391c68380fb0b26263428d8cb10a6614844c084ff08710d0e25885311ad50be621d8342850310ec17981011c3a0be4158828083f307e4724822f0d1a0b9c34544ff90a626041eb898683f305c404782e70bb213fc0ab81f88d1b14d472444ff89fe07e2345c1cf1c9a3032342c5e1008a117a341c339166600f454f4401800a042462386f30d32100446745bd8b7616f400d467f88ea34b233bc2bd0ced134626888b70afa22f2268c57f09a1056e0ad85770d1a2eec5ec43b789d2233201ac70d076e00d22d0c5a10cfe2f3c1b58bc28cff0dbc74a467b955a2ddc0668aea8ce7032c58846718966208a337c231040a14d406187491a1519b64e182b7127919ae2198ce08cd30bcc334830c8ccf0bd466d45a38696168a196c2f50659197671f86d10da62f8c3288cf50ba1196e1c8842e8c6723a40f5c53503d511066fc8808840b0b9c10241f9839e0c0c159802103f10816297853503f308c40e783030566192c0bf820500aa07e21d7c10910ad07ae64f80c3195e0e441d7815906a610bc1fa83e703d505be220863302dd15ce1c883af1cba15ca307c5250c1d196626e8ab68bdb17b4013464f8a6a367a326c05b0225192e1188c168c8b130c71742539a6e146c5f240e781ce094a25fc187097d162e119858a8c7f156472045f786da063c2fb44eb87ea13aa1f6c3df08ae1b5a12ccb2904b22f4a0c6c18d07d918266288ea284571824115463b8a6a375a250cca109420f2a31bc30302fa077231ac17f03b9180e6fc802687a70e4408b8353026e0f4a111cd3d0445111622184450c0513e62fe839787220e5a24ac3651795089e27c8b8e8447089c1118495031918be1d68df2896312c42084573872232bc143835303d7007c65b41e983d607a41e042538ae6094a312cdfb10d1060e2cc8182830314146df40639616060403183d0857f0afc66645a19d4e2b3a200c4370b410f8e1f1840080970c042cc804a8bab165c2b34299857e0a622c5c3010c2e2f8c69b8e21016203ec68b85d50b1518861b98c548c3b12d43a2460f820636622f8c2b10be1182621783e7026d106e2c2841a8c07141c0a041df839214a469881de8b170c0c2c546018b3232146e645fb86aa15e2273c4e70995171611f8d6e801f0114007404d85ea013466d425b887604842e2825a8bf3071c2c745cb879e0f441cc834d0279100e07d851b0b26100a284c411082a0f9c60a8dda88e30ba428484710b9517d6156858f055503b60e7830301d917ce0b88111022d17be09e812a8bdb041408188be8b4304142d08bfe8bcb0a94589451f8012) (ReplayFast.packedGroup 6 0x7e41ee88fc815f01cc4d283d9135a24c404e82df076a2fb4373851b0c0a1a24068839f01620e3c1e7406d80e6269405b853d10ca232c0c283d91bf2373c18c89a7004e25540578bc10b020fc44ba8b2903260e7404280c3021e05f403640b780e62694274893110ca0f6446581851b9e255472588fd010a01d4567408d887a30ac1f3850701560f4c0e94073811a01cc17a8274811b034c039848701aa02dc3bf85e7011a197c244893a816f034c03980d505ea353432f84890c0e19b2039c0b701aa301c17a830d0cbe2f8c0398ccf11bd01ce05b8073139a040c4b3853505ea21e406a8941180e0c3432f8be30cc6184c33286390cc21a1c30b87dd0b26165c2cd85950402237c090843b1a6e388468384890b16272c05880fb138e242c1e78679013a10c41c781690c7a0f946fa807501de0fbc0ca84d50766116c267856682070bd405b887901aa301c186865f0c2e359446f40d5820602dc46f80d51306000408389670dc204cc1004107816e040c46f843b0e62034a081c103015a041c68d845e820f040c16c80d501a601cc4c088b3084e10ec2d9894e82070b6406a80d302061e844bf88b3087616cc04640d585aa034c05b807301aa273446f843b0b66174c4b382050401035627a88d905aa034c039843b0b66174c4b08201040a2722069c0b710f2034c27a887281a7212c05b810310f102de03980b70173175c07f40b780e602dc2eb88dc816f02dc16a82d70b7201cc21d8c110e6208042eb893f04c61b844b240b780e60bd42eb887711ba10ec60885b3139208044b28e6d004e0c2c19581790dde197c332866301f6164c28d82eb0c2e15e431c86131aba0d540588e330cf224240b48df500ea03ac07881950256098c2d784ff095a08f205ac20f0cf101ce03982f5016a02dc0e088de816f02d403984890e2a066432f8273128102d60398265020d01ce05a80b705ea0c3c03a865f0cca185c5f1863900e6235c21d8dcf0266092c0978ccf1a0e257c10080b101f6164c28d867902d20aea039c0b7016a0c3c33285eb0c0a01d40c380850a7a0bd403983d9050a035417580970996057c25a8cd9095e0eac56540b5816e061c29e82f510e2202c0d7843b10f23044439830f096a08040c4824b0cbe198c09180b10c2e2f8c2f48367025e333c68380fb0b26146c06985b7036602d442581d9073a08f414d40b7816e207405c890500e6224a05cc0b7112602dc29e84890cbe09cc2f388f304da242a05bc0b7039a02e410881071b9e0ddc48f813306f20802083c0b9113a0bd46a686610c82197c3238be305ae14f4000865b038e22a408380b106ce0ca20e3c39105d600041b383bb077a13642838097015602940f181c7044a08046238027072e056411583f4844b0c0c16882b3049a06840e94211817220bc1bb880a839b073440581cd0e2a21e20e6c2f5039a237c0998dcf0402259c2448e4b0cbe35344a041cd8bce197c17a84890383066420140b78382073410880b711ad084617a80730509073617a829083830704100859b016e0bd440588d707b20c3c32f86610cc62f8c34385e905ee17442e788a90842106420f82f10762025c04e889d045e073c60488b304aa23620e0c0b700020734181817305d6202c46b830f1a9e198433280270c8218142f5821102e2227416b81c082e304441fd817083830f6427181c1038e0a2a108c30310160c3c33185e90cc21a1c328865f17c60f640b982f50bca22cc16a82110b2605e42e784210832146c1788e490762027444e42118546236411f848a839b02dc40582f5016e0c3c32f8be30cca17ac330869111ae22a41ec85250d5e14ac2a585cf0832107c44e85af042222cc0e688d88423028467c88d8816f304410080b70312048e41e807312bd02de725843b05ea0c0c0c98173016e197c30b8be31c7204bc66782cb1b79040e2df82f505b20c2c32f86070206080460888d88207236430b80011a6e21cc05d896109121b8424a40fd8b362aa467e86d308322d0205bcd2b1c860b5c49240b584ee20bc425820100021b82059c7ff103e20640b0881a80e714f42ec830f0cbe185c7108073010a040a039c2f3061e197c30b8e211a92009c21d8be319de165c07e8d37016602dc0588db904021654683851d1b9e0f6433285eb044a198434882eb0b7202d43c689610ace15e409184d50a42253c03982a5157d02d60c38101040205c405a821082070f6418786650bd60894302865f17c6185c081802701fa096c03a80730ebe10ec69b8cef1a0e14742ca84d50ba9096e17583d901aa025c0af84af158e0ea41d0825a816b10ec1ec82f303b20b5c274827305c22fa460d86610162146c32080b516951286243808c88072364335889c852321e404c8870850b237c04c88d685032cbc75242758c0e2362100c99105ea0c3c32f8be319b6266c30b88c1049638846838ccf0162100a0c2c9911822232a071c2010b3a30fc72080e2826b0bd409a40e3840230fc07182710b3a10242d0829118f60ce4000865a81c703ec0b4829100ce128464c81850336038c35e85b105520a04465859b1a4e0b4c16c82d704ea237c44e85850cb10a06710861b0cae0a141408e9c8b63230471086170cbe0c3c4c844a18b3a129c25284a084030a4403381a515de08042ce8cbf1685167614881148a7f01fc042805f0709)) (q (ReplayFast.packedGroup 6 0x226a081c89b076e234a06ac25f0206035213ccacf0bba2b4a13acb87171e091455a426d81d60282106c1cf06061b842ef420b88f2145a104cabb01962e520f7c303039e33ea0e4c617041234da0d7c1250271069e08b865b035e32ba0d2c8ff0afa240a0cbcb1d1636089458f418b893232320b8c6e304e905a602f8ca4816b124c0b4403f92860bd4418860712920bac18c85b902e20c4c493830f0cbe198c30b8be30c26199c08e811f128a03ec075812b0032227c21d8c110e6234dc6678d07125a248405885930a360c0c1238439016a09f4644803f0b5905c6418806f00ee1a9c3338da3128905be59c8bad07fe2ef20b6c1a5034e03ba0a2c123008a04e2098c53f024503f646780510bb2014440788eb1a9e23a418786650bd602642dc8145118a04c4470831901fa0f6427488a102e222ac292854b02a312ac0f2814786920e12098c5b900a2203c475830f0cca17ac2a288a102a20d9c098814682a30e446a788e91bbe17f4242851b078e02c417e88aa828f095415c41458b7201444758d4f11d20bd4187865f17c6198c2f4859b05ee173c455851b05e203f464f8ddf072e0d9c0558c2a81fb203c02888eb1a9e23a418786650bd6238418c83d9057615341a484ab070901460a382f5028a2384187865f17c639dc45085d711da0b643238d4f11d202640c38747115603f40e48097052615cc27684e10a36082c10685cf04f2123c028859502dd051e0a288e11a9e18ca07ec391196e15cc29880fc828b0bd404c830f0cc22fac2eb88ed026a10d42a98c1d1142339c26c88b70aee36bc0928cd28133026428d814511da05b44708435119e0b6440788950e8e0bd403a830f056e3a1c2a9865f0cca118c26f8be30c72173c2b185970b5e15940b18151032d02660c5816d11c205144768099101e22544678075056e228417381470462073c4f585f51559051e04c8895101e233c03a818b1a9e23a40a3809385b6367c6eb80931d55062e0f7818b028a23b40b688e1086a026446782f51d0e13442a982e309b2381c2b0805f00b237720f7c16d11c2233c0a288ed05b20264407851b010a1bbc15b8437114223a429a82e71baa1394703418b8132155c0b688e1028a23b404c880f119e0adc45082e70462381c6ea8dca82db02644678d4f11d207bc042816d0132233c6a788e903de02140c585511bbd062e04c88cf1a9e23a40f7808503160c3c32f8be305ea158428d85cf0b2614cc6318cb6831715640c58381078235646da41ef901e225403a8ab5112a203c467809900ea353c474814702db155c6ef414783de36ea0a2c5d70133203c44a88cf11d6051c45082e700ea0c3c33286390bd60264476826d11c20f6425a829b19b2065c04b84d9028a355a04cc8cf101e2254475830f0cc6184c17a8075028e228404c88e11c0a36420a3c8cf112a203c03a88eb061e199431c84b502da065c1ec8255028e238445b8d1b119e17646a785b911d213e46ef83490bfa31b46ea838a8577048415cc1e50a990a8e0f28bce853714b418742918a0608f2145c2e909ba355a142c35b066109d61ad834480db0dec036427386da01b2138c32700d9096e1eb806c84ab0f6c036424586d601b211fc36900d908ae1b2806c844b0d8c036421b86c201b2108c35f00d9083e1ae806c84030dbc03641ef897201b20f2c4b300d9078e16b8e6c839b2ccc15c41c7893619fa0e0c43b0b1504fe2de813e836711d46bb407780ee01b20d7c3eb026d06561f583c9059d011e5bb8673155900ce019819b008e2de20c2cb651c8505a602b834682731b1c59c41338612048a097c4a70936034a091c5a1071a01b2090c3d500d9041e1f6813707bd040e1d38b7281fb13f400f85bd1cb9013640f8825009a206a077c38b04e201b2057c2f5015d035612f8af507462bda069c3891d1a01b2068c32500d902de23e821a815f10dc2cc8cfc81530b8c2f740a3818608aa046c599086e1972039c2fb01f901b603980a3135601b4000865b11960e444328dcf1bf217644aa89a906ce056404640a380e601b40cc89311196175c4d684890dbe37ec4d3406d80e601b40138df9119501b6039806d1356028c2eb89ac814701cc4d2843510ca02bc4aa8d0f12620b9c46581851aca02ec30c8ccb1982269c18b8beb0b26146c2be85c109b2119405480a3050e09240f240af80da01cc4d589a50bae01cc465843b10ca02bc498809d135a13bc1da8001030a1b7c373858b0c8623f423f89750d460b8c2fc40af80e608140c2406d80e6232c03980af12aa01b44d689a501a2343c49883d9016e14f405d8b1d1b8236545e886db159e2e3c5e0807503de2d7c235824481a301cc43240af80e6219405b806d00e6232c057800101a2034c06a89750dc20804080857107a20d54084800481ab01cc4d289ad086a0b7406a83d106aa269c18e800481ab146c17740d381a201b403989a5135a02bc0e782e707b20004069897505ba03540958ca9134e2a8c35a822f04022fb447e851b00ea2d2c55f40d58002025c07a8635071e05641e68c2d079d034e0368073134a26b446580af05ce00041ce86e10256080404b80f51b72100430c81590d0e0e3c1cf40d180da01cc4d288cb015e14bc17383d90162030c068812b012e04e2068c06d00e626944d680af07b204f44ba89a70c1a1ad437382010c0a) (q (ReplayFast.packedGroup 6 0x166410440478bae080c4698525004e10dc0218cb7016202b412f40438a1a115c058825e8053073c17380290066011c70380430256364422780f500aa0c0c12682d108560a2452d40559932110c19f812e8087010c0198029055a0154655816480ab0b9c0e78055060618ac02380f500c208c4014817f056600cc70385d902d60a2a02ac2e7059a0b240928054808f01c4014805d00ce00cc0be82a705ed010e019802905ce010c095844f0112011c0be8067054e06ba023c047095a326424d80ee808f32ac03584ac808701c417380290066011c07a80610462084c02a8241049e05fc07c804305161762030c2e7039e09fa02ac1cf0a060b440178054808f00cc01482e70016004c1f480df01ba011c64c820d01da00bc285805581361762023c4a5094e105a019c02902ea05cc023805516da018408880f9005205d40b98033008e01541738b6d00c21af41f3842702221a840ff812502462cd404d406185ce073c09580f5013e3914206821f043a0f4202ac0330bae00a40ba811105ce015428c8da501ea1d8a023c033005208bc0b982e700c2039c04d819f0336067408a8027008e08b2073c029006601840ba82e701ea175c073805582ee08bc02a8ab7033e055c010856081cf0fac128851909ad01860b985aa806700a40ba822f02e6044417381cf0552039c019842908560b4410e809507d20182019c029039e0b9c0738173022208bc0ba8177020a2db42dd82d1043a087c1e8802902e616ac11780e7055205d4173840d0066176428581210396071c0914105855204e408a840f020a00ce019854919260712082c3490209039e0148173055205dc0ba82e7039e0b1416680e7052e0524315852f0281052611782e7025603d412885a90273104c030410581020af41394061820a009a014c061055200a41188b78805300a42ec413396421042014c02900c2042c0998139045e04846ec81490e1a03740a5805b0102175c69082e88293376406e82a902720b9c0958167026e06f2090c10b026604e4117814b0242148465a85088243052c03d81490692048209cc14b010a370c03f805f0962125c18c81308267052c1548027020a08bc03f805f02c904162d58599170100a601480610552042c0b28105026611c4088822f037604e41738c6b025607d43868d2104b904e609080f90271059601381150b5605ba099c5d70266041618c80d28053042c18c81ef00c20aa40ec81f30906110c24c84a3069e070c0138115027205945db8b570b32118459d8ac516ea041401441f383de018415482e70bae07cc1b88111045e14bc1a68da3002a04542d581af181a13742e48da4845b16641378b3a83e70e340f741c3845e070a0f7c0610552042c2eb831903de13ec13941ef86320aa424c8272828b14e425440618596018407685f280c30b2c0768303039e042c2eb82e7028a07cc095844f01ea2164030822d0c4207ba0f9c2cb028a042c2eb839303e604ce2388319026507ce0a283930596042c0f7c3190245051615682cb0bae0a7c1fc81ef029605120f7c2cb05ce16e410682cb0bae0ab414f83f9021603b4173812b01ea0bdc04281ef00be07cc240870c85ef0b9c0d7812a85970c0c17b85d881730b2c05c801c85ef14d432542858c520a1215ec4cb057a1312178c31b1c5239fa177c1230bfe2a92149cab504562e2a0b5c67d02d6048a10cc0bb0a360862125c12308de04ca023c1c5008e19ec22e81f5198a31a20e4c0cd15e105060888175002904f609e89590a6a050436f81c9135e386c0588de303d626da0e4c3b5126a0814608899482832f8c0e48e47136d04f617f820310d202ec6b2861f02821bdc4dc8e47027a33044db89af0a3615ca09ec43b1c8e26dc188825b0279050630f86f71a1104f603b8b5482430fa420840b982420a4a018cb9908ca00fa015c4cb057a133200ec867005621344068c1110b6092c44085b9003a197c69582d71062175c37080ff031220fa00ec02b109a092c44085b9101a304442d82471bf2022c21d82e30c2e2f8c7108d3719de341c07d80b10b26146c20d80b903aa163c31b81d7087200c409e801d1b4e050205cc80d0496220441f81890171092e40682f3049500ae43d8867101a0bcc2c0816101160be4015424b8c0e21ea111c82d05ea088c17b883884472004608882b105a175c07f8189104e0c0c2dc82ef011620cc0c2882905e2091c0c9857717fa205c24884b504962e5c05883730445061617a8581062a0c4c0c2832300de12ac09142f78c0e20ca178c68b0312205c0c98826805706140f2802a85df20b433386f70c3e3a8440042dd8d42305209bc2e105ba0e0409b82ef1bb904de09b83730bb10bbe02c8543194e0a3c1568b78826f38941c08c95026e009c00bc64d002d04de2998c2309a6328442c83e71b2a04dc6eb42e99846134c1f4811703fa057c2ec42e185c22e5c5c7823f044a2e1c2a48b8a85c3021416ec1b916f10b6e5c38b97047e2e3a001cca300050b661f8806c85ab1b346c18516859f0ab45758b7701922c42165c25504b606b215ec3730982176215cc1db007d0a6e14d8b84856f0af465d421b97822b3c10d8bc885372acc10d8b88852706b412d80fe807f00fc499427384e60a4c122823f158509ce5d28abf04e62ec2149cabd04022ea213ecad304562f3212fc8a70432) (ReplayFast.packedGroup 6 0x37f419f8d95079d013600f82370bae005c0268061051e2de41338ab503160482030c2ad0a322dfc33d884e809b08dc00b8d8b024a00647398b79052a134c59982748033388c00c8125022639ca00fc2370016175c02d804d0016007c40d404d8016016c02687150c5a23da02dc099113222440f08606803f002c1c885d7002e069402d83bf00c2311400f405b801605041c88253050d01363ff88251036077c40f404182560a3c1568298802f005c2a48085069a3294653838102623754020844f051e08dc1674041810a005c2a4834d194a30ac6538b0b0702375402d8e170bae001406e804d051e157402040179baa021402d8e2507a2155c6ee83850dae163470b85d7002e127428b405b9c4a021402d864d00fe0d2429340d997a62f04594825907e2262c4bc8149026a2612069c849101221a421d81aa817f0494342407b80fa01ec00a40bd8632368c0a38137036e08f205ac30f0cca198c34086130bd201dc12a81e5023e0b642db40a78b760fac32d40959c9e044a048c1b10bfe03b2041c49302e1017633a820b03f501660758d86807b00f40418341012201546ee805919460172048c03d005a020a01ec0830682163402c8cb5007a0472041c3410106024465783910a9e0efc586843c812302441a080ec812315d4041405d8682020402e4083868203ba035c0b508cd01962cc8bee8083061c15682f080431664562400d86060322005c0bd01a6002c0328c9f000e0d34010800d06ae038c1aa8040801b11e40064021888e0cf2005c187017a034c1be839100160d2c1998335004201ac11d823d0106114409f8c451b4a0532041c01b03a214da035c0d3030e02f41be800b0696038c32d806b01c203940418e7280d7034c05e818706fa002c19a806b010639fc04880bf03ed02460c382ee8043034c05e818706fa020c0358021012214141774091830e02f4069837d001601ac0418021066a0e441a5833301223114071865b0ade369400a80a71549024600f81270ac1008606980bd030e0df4005834b01c60cd419983910aba155c65b8c9f011e005432d83eb032a008411b400b8002061c05e80d3010601ac32d80d9165e2a9c04880411cfa002c67440919a9600041c8815908120aac06482ad057e0c0c04882371a36025206cc187017a034c04180d782fa2e5a041c05f0105034e05e8187185605a40918187087a02f424c8630817b061c65780d7087a02f406940d78b1a061c0d48caf030e03bc2aa84b681a71634615854301a501ae0c380d7094e036403580e38b7a0ccc000406b830e035c0bb806b01b2020c19a865b0376035c585806b09d603840714177830e035c06c8b0b037205da06cc18701ae01ac06c8c2b194a048a0ddc0d7042a2c2a06bc58d01ae32ba0dcc1eb06ce17620dac1b90559067e30b832f033b161c013419b8096009a076c38701d9065e6ca8256832318ec34f4017881e005c002418d8246114c077418b83922e3a071ce7301c62de20becab504022e3a0bbc6ab0b1a0884657417589320af206ac1fb16fa03520b7c07b01dd059e2258c8b0b4d055e00f8020829311b414282c28283224405d88f4824307ec09041399bc62332097ccb70aa232ba090cb99044504766518c2a81e703cc14d40d581aa00fa082c3a7057103ce079820f048a2ac2079caaf04562e0a056c3a50159010665b865b00820cf4223844308a9036624c83910c620df41dd40c9855a07741554089900620ec423884105e6181a040c081019215d408240818102172404480d901e502260c5813904f601bc04480810b9211dc2bb80b90aba1624613856d082603ec08e86150db216dc11f8b8681e7062c09c40d980be39e41ac4089811215745c740898e7e02060a0812f0886062c23c812300be0d64044847b08b202e4042808119522d7c09081870046148428a81d9189a189c305840d17822cf4594825907e203640794141825e062c23c855d05b504be0c5812f0aba04e413d82da825f062c09781399556048a097c0b9000204bc1508521080e143c661842c825f062c2a4812181122f542d78bce8193015413d80ee80bb01742328121005a03ba02ec05d025e2e3c0f88bae80bb04bc00e805d00aa00f409c80c9196a065a09ccb01044a2c1202ec0b9025e1b342af805c825f03bc09780b90abe0a4a097c01d00ee2b3a090c6cd185e09e40908b0316be2f440ed812f03f6157c26581b5175d04be03b8222824309f411583a7160104160768055010a06dc02e40f981a22f0201bc0ed006e03b465a858c81db086c0768ac9041e2b32076c21b045609145df40e783221042010c01b00420632053c5ff0cea029c65e403183f600c206fc2910bb10376232801c815b032400e409f80560af4214848c80570af401582c081132f4c5eb823f178d01c65d78ba7048a2b02033c4971c3101865798b93019a2ae202ecb8b171e083c5c3405580aa2f045df82251785015602a8bc904222f3a02ac20f047e2f2a023c5070af5010e2eb88d304060bfc292804309b2143422b889b047202c463986490c8e1bd435f85cf0a8e16bc2e48b9c8087010c01385d7040616e41c88cb7087a0a1c0208c6f015a08e432d833d0bfa07f4634812500b2102c73940438bae234c292880904060e441fe8437008632dc21e828718de320c023858d1b6e08e412f8c571966)))) (q (q (ReplayFast.packedGroup 6 0xc000801f0046003c03b800d0332196c1f08c1100960084244892b000a248c34783e7048e0a9402c83f68007007c011800f009600142c386df00a6015c64382d3005e000c06d4057801e26d449c82e7005d014e00f800f00ee37ec4da809d01a200bc12d868302522bf2028c1a70b1900661818018809b00341254049801a139a020c057010500fe6d7800c807b003411e4033801a08ea018c2350019007e011801f006200cc73b859106e900ce0078023006602ec0188077003e0c4c01f80130a6a12ec02040338062003c03b801f00460034189812d007a00fc0098033171e164412d822912e500fe3c489530942254201ec077062600f412d8487131100f603b8d9280630b8c007800d005e00c401e803f062e08d4020c2e104e900f613280228063008c00f8d4d0cbe185c6a4819c8047007c007807701fa008c189804105c600bc01e80308083181c45e403d801e03f4020803d1a9a19943028e8900ee012403b8097019e02c42c68c9f09b6155c1134049825603ac0b1404181fa003c006823505ce00bc018831f1caa2cbc0f4403d8c0e2292018c60711cd00be1cd825b004b0c5c07c4023800203f400f800f00ee003429e873511aa008445882e30046229c01288bf054a091c140802f11360604466825b01f100be68782df119a019432d843d004e0f9c1ca4025886615f4554859b19a21b443698bef0c12107c5f1869117d60ac41f985690b9e379c06882710231008e07e8021116210cc2be8001001a004c01188bf0be2166c03980fb0bda1824075889b051e19bc68e8111029e142a011c00d02e60c0c29d85e5003201a401e8c4b1599008621980f1183a184408f401f801a0bb415782b5060203f400082f511aa0bec17f80650afa321c45f88a7004e1b9432980191cb622c200cc17305c61794152824703aa03dc124400f801e005e18082f51011003e0078815002e2022007c00f003a00346088df9004e161c32f868f0dbe0c3c437886910ae15f40688305042e09b42cf400f803202242138223002610ec0068c11003e39bc280817902e6003c3038862803f0034437886910ae0b7c64381c10dbd006673b84890446197c29486df0c4a21ba00bc60700a1004e119800c80230abc046400789860032001c9af0602000c17c819a8007180c0008003001a00746088993048e064c15280f712ae02ec6b28cc11996186428d859317d6001c040829d0bae0b1c4da82431bf624ca003c10f049231d41cc8c3080070c0430182f905c6007405c8077062e2b3c00e81ad1b9e255c17180030022004c003805f03420af402a400f8b362172006c0170a6a0064118800d084610fc65282e70135003600c8021003e003431f8080801b007c00b80190462175c29a8537198a00346ee83cb01da35ac0608ca108e6003c278829500520b9c2b5400d802e00341be8349099201c468e82ac8043005c11885350346141421e837d195d007e00c801f0ab2005c1028029055604540d78086803f005c11885350042068c2b0812301020d342978029077202a200cc00d002e006401080230246007c70d83910182030c0f58359066a0ccc00a80a702ad007e00c80230246005c29a801f00f22cca00fc0171c22008c00c8021004a0d241aa80a9055a007a012c0171c22006401181230bfe009406180a9004e0ab45d78bb715822d5c57c818f019a02ca012c0190046048c2ff80170a6a00bc1568025163100be14785cb017d00961568baf176e2b045ab8bb915f211840c780490049008e00c80210bae02141bf805f00fe32941a4843f194e00240118c2b005e02c402980a9055a146406c8af9015a2e9a017c085003200841bf805f194a30ac1a480270bae00bc2ae81670b322e7a017cc2b08ca353c09c4021802e14d401040198bae005c29a85590abe00646ee8caf01220304061802f01da397c0548060805f150c36680a9055a035200cc5db06fa157c13a855906fa10f42af8349003200c443a81b308d239ca006c0170a6a003425e8499010a32bc2ba80ec801b005c29a800d0946008607783d10c5e0212006c0170a6a00340a283cb02fe32841558164801b11342eb80170a6a129c1a5835306ae0214000812300420f1404a8e8102b600341554021993e063200fcbb7175e08045604017803e39dc01080170aaa007c2ab8123039a008400b855501de0f0c585801f0aae1544134804d0bae39041a6800500b612fc156842f0dba00bc13580c8805f0adc33b8adf02ba050c07a40218bae005c04c8093000a016c01782ab0b5604540108075045900be00b801f0132013403185d70126001402d8041005e035a020c2e7055a010406e816b025503760f686451cfd010638f8b78805f024c1a6802f079e0e6474783df003e175c002805b002e172c12380a901ea03a4020828d04c2079c5b54041848e1ac40f68b78805f007c17380171ac2310c34e8c691b120104017816b04ce345459040d7832e0f4202dcea905ea016c3498d48813302640268017192e157c13a4099803e005c0918339008a113a026c0170a62026402680ef06a6063204cc5310886005c6f08e1f1b2a0cfa026c49907a2365419d80ec803f175c00b801f0a6208dc026844b098e15841e884bd1b2a0cec079404d803e08dc2988017195e12641a580d6803f175c00b801f009a15642a8812308f2) (ReplayFast.packedGroup 6 0x240088005063203f400a88b5001a0c3c01480010cbe001c5f18667004d00560048011000a0c6407e8015056a105200ac581062601bc0178da3015e009a008c00901fa22c42c080f1000a233400b802908620c64175800f000e009c008855a800f051c6d181b5175d00162dc8021000a0c3c33186131a9e009c01b800701d6049408d811f01f601bc033801d02660f9c0e98cde800f057c24f80a50156005400385930b4a1b542bb8034800b008434685b9000a00da010c0090b720e4402188a7004a011c242804f09f2014405380390b4500760168021003a2b62019c013000600c40a5844f008a368a018c013007a0d2418c8257028e0dcc09b81b700660122012c0370025002630183830012012c01882a2801300242df8012801f01040124009801e37e40138009070600bc025803700820204567870d0a4200ec02a403786ce30ac01b8521009a048a027c391090a01441a684ea8073011c2dc865b0072074c1a5832100a23582024cdc3009100f62dc8012806700cc00f803c8007000c05e4001816a0002026c00302e9012e001809e8083000c05c403f8006040a01cc003020d00c612a8000805f01dc000402d818e0002015c6c1000100a61ec80008047000c28940218196000200ec0cd0001006e00188ae802f000c469400d8006098a005c0030359002600189c080030004045800b0881000600580090006002c00688690002007405c80f90bc200b419b84731d261024077400d8006000407f80170172003200bc00b0011003600181e500562f3a005c0030002007407f800d0006000407f801d05ea002c11184e903c63534013801b0cc9002e00185bf0016005c42e85b901fe03f40c48841003f1b84014400d8eb6003200bc0170b7e002c60880fc802f000c00080ff003a02dc006c8870017002c40a800300020c6400b801d1a9e009c00f87ff001a009c1a48da3028e0c1c0db8b78803f000c07f8001061e12d4345865f0cca198c2bb8be30bd617a438685b50102136418885cd0a8d002e0058df901150066348817a8017002c0018001003a304443183190706003605c80f88017000c006800101fe002c2bb801906320c3c33185e902a216da00dc5eb017a0aea00cc825003e064c28c400b8006124400680010016006400f870d003602f4040401f800603fc0c4808880370c64386813b02aa020200cc0030002003400580ff003a0064117830f0446199427485eb07060aea00cc173000200640fc8e6f0a0100660b985b9003200a42e18500801700040058824801b000c00080ff030e0c3c25a868b0cbe15dc30b800d003e006c019401f800617645cb83190e1a04dc026401b80060c0c01e81cf0052091c06f400d9d42009c0008c1110c6002e386838301010006005801b0002003400f84250cbe161c07e81851009007e00082f5100220a424485828017000c68d801b0002003400583910bb2088c2dc8445084a056432f85870ffe007c05184ea803f000c00082d701fe08e44018b79040e0a94403400d8002022c00681e31002006e2a2801380061762006c003000203fc17a84890cbe353436f808b001a004c2a28db709b2115c0588cc10a4a210402788468027000c07f860f104d0036045800105ea122432f8d4d0212002c0068817105620cc0b0819310510036001810b0bb10006000808b1012391c6f186f301621a64000808b0b3210dc1c883cd06820f8c4344001800200261c188088003000c00080ff0bb20794404800906ce10f2004c0030bb2136464d84f70a0e124400d8353195e146c3854007821e3672002c3910bfa377c1a481591bee039a000c003072200140008007004e056442b80ff1012034c0808d990e32146c41d83cf1a36045a003c3af101100164048383075e022a001c003000a1a32001c005004e175c0018df911a9000e0098e7700260b9c0048005004e00346e682ff1bf215fc37886f3119a22c45f586570bd210d40a9800309b200fc09280a1065a22fa001c013006200140138003000e00342e385c1056215dc1418039054a22fa009c005004e008400280270bae37e446a82df00ca03f2004c009003e00140138013004337e444d40138026001410285ab03062e7a00fc003000e003400f80130a46008c0ec80208047000c003800d0a4614d470d8391195e13f4279834b0036029c24281168043001401385990bae059c5cf401f83b2001401385d7123a25740328958801300140138df9114d001600285570026024c001400580120014001834906861a7c0c8853507220082004c00d0012000c1a4816d16f100260028009003e023c13b83fd0006001c0068187069239040a3812f0cea01741058b4f00462bb40358ae48047000c0068187004601045c481051719008e5b4810516dd00860018007070a0b54077401f803e0312004c00300120fa40868540801300340b98005003e045c0018007001a002403e8123186606fa00fc003000e00341a8816e800b00143278002800b000c003800d0692390470b81470126134c1e685fd075a0e6403d824905b9000e002800301fa003e0cf8448800b000c07e85d7027a26ea001c5d70046000c01080050a2237ea002c0210006007c011800f0876012c00281eb0ae608644ae40218006007c0108e771271008600f800f00ee00bc17382e30042248a017c4330afa)) (q (ReplayFast.packedGroup 3 0xb940068003001d003600280070a3e00c40048001000a001c07e88cd05ca003a005c009002e233401484310056149444d851f0016009c018802f03ca03442a5841d00d9002e00482ff002e3734202861d0de222fc00c88908003002407e80050632001c172800d061e197c5f180010016006c0078dcd004e368c0a580308003002407e80050001003600480fd000a0034000c011000100360048005000e0b942dc800d003e03f4005800f1a9e000c013400d801203f40028319000e0b9400a800d0016003c20280270b360c3c33185e91ce2051a006c001080a003200ac00901fa230c00780119a9e00360198026800f) (q (ReplayFast.packedGroup 1 0x2400382e5000a16e407e8001119a005c014800b114e000c0138599080a22fc2c7801f03ae00fc5ea8bd1093a008a001c0090002001446680fd000e) (ReplayFast.packedGroup 0 0x26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19797 : (runProg 6 (evenMask 217) (s19797,get4 s19797 0) p19797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h28 h44 h60 h63 h64 h72 h76 h79 h80 h96 h103 h104 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80) u96 96)
  have u112 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u96 96)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s19797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4769 u72 72) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,(R Z6060 u28 28),Z1147,Z1147⟩,(R Z2210 u44 44),Z3384⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4874 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1381 u28 28),(R Z6608 u104 104),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2558 113),Z3656⟩,⟨⟨(R u12 Z518 12),(R Z5367 u96 96),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7002 u44 44) u108 108),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2774,(R (R Z3983 u72 72) u79 79)⟩,⟨⟨Z985,Z5613,Z985,Z985⟩,⟨Z1854,(R (R Z7641 u24 24) u28 28),Z1854,Z1854⟩,(R u60 Z2962 60),Z4345⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4793 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z6352,Z1193,Z1193⟩,(R u45 Z2303 45),Z3467⟩,⟨⟨(R Z272 u14 14),(R (R Z5215 u79 79) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1411,(R (R Z6724 u44 44) u108 108),Z1411,Z1411⟩,(R u113 Z2614 113),Z3741⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7208 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2792 63),(R Z4027 u72 72)⟩,⟨⟨Z1020,Z5694,Z1020,Z1020⟩,⟨Z1931,(R Z7679 u24 24),Z1931,Z1931⟩,(R u63 Z3018 63),Z4429⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4819 u72 72) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z6456 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2505 49),Z3528⟩,⟨⟨(R u103 Z342 103),(R Z5248 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),(R (R (R Z6832 u28 28) u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2667,Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z7489 u24 24),Z1765,Z1765⟩,Z2843,(R Z4218 u79 79)⟩,⟨⟨Z1039,(R Z5748 u96 96),Z1039,Z1039⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z7741 u44 44) u104 104) u108 108),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R (R Z3179 u61 61) u64 64),(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4845 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,(R Z6524 u28 28),Z1335,Z1335⟩,(R u49 Z2526 49),Z3615⟩,⟨⟨(R u65 Z441 65),(R (R Z5278 u79 79) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),(R (R Z6952 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2743,Z3874⟩,⟨⟨Z931,(R Z5544 u106 106),Z931,Z931⟩,⟨Z1822,(R (R Z7546 u44 44) u108 108),Z1822,Z1822⟩,(R Z2889 u104 104),Z4276⟩,⟨⟨(R Z1118 u24 24),Z5960,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2083,Z3320,(R Z4593 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4773 u72 72) u79 79) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6084,Z1167,Z1167⟩,Z2230,Z3399⟩,⟨⟨(R u1 Z195 1),(R Z4890 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,(R Z6624 u104 104),Z1388,Z1388⟩,(R u49 Z2579 49),Z3675⟩,⟨⟨Z531,Z5378,Z531,Z531⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z7022,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,Z2778,(R Z3994 u72 72)⟩,⟨⟨Z992,Z5623,Z992,Z992⟩,⟨(R Z1867 u104 104),(R (R Z7652 u24 24) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2993 u106 106) u124 124),Z4369⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4800 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,Z6388,Z1198,Z1198⟩,(R u109 Z2322 109),Z3495⟩,⟨⟨(R u78 Z290 78),(R Z5225 u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z6806 u24 24),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,Z2626,Z3767⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5441,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1729,(R (R (R Z7265 u44 44) u104 104) u108 108),Z1729,Z1729⟩,(R u63 Z2805 63),(R Z4043 u72 72)⟩,⟨⟨Z1025,(R Z5711 u96 96),Z1025,Z1025⟩,⟨Z1942,(R Z7691 u28 28),Z1942,Z1942⟩,(R (R Z3047 u124 124) u127 127),Z4462⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4827 u72 72) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),(R Z6472 u24 24),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2510 113),Z3540⟩,⟨⟨Z357,(R Z5254 u79 79),Z357,Z357⟩,⟨(R u93 Z1492 93),(R (R Z6841 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2678 u124 124),Z3831⟩,⟨⟨Z895,Z5479,Z895,Z895⟩,⟨(R u103 Z1796 103),(R (R Z7494 u44 44) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4226 u79 79) u106 106)⟩,⟨⟨(R u29 Z1044 29),(R Z5770 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2022 103),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 Z3195 128),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z6548,Z1348,Z1348⟩,(R u49 Z2530 49),Z3619⟩,⟨⟨(R Z455 u77 77),(R (R Z5292 u79 79) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1535 93),Z6966,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2750,Z3878⟩,⟨⟨Z936,Z5553,Z936,Z936⟩,⟨Z1830,(R (R Z7570 u24 24) u104 104),Z1830,Z1830⟩,(R Z2916 u61 61),(R Z4287 u106 106)⟩,⟨⟨Z1127,Z5980,Z1127,Z1127⟩,(R u109 Z2122 109),Z3333,Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4778 u72 72) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,Z6148,Z1178,Z1178⟩,(R (R Z2237 u108 108) u111 111),Z3433⟩,⟨⟨(R u65 Z232 65),(R (R Z5197 u79 79) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z6664,Z1394,Z1394⟩,(R u49 Z2590 49),Z3708⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5386,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7107 u24 24) u28 28),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,Z2782,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5653 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7662 u24 24) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2998 u106 106) u124 124),Z4386⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4804 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1231,Z6412,Z1231,Z1231⟩,(R u45 Z2334 45),Z3505⟩,⟨⟨Z300,(R (R Z5236 u79 79) u96 96),Z300,Z300⟩,⟨(R u29 Z1469 29),(R Z6820 u24 24),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u60 Z2643 60),Z3793⟩,⟨⟨(R Z748 u16 16),(R Z5454 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1736,(R (R Z7313 u44 44) u108 108),Z1736,Z1736⟩,(R u103 Z2819 103),(R Z4202 u79 79)⟩,⟨⟨Z1031,(R Z5719 u96 96),Z1031,Z1031⟩,⟨Z1948,(R (R Z7706 u28 28) u104 104),Z1948,Z1948⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4832 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),(R Z6484 u24 24),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2515 113),Z3564⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5262 u79 79) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6863 u44 44) u108 108),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2694 49),Z3858⟩,⟨⟨Z908,Z5512,Z908,Z908⟩,⟨Z1800,(R Z7506 u24 24),Z1800,Z1800⟩,(R u128 Z2868 128),(R Z4231 u79 79)⟩,⟨⟨(R u93 Z1076 93),(R Z5800 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4859 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1355,Z6564,Z1355,Z1355⟩,(R u113 Z2550 113),Z3635⟩,⟨⟨(R u12 Z475 12),(R Z5301 u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1555 29),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2757,Z3882⟩,⟨⟨Z962,Z5575,Z962,Z962⟩,⟨(R Z1839 u44 44),(R Z7575 u24 24),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u113 Z2934 113),Z4300⟩,⟨⟨Z1135,(R Z6000 u104 104),Z1135,Z1135⟩,Z2156,Z3341,(R Z4659 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4786 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R Z6204 u104 104),Z1182,Z1182⟩,(R u45 Z2297 45),Z3462⟩,⟨⟨Z259,(R Z5206 u79 79),Z259,Z259⟩,⟨Z1407,Z6692,Z1407,Z1407⟩,(R u113 Z2604 113),Z3719⟩,⟨⟨(R u12 Z567 12),Z5404,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7121 u28 28) u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2786,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z1016,(R Z5659 u96 96),Z1016,Z1016⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u63 (R u60 Z3005 60) 63),Z4399⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4811 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z6428,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u45 Z2395 45),Z3512⟩,⟨⟨Z306,(R Z5241 u79 79),Z306,Z306⟩,⟨(R u29 Z1477 29),(R Z6826 u24 24),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u60 Z2648 60),Z3820⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u106 106),(R (R (R Z7346 u28 28) u44 44) u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u103 Z2832 103),(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z1035,(R (R Z5734 u96 96) u106 106),Z1035,Z1035⟩,⟨Z1969,(R (R (R Z7714 u28 28) u44 44) u108 108),Z1969,Z1969⟩,(R u109 (R u93 Z3141 93) 109),Z4491⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4839 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,(R (R Z6504 u28 28) u104 104),Z1327,Z1327⟩,Z2522,Z3589⟩,⟨⟨(R u1 Z408 1),(R (R Z5270 u79 79) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),(R (R Z6894 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2734,Z3864⟩,⟨⟨Z923,(R (R Z5535 u96 96) u106 106),Z923,Z923⟩,⟨Z1815,(R Z7516 u28 28),Z1815,Z1815⟩,(R u128 Z2877 128),(R Z4247 u79 79)⟩,⟨⟨Z1095,(R Z5839 u106 106),Z1095,Z1095⟩,⟨Z2046,(R (R Z7821 u44 44) u108 108),Z2046,Z2046⟩,(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R Z4563 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4866 u72 72),Z164,Z164⟩,⟨Z1375,Z6588,Z1375,Z1375⟩,(R u113 Z2554 113),Z3645⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5342,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1565 29),(R (R (R Z6985 u28 28) u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2769,Z3886⟩,⟨⟨Z970,(R (R Z5601 u96 96) u106 106),Z970,Z970⟩,⟨(R Z1843 u44 44),(R (R (R (R Z7636 u24 24) u28 28) u44 44) u108 108),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u60 Z2947 60),Z4318⟩,⟨⟨Z1143,Z6016,Z1143,Z1143⟩,(R Z2160 u44 44),Z3366,Z4685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4770 u72 72) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,Z6064,Z1148,Z1148⟩,(R Z2211 u44 44),Z3385⟩,⟨⟨(R Z191 u76 76),(R (R Z4883 u72 72) u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1383 u28 28),(R Z6612 u104 104),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2575,Z3658⟩,⟨⟨(R u12 Z519 12),(R Z5371 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1590 93),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2775,(R Z3986 u72 72)⟩,⟨⟨Z986,Z5615,Z986,Z986⟩,⟨Z1860,(R Z7643 u24 24),Z1860,Z1860⟩,Z2965,Z4355⟩⟩,⟨⟨⟨Z35,(R Z4795 u72 72),Z35,Z35⟩,⟨Z1195,(R Z6356 u24 24),Z1195,Z1195⟩,(R u45 Z2305 45),Z3488⟩,⟨⟨(R u78 Z281 78),(R Z5216 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1412,(R Z6736 u24 24),Z1412,Z1412⟩,(R u113 Z2615 113),Z3756⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5432 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,(R (R (R Z7231 u24 24) u44 44) u108 108),Z1712,Z1712⟩,Z2794,(R Z4034 u72 72)⟩,⟨⟨Z1021,Z5696,Z1021,Z1021⟩,⟨Z1936,(R Z7682 u24 24),Z1936,Z1936⟩,Z3041,Z4434⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4820 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1260 29),(R Z6460 u24 24),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u113 Z2506 113),Z3531⟩,⟨⟨(R u103 Z345 103),(R Z5249 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1488 93),(R Z6833 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2673,Z3828⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R Z7490 u28 28),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2846,(R Z4219 u79 79)⟩,⟨⟨Z1040,(R Z5754 u106 106),Z1040,Z1040⟩,⟨(R u103 Z2015 103),(R (R Z7748 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z3180 u61 61) u64 64),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4847 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z6536,Z1344,Z1344⟩,(R u49 Z2527 49),Z3616⟩,⟨⟨(R u65 Z446 65),(R Z5279 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6954,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,Z2746,Z3875⟩,⟨⟨Z932,Z5545,Z932,Z932⟩,⟨Z1824,(R (R Z7547 u44 44) u108 108),Z1824,Z1824⟩,(R u49 Z2895 49),Z4277⟩,⟨⟨(R Z1119 u24 24),Z5964,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2084 45),Z3323,(R Z4594 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4774 u72 72) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),Z6092,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2231,Z3417⟩,⟨⟨(R u1 Z206 1),(R Z4892 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1389,(R (R Z6632 u44 44) u108 108),Z1389,Z1389⟩,(R u49 Z2586 49),Z3677⟩,⟨⟨Z538,Z5380,Z538,Z538⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z7083 u24 24),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2779,(R Z3998 u72 72)⟩,⟨⟨Z993,(R Z5636 u106 106),Z993,Z993⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z7653 u24 24) u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2994 u124 124),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4801 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,Z6392,Z1199,Z1199⟩,(R u109 Z2323 109),Z3496⟩,⟨⟨(R u78 Z291 78),(R (R Z5228 u79 79) u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z6807 u28 28),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,Z2628,Z3769⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z5443 u96 96),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1730,(R (R Z7275 u44 44) u108 108),Z1730,Z1730⟩,(R Z2810 u39 39),(R Z4190 u79 79)⟩,⟨⟨Z1026,(R Z5713 u96 96),Z1026,Z1026⟩,⟨Z1943,(R Z7692 u28 28),Z1943,Z1943⟩,(R (R Z3048 u124 124) u127 127),(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4828 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R Z6476 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2511 113),Z3560⟩,⟨⟨Z360,(R (R Z5258 u79 79) u96 96),Z360,Z360⟩,⟨(R u93 Z1493 93),Z6842,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2679 u124 124),Z3832⟩,⟨⟨Z905,Z5495,Z905,Z905⟩,⟨(R u103 Z1797 103),Z7495,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4227 u79 79) u106 106)⟩,⟨⟨(R u29 Z1051 29),(R Z5772 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z7776 u44 44) u108 108),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R Z3209 u110 110),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4853 u72 72) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z6552,Z1349,Z1349⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨Z459,(R (R Z5294 u79 79) u106 106),Z459,Z459⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z6971 u24 24) u28 28),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2751,Z3879⟩,⟨⟨Z958,Z5555,Z958,Z958⟩,⟨Z1831,(R (R (R Z7571 u24 24) u44 44) u108 108),Z1831,Z1831⟩,(R u113 Z2921 113),(R Z4288 u106 106)⟩,⟨⟨Z1128,(R Z5984 u24 24),Z1128,Z1128⟩,(R u109 Z2128 109),Z3335,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4780 u72 72) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,Z6152,Z1179,Z1179⟩,(R (R Z2238 u108 108) u111 111),Z3434⟩,⟨⟨(R u65 Z233 65),(R Z5198 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,Z6668,Z1395,Z1395⟩,(R u49 Z2591 49),Z3710⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5388,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7110 u24 24) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2783,(R Z4011 u72 72)⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z5654 u96 96),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u109 Z1905 109),(R (R Z7664 u24 24) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2999,(R Z4395 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4806 u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1234,Z6416,Z1234,Z1234⟩,(R u45 Z2335 45),Z3506⟩,⟨⟨Z302,(R Z5237 u79 79),Z302,Z302⟩,⟨(R u29 Z1470 29),(R (R Z6821 u24 24) u104 104),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u60 Z2645 60),Z3794⟩,⟨⟨Z830,(R Z5455 u96 96),Z830,Z830⟩,⟨Z1750,Z7314,Z1750,Z1750⟩,Z2820,(R Z4206 u79 79)⟩,⟨⟨Z1032,(R Z5721 u96 96),Z1032,Z1032⟩,⟨Z1949,(R (R Z7707 u28 28) u104 104),Z1949,Z1949⟩,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4834 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,(R Z6488 u24 24),Z1304,Z1304⟩,(R u113 Z2517 113),Z3566⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5264 u79 79) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,(R (R Z6864 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2708 113),Z3859⟩,⟨⟨Z920,Z5519,Z920,Z920⟩,⟨(R u103 Z1808 103),(R Z7509 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2870,(R Z4238 u79 79)⟩,⟨⟨(R u93 Z1077 93),Z5803,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7800 u44 44) u104 104) u108 108),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4861 u72 72) u106 106),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1356,(R Z6572 u104 104),Z1356,Z1356⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨(R Z484 u14 14),Z5317,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u29 Z1556 29),(R Z6979 u24 24),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2763,Z3883⟩,⟨⟨Z967,Z5589,Z967,Z967⟩,⟨(R Z1840 u44 44),(R Z7582 u28 28),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2939 113),Z4306⟩,⟨⟨Z1137,(R (R Z6004 u44 44) u108 108),Z1137,Z1137⟩,(R Z2157 u44 44),Z3351,(R Z4666 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4788 u72 72) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,Z6216,Z1184,Z1184⟩,(R u45 Z2298 45),Z3463⟩,⟨⟨Z260,(R (R Z5211 u79 79) u96 96),Z260,Z260⟩,⟨Z1408,Z6696,Z1408,Z1408⟩,(R u113 Z2605 113),Z3722⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5406,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7138 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2787,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z1017,Z5666,Z1017,Z1017⟩,⟨Z1924,(R (R (R Z7669 u24 24) u44 44) u108 108),Z1924,Z1924⟩,(R u63 (R u60 Z3006 60) 63),Z4406⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4815 u72 72) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z6432,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,(R u63 (R u45 Z2398 45) 63),Z3514⟩,⟨⟨Z308,(R Z5243 u79 79),Z308,Z308⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6827 u24 24),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2651,Z3821⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5464,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,(R Z7351 u28 28),Z1761,Z1761⟩,(R Z2835 u127 127),(R Z4214 u79 79)⟩,⟨⟨Z1036,(R (R Z5736 u96 96) u106 106),Z1036,Z1036⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z7715 u28 28) u44 44) u108 108),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u109 (R u93 Z3150 93) 109),Z4506⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4840 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1329 u28 28),(R (R (R Z6508 u28 28) u44 44) u108 108),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u49 Z2523 49),Z3591⟩,⟨⟨(R u1 Z420 1),(R Z5271 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1505 29),Z6946,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2736,Z3866⟩,⟨⟨Z926,(R Z5536 u96 96),Z926,Z926⟩,⟨Z1818,(R (R Z7524 u44 44) u108 108),Z1818,Z1818⟩,Z2879,Z4262⟩,⟨⟨Z1114,Z5858,Z1114,Z1114⟩,Z2049,Z3317,Z4575⟩⟩,⟨⟨⟨Z177,(R (R Z4869 u72 72) u106 106),Z177,Z177⟩,⟨Z1376,Z6592,Z1376,Z1376⟩,(R u113 Z2555 113),Z3649⟩,⟨⟨Z512,Z5343,Z512,Z512⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6987 u28 28),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2770,Z3910⟩,⟨⟨Z971,(R Z5602 u96 96),Z971,Z971⟩,⟨(R Z1844 u44 44),(R (R Z7637 u24 24) u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2953,Z4322⟩,⟨⟨Z1144,Z6024,Z1144,Z1144⟩,(R Z2162 u44 44),Z3373,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4771 u72 72) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,(R Z6072 u104 104),Z1164,Z1164⟩,(R Z2212 u44 44),Z3395⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4885 u72 72) u106 106),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1384 u28 28),(R Z6616 u104 104),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u49 Z2576 49),Z3660⟩,⟨⟨(R u12 Z522 12),Z5373,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z7016 u44 44) u108 108),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,Z2776,(R Z3990 u72 72)⟩,⟨⟨Z988,(R Z5618 u106 106),Z988,Z988⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7644 u24 24) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2979,Z4362⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4797 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,Z6368,Z1196,Z1196⟩,(R u45 Z2306 45),Z3489⟩,⟨⟨(R u78 Z282 78),(R Z5220 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1441,(R Z6794 u24 24),Z1441,Z1441⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5433,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1723,(R Z7235 u24 24),Z1723,Z1723⟩,(R u63 Z2796 63),(R Z4035 u72 72)⟩,⟨⟨Z1023,(R Z5708 u96 96),Z1023,Z1023⟩,⟨Z1937,(R (R Z7689 u28 28) u104 104),Z1937,Z1937⟩,Z3045,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4822 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1278,(R (R Z6464 u24 24) u104 104),Z1278,Z1278⟩,(R u113 Z2507 113),Z3533⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5251 u79 79) u106 106),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1489 93),(R Z6837 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2675 u124 124),Z3829⟩,⟨⟨Z883,Z5475,Z883,Z883⟩,⟨Z1789,Z7491,Z1789,Z1789⟩,Z2852,(R Z4220 u79 79)⟩,⟨⟨Z1041,Z5757,Z1041,Z1041⟩,⟨(R u103 Z2016 103),(R (R Z7749 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z3181 u61 61) u64 64),(R (R Z4527 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4849 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,(R Z6540 u104 104),Z1345,Z1345⟩,(R u49 Z2528 49),Z3617⟩,⟨⟨(R u65 Z447 65),(R Z5281 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),(R Z6959 u24 24),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2748,Z3876⟩,⟨⟨Z933,Z5547,Z933,Z933⟩,⟨Z1825,(R (R Z7548 u44 44) u108 108),Z1825,Z1825⟩,(R u49 Z2907 49),Z4280⟩,⟨⟨(R Z1121 u24 24),Z5968,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u45 Z2090 45),Z3325,(R Z4595 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4775 u72 72) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R Z6124 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2235,Z3422⟩,⟨⟨Z218,(R Z4899 u72 72),Z218,Z218⟩,⟨Z1392,Z6656,Z1392,Z1392⟩,(R u49 Z2587 49),Z3691⟩,⟨⟨Z554,(R Z5383 u106 106),Z554,Z554⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7084 u28 28),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2780,(R Z4002 u72 72)⟩,⟨⟨Z999,Z5639,Z999,Z999⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7655 u24 24),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z2995 u106 106) u124 124),Z4381⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4802 u72 72) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z6396,Z1200,Z1200⟩,(R u109 Z2325 109),Z3498⟩,⟨⟨(R u78 Z293 78),(R Z5229 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z6818 u24 24) u28 28),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,(R u60 Z2633 60),Z3773⟩,⟨⟨(R Z745 u16 16),Z5445,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1732,Z7307,Z1732,Z1732⟩,(R u103 Z2816 103),(R Z4194 u79 79)⟩,⟨⟨Z1029,(R Z5715 u96 96),Z1029,Z1029⟩,⟨Z1946,(R (R (R Z7698 u28 28) u44 44) u108 108),Z1946,Z1946⟩,(R (R Z3050 u124 124) u127 127),Z4474⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4829 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),(R Z6480 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2512 113),Z3561⟩,⟨⟨Z366,(R (R Z5259 u79 79) u96 96),Z366,Z366⟩,⟨(R u93 Z1495 93),(R (R Z6849 u44 44) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2680 u124 124),Z3835⟩,⟨⟨Z906,Z5497,Z906,Z906⟩,⟨(R u103 Z1798 103),(R (R Z7501 u24 24) u28 28),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2866 u24 24) u64 64),(R Z4229 u79 79)⟩,⟨⟨Z1065,Z5784,Z1065,Z1065⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7777 u44 44) u108 108),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u63 Z3228 63),(R Z4538 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z4855 u72 72) u96 96),Z139,Z139⟩,⟨Z1353,Z6556,Z1353,Z1353⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨(R u12 Z463 12),(R (R Z5296 u79 79) u106 106),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1553,(R Z6973 u24 24),Z1553,Z1553⟩,Z2752,Z3880⟩,⟨⟨Z959,(R Z5566 u106 106),Z959,Z959⟩,⟨Z1834,(R Z7572 u24 24),Z1834,Z1834⟩,(R u113 Z2927 113),Z4289⟩,⟨⟨Z1133,Z5992,Z1133,Z1133⟩,(R Z2133 u106 106),Z3337,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4782 u72 72) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R Z6192 u28 28),Z1180,Z1180⟩,(R (R Z2240 u108 108) u111 111),Z3439⟩,⟨⟨(R Z244 u77 77),(R (R Z5201 u79 79) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1396,Z6676,Z1396,Z1396⟩,(R u113 Z2602 113),Z3713⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5399 u106 106),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2784,(R Z4014 u72 72)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5656 u96 96) u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u109 Z1906 109),(R (R Z7665 u24 24) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 (R u60 Z3000 60) 63),Z4397⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4807 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1240,(R Z6420 u104 104),Z1240,Z1240⟩,(R u45 Z2337 45),Z3508⟩,⟨⟨Z303,(R Z5238 u79 79),Z303,Z303⟩,⟨(R u29 Z1473 29),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u60 Z2646 60),Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5457 u96 96) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z7316,Z1751,Z1751⟩,(R u103 Z2823 103),(R (R Z4209 u79 79) u96 96)⟩,⟨⟨Z1033,(R Z5723 u96 96),Z1033,Z1033⟩,⟨Z1950,(R (R Z7710 u28 28) u104 104),Z1950,Z1950⟩,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),Z4489⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4836 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,(R Z6496 u28 28),Z1307,Z1307⟩,(R u113 Z2519 113),Z3572⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5266 u79 79) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z6872,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z921,(R Z5532 u96 96),Z921,Z921⟩,⟨(R u103 Z1809 103),(R Z7513 u28 28),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u128 Z2871 128),(R Z4239 u79 79)⟩,⟨⟨(R u93 Z1082 93),Z5805,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2042,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2042,Z2042⟩,(R u63 (R Z3237 u61 61) 63),Z4553⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4862 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1358,Z6580,Z1358,Z1358⟩,(R u113 Z2552 113),Z3642⟩,⟨⟨(R u78 Z491 78),(R Z5329 u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6982 u28 28),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2764,Z3884⟩,⟨⟨Z968,(R Z5598 u96 96),Z968,Z968⟩,⟨Z1841,(R Z7586 u28 28),Z1841,Z1841⟩,Z2942,Z4308⟩,⟨⟨Z1140,Z6008,Z1140,Z1140⟩,(R Z2158 u44 44),Z3352,Z4677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4789 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,Z6220,Z1191,Z1191⟩,(R u45 Z2299 45),Z3464⟩,⟨⟨Z263,(R Z5212 u79 79),Z263,Z263⟩,⟨Z1409,(R Z6719 u24 24),Z1409,Z1409⟩,(R u113 Z2612 113),Z3733⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z5420 u96 96),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2789 63),(R Z4025 u72 72)⟩,⟨⟨Z1018,Z5674,Z1018,Z1018⟩,⟨Z1925,(R (R (R Z7670 u24 24) u44 44) u108 108),Z1925,Z1925⟩,(R u60 Z3009 60),Z4414⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4816 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z6436,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u49 Z2490 49),Z3519⟩,⟨⟨(R Z322 u39 39),(R Z5245 u79 79),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1484 93),(R Z6829 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2660,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u106 106),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2840,(R Z4215 u79 79)⟩,⟨⟨Z1037,(R Z5739 u96 96),Z1037,Z1037⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z7716 u28 28) u44 44) u108 108),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4842 u72 72) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1330 u28 28),(R Z6512 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u49 Z2524 49),Z3613⟩,⟨⟨(R u65 Z434 65),(R Z5273 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),(R Z6947 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2737,Z3868⟩,⟨⟨Z927,(R Z5540 u96 96),Z927,Z927⟩,⟨Z1819,(R (R Z7532 u44 44) u108 108),Z1819,Z1819⟩,(R u128 Z2881 128),(R Z4270 u96 96)⟩,⟨⟨(R Z1116 u24 24),Z5874,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R Z2052 u39 39) u48 48),Z3318,Z4581⟩⟩,⟨⟨⟨Z183,(R Z4870 u72 72),Z183,Z183⟩,⟨Z1378,Z6596,Z1378,Z1378⟩,(R u113 Z2556 113),Z3651⟩,⟨⟨(R u12 Z513 12),(R Z5363 u96 96),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1567 29),(R Z6993 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2772,Z3939⟩,⟨⟨Z979,(R Z5604 u96 96),Z979,Z979⟩,⟨Z1847,(R (R Z7638 u24 24) u28 28),Z1847,Z1847⟩,(R u60 Z2958 60),(R Z4326 u96 96)⟩,⟨⟨Z1145,Z6036,Z1145,Z1145⟩,Z2189,Z3375,Z4715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4772 u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1166,Z6080,Z1166,Z1166⟩,Z2229,Z3397⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4887 u72 72) u106 106),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1385 u28 28),(R Z6620 u104 104),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2578 49),Z3672⟩,⟨⟨Z524,(R Z5375 u106 106),Z524,Z524⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z7017 u44 44) u108 108),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,Z2777,(R Z3991 u72 72)⟩,⟨⟨Z989,Z5621,Z989,Z989⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z7645 u24 24) u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2990,Z4363⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4799 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z6384,Z1197,Z1197⟩,(R (R u45 Z2312 45) u61 61),Z3493⟩,⟨⟨Z283,(R (R Z5224 u79 79) u96 96),Z283,Z283⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z6795 u28 28),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5434,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1726,(R (R (R Z7241 u28 28) u44 44) u108 108),Z1726,Z1726⟩,(R u63 Z2802 63),(R Z4042 u72 72)⟩,⟨⟨Z1024,(R (R Z5710 u96 96) u106 106),Z1024,Z1024⟩,⟨Z1940,(R (R (R Z7690 u28 28) u44 44) u108 108),Z1940,Z1940⟩,(R (R Z3046 u124 124) u127 127),Z4445⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4824 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2508 113),Z3536⟩,⟨⟨Z354,(R Z5252 u79 79),Z354,Z354⟩,⟨(R u93 Z1490 93),(R Z6840 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2676 u124 124),Z3830⟩,⟨⟨Z894,Z5477,Z894,Z894⟩,⟨(R Z1791 u39 39),Z7492,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2862 u24 24) u64 64),(R (R Z4225 u79 79) u106 106)⟩,⟨⟨Z1042,Z5759,Z1042,Z1042⟩,⟨(R u103 Z2019 103),(R (R Z7751 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3182 u61 61) u64 64),(R Z4529 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4850 u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R (R Z6544 u44 44) u108 108),Z1347,Z1347⟩,(R u49 Z2529 49),Z3618⟩,⟨⟨(R u65 Z452 65),(R Z5283 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6961,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,Z2749,Z3877⟩,⟨⟨Z934,Z5549,Z934,Z934⟩,⟨Z1828,(R (R Z7567 u24 24) u28 28),Z1828,Z1828⟩,(R u49 Z2908 49),(R Z4286 u106 106)⟩,⟨⟨Z1124,Z5976,Z1124,Z1124⟩,(R u109 Z2121 109),Z3328,Z4597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4777 u72 72) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R Z6140 u104 104),Z1175,Z1175⟩,(R (R Z2236 u108 108) u111 111),Z3432⟩,⟨⟨(R u65 Z221 65),(R Z5194 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,Z6660,Z1393,Z1393⟩,(R u49 Z2588 49),Z3707⟩,⟨⟨Z558,Z5384,Z558,Z558⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7088 u44 44) u108 108),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,Z2781,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1005,Z5641,Z1005,Z1005⟩,⟨Z1871,(R (R (R (R Z7660 u24 24) u44 44) u104 104) u108 108),Z1871,Z1871⟩,(R (R Z2996 u106 106) u124 124),Z4382⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4803 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1228,(R Z6404 u24 24),Z1228,Z1228⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3501⟩,⟨⟨(R Z296 u72 72),(R Z5231 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1468 29),(R Z6819 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u60 Z2639 60),Z3774⟩,⟨⟨(R Z747 u16 16),Z5448,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,(R Z7309 u28 28),Z1735,Z1735⟩,Z2817,(R Z4198 u79 79)⟩,⟨⟨Z1030,(R (R Z5718 u96 96) u106 106),Z1030,Z1030⟩,⟨Z1947,(R (R (R (R Z7705 u28 28) u44 44) u104 104) u108 108),Z1947,Z1947⟩,(R u60 Z3054 60),Z4478⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4831 u72 72) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),(R Z6481 u24 24),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2514 113),Z3563⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z5261 u79 79) u96 96) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2682 49),Z3854⟩,⟨⟨Z907,Z5511,Z907,Z907⟩,⟨Z1799,(R (R (R Z7505 u24 24) u44 44) u108 108),Z1799,Z1799⟩,Z2867,(R Z4230 u79 79)⟩,⟨⟨(R u93 Z1070 93),(R Z5798 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4539 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4857 u72 72) u96 96),Z141,Z141⟩,⟨Z1354,Z6560,Z1354,Z1354⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨(R u12 Z474 12),(R Z5299 u79 79),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1554 29),(R (R Z6974 u24 24) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2754,Z3881⟩,⟨⟨Z960,Z5573,Z960,Z960⟩,⟨Z1837,(R Z7573 u24 24),Z1837,Z1837⟩,(R u113 Z2933 113),Z4291⟩,⟨⟨Z1134,Z5996,Z1134,Z1134⟩,Z2145,Z3339,(R Z4649 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4784 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z6196,Z1181,Z1181⟩,(R Z2241 u111 111),Z3460⟩,⟨⟨Z247,(R Z5202 u79 79),Z247,Z247⟩,⟨Z1400,Z6680,Z1400,Z1400⟩,(R u113 Z2603 113),Z3718⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5401 u106 106),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7115 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2785,(R Z4015 u72 72)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5657 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u63 (R u60 Z3004 60) 63),Z4398⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4809 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z6424 u44 44) u108 108),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,(R u63 (R u45 Z2394 45) 63),Z3510⟩,⟨⟨Z305,(R (R Z5240 u79 79) u106 106),Z305,Z305⟩,⟨(R u29 Z1474 29),(R Z6823 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2647,Z3813⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u106 106),(R (R (R Z7336 u24 24) u44 44) u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u103 Z2829 103),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z1034,(R (R Z5732 u96 96) u106 106),Z1034,Z1034⟩,⟨Z1960,(R (R (R Z7712 u28 28) u44 44) u108 108),Z1960,Z1960⟩,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z4490⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4838 u72 72) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,(R Z6500 u28 28),Z1315,Z1315⟩,(R u113 Z2521 113),Z3575⟩,⟨⟨Z406,(R Z5268 u79 79),Z406,Z406⟩,⟨(R u29 Z1502 29),(R Z6889 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2731,Z3861⟩,⟨⟨Z922,(R Z5533 u96 96),Z922,Z922⟩,⟨(R u103 Z1810 103),(R (R (R Z7515 u28 28) u44 44) u108 108),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u128 Z2875 128),(R Z4246 u79 79)⟩,⟨⟨(R u93 Z1083 93),Z5812,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2043,(R (R Z7820 u44 44) u108 108),Z2043,Z2043⟩,(R u128 (R u112 Z3304 112) 128),Z4555⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4864 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,(R u113 Z2553 113),Z3644⟩,⟨⟨(R u78 Z502 78),Z5338,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1564 29),(R (R Z6984 u28 28) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2768,Z3885⟩,⟨⟨Z969,(R Z5599 u96 96),Z969,Z969⟩,⟨(R Z1842 u44 44),(R (R (R Z7635 u24 24) u28 28) u104 104),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2946,Z4314⟩,⟨⟨Z1142,Z6012,Z1142,Z1142⟩,(R Z2159 u44 44),Z3359,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4792 u72 72) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,Z6224,Z1192,Z1192⟩,(R u45 Z2302 45),Z3465⟩,⟨⟨(R Z269 u14 14),(R Z5213 u79 79),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1410,(R Z6723 u104 104),Z1410,Z1410⟩,(R u113 Z2613 113),Z3735⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5421,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7152 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2791,(R Z4026 u72 72)⟩,⟨⟨Z1019,Z5676,Z1019,Z1019⟩,⟨Z1927,(R (R (R Z7671 u24 24) u44 44) u108 108),Z1927,Z1927⟩,(R u63 Z3012 63),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4817 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z6452 u24 24) u28 28),Z1254,Z1254⟩,(R u49 Z2491 49),Z3527⟩,⟨⟨(R Z323 u39 39),(R (R Z5247 u79 79) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1485 93),(R (R Z6831 u28 28) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2664,Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5469,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u106 106),(R (R Z7381 u44 44) u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2841,(R Z4216 u79 79)⟩,⟨⟨Z1038,(R Z5741 u96 96),Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7734 u44 44) u108 108),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3158,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4843 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1333 u28 28),(R Z6516 u28 28),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u49 Z2525 49),Z3614⟩,⟨⟨(R u65 Z440 65),(R Z5275 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1509 29),(R Z6948 u28 28),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2742,Z3873⟩,⟨⟨Z930,Z5542,Z930,Z930⟩,⟨Z1821,(R (R (R Z7539 u44 44) u104 104) u108 108),Z1821,Z1821⟩,(R u128 Z2884 128),Z4273⟩,⟨⟨(R Z1117 u24 24),Z5956,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z2053 u39 39),Z3319,Z4583⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4872 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1380,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1380,Z1380⟩,(R u113 Z2557 113),Z3652⟩,⟨⟨(R u12 Z517 12),(R (R Z5366 u96 96) u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6994 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2773,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨Z980,Z5608,Z980,Z980⟩,⟨Z1848,(R (R Z7640 u24 24) u28 28),Z1848,Z1848⟩,(R u60 Z2959 60),Z4329⟩,⟨⟨Z1146,(R Z6056 u24 24),Z1146,Z1146⟩,Z2209,Z3382,(R (R Z4768 u72 72) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19797 ok19797)
