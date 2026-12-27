import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 90169080578056) (lf 57349)) (node (lf 999886538786652302) (lf 11544060016) (lf 140751984590896) (lf 999886538786652302)) (node (lf 1581121) (lf 756690504405811228) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515))) (node (node (lf 22541666164743) (lf 3342703) (lf 127552744914956) (lf 22541666164743)) (node (lf 57728185999397) (lf 123151745384515) (lf 1153055660595642472) (lf 57728185999397)) (node (lf 13490512009) (lf 6641611579735509680158) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 85222083657748) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 138549405024380) (lf 7305658333195195957270) (lf 96216999387271)) (node (lf 62126769446953) (lf 92368641327144) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564237461) (lf 92366493548584) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 1098968479434702884) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 878297595452440606) (lf 129757942218856) (lf 118208171548823)) (node (lf 12953526453) (lf 7895918115857467949080) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 8265006135112823734324) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 140750642962500) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3375433) (lf 7969732104954111623176) (lf 1335443)) (node (lf 10773348927599102173218) (lf 95665028186147) (lf 1153049060304551992) (lf 10773348927599102173218)) (node (lf 581699) (lf 783712102170083356) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140754333794312) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3473789) (lf 118756785979406) (lf 92918464454789)) (node (lf 128104447385737) (lf 123158389456992) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 7896071241543333707806) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 747682760361295894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940489) (lf 878297595049787416) (lf 101166210285606) (lf 9731940489)) (node (lf 64325255864341) (lf 1008901983707070510) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 963869287847215156) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 1130534359494672422) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 107212987826206) (lf 8707610890496253411364) (lf 31337759301641)) (node (lf 417835) (lf 1008900884732313624) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 900825483691229248) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 1130531064315183192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1098953083654111240) (lf 11074084997)) (node (lf 1368103) (lf 1008913530995081268) (lf 8707908145663846449220) (lf 1368103)) (node (lf 1630279) (lf 8265042150715703230492) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1062934733606715404) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 89620667826204) (lf 8781623034677966864398) (lf 2885804043)) (node (lf 130303739125925) (lf 1134990678645768216) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958087) (lf 1008893185466564638) (lf 1958087) (lf 1958087)) (node (lf 16040911023) (lf 16845832248) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 1134990677303123992) (lf 16375513136) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 109960827076680) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 123156845822028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224653501) (lf 138004547862576) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094446217) (lf 963862685005930536) (lf 1044926379994775590) (lf 101715094446217)) (node (lf 2056363) (lf 810731503327019032) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1135017065582264392) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 1071986464089030764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 8707836055084459556872) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 109956263641123) (lf 1153056757825585222) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 7084306415907579953182) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1130512367651176462) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 107215269789760) (lf 8560036929110215540756) (lf 95117487743109)) (node (lf 61027123601455) (lf 810734804009386014) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839151123) (lf 7379508369780556333096) (lf 5839151123) (lf 5839151123)) (node (lf 16577896691) (lf 16510050422) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 107212853313564) (lf 130855037943876) (lf 10537312389)) (node (lf 1107989974287270054) (lf 6198808653873847435288) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691792317210438467608) (lf 7896071250339426730030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 1130538758749208632) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 107214464712756) (lf 1153055656166457382) (lf 1286173)) (node (lf 16980091061) (lf 9298167903037351002136) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 698134917183275016) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 7305550239107557474312) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 107761266884616) (lf 1106053)) (node (lf 1335331) (lf 138550008840259) (lf 140753863868464) (lf 1335331)) (node (lf 1441187619047669808) (lf 9297915703657241051164) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 1130522262853320712) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 3252619) (lf 1153012773467504652) (lf 9740205143286557491204)) (node (lf 57727649128457) (lf 138546787221571) (lf 1153055660998295662) (lf 57727649128457)) (node (lf 14564270277) (lf 7895990176750040891422) (lf 14564270277) (lf 14564270277)) (node (lf 15906726091) (lf 882790749048438804) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 702645109250031640) (lf 91270471270436) (lf 11745239183)) (node (lf 1466419) (lf 105564660170816) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1008898683024703528) (lf 16443285653) (lf 16443285653)) (node (lf 7986896983) (lf 137999849750566) (lf 7986896983) (lf 7986896983))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 17181769832) (lf 10671546515)) (node (lf 12953526425) (lf 6641584554839210524696) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 8265042163909842763828) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 1044943975603830854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3539273) (lf 1153011673687425032) (lf 872488965)) (node (lf 99517413531813) (lf 1135002774548742190) (lf 9076897063737167347768) (lf 99517413531813)) (node (lf 1630403) (lf 9297942725255005323292) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 10403020812) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 3383707) (lf 135249460641806) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 702645114417414168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 900806791993557022) (lf 15772246155) (lf 15772246155)) (node (lf 138554371817644) (lf 891797948437413910) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5570207763) (lf 878307490654584856) (lf 127554489745446) (lf 5570207763)) (node (lf 101716973740197) (lf 900818891184865332) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 900825490133680192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862694456) (lf 140754334040102) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945329673) (lf 94569275613224) (lf 1153022670682914852) (lf 48929945329673)) (node (lf 1548467) (lf 7084333434206809341976) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 963875879145537600) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 1130537661385048152) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 7969876220142187741192) (lf 13221601413)) (node (lf 10847144907794660253730) (lf 900825483422752832) (lf 1153055658179723332) (lf 10847144907794660253730)) (node (lf 98531217821732469624815622) (lf 1008892084881031196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 140747891376140) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 86871082819614) (lf 1153052356020912142) (lf 11476787339)) (node (lf 130304812884109) (lf 783712106733486108) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 810742502201393192) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913457) (lf 13288128539) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 94568940011548) (lf 108863999754296) (lf 99516071190675)) (node (lf 12819308711) (lf 1135017066924834888) (lf 12819308711) (lf 12819308711)) (node (lf 9076798001593970114710) (lf 117659287814230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 17181925424) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828746454143238280) (lf 1008913530189774888) (lf 7969876236634862157862) (lf 828746454143238280)) (node (lf 4362575925) (lf 864774698855563288) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 9298167929425630068808) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 140754334613612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 8707908112678497615880) (lf 9597689991)) (node (lf 22542605918217) (lf 963880284506996808) (lf 1153049062452035672) (lf 22542605918217)) (node (lf 57729259970569) (lf 8264898036627138740254) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 1130531059349127182) (lf 7584161833) (lf 7584161833))) (node (node (lf 774698310208405636) (lf 13087408204) (lf 9076626827968315326484) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 963857191340261406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 810740299420041256) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 747687708499165220) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 118760544075846) (lf 1237015)) (node (lf 1107989973884518550) (lf 7084252369413516525592) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509769) (lf 900815588086579246) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 1130512371275055172) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020038606860) (lf 109962706837576) (lf 972885277557686320) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 6420178592157042720796) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 698139315229851656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195187) (lf 1152999579059339272) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 129751499767816) (lf 1597573)) (node (lf 417827) (lf 864786790262095907) (lf 1153030368606601272) (lf 417827)) (node (lf 106115624304824) (lf 900814493943660572) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130533257969762312) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152083657170948) (lf 3449251) (lf 7305739392490930634764) (lf 9740205152083657170948)) (node (lf 101716168335525) (lf 117655261069347) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 7084360459103108497438) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 1130522263658627092) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911367) (lf 878288798956634136) (lf 108862657576996) (lf 96217938911367)) (node (lf 12148170899) (lf 123156846215264) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070428668052) (lf 95669054963758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986913385) (lf 1130511269750145062) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 17181802604) (lf 118208171532423)) (node (lf 101716973658265) (lf 8264898033328603856920) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1008905279020564532) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 1071965573368102982) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 7969741112153366380552) (lf 1409392645)) (node (lf 99517413499013) (lf 900827139937992756) (lf 8560181070686570725444) (lf 99517413499013)) (node (lf 42336097181701) (lf 810733702350274588) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676933) (lf 85221546786828) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 1153012773601722382) (lf 6198790635083801870468)) (node (lf 7181033515) (lf 783709907710230552) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 9298059819944828796958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211051) (lf 11006148635) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 107212584878104) (lf 17181229094) (lf 12013707411)) (node (lf 134702591025317) (lf 98965711093812) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 105564659908672) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056435) (lf 138001863180336) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560988168) (lf 810740296400142376) (lf 9002902910864219226148) (lf 10330573028832560988168)) (node (lf 1564851) (lf 8264925054926368129048) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 8265105220901695832128) (lf 2072797) (lf 2072797)) (node (lf 3522845) (lf 1130533264412213352) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 1153029265873731592) (lf 7231862348606289805445)) (node (lf 11745435815) (lf 963875879145463872) (lf 9076770970644182138950) (lf 11745435815)) (node (lf 14430036103) (lf 963856089681149980) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 738675560569667598) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 11544060048) (lf 101165002326036) (lf 42333143932939)) (node (lf 1062952877763674252) (lf 85771571265564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 1008900885806055464) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662171696) (lf 14496784472) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12147925139) (lf 810737553593761820) (lf 130854232637496) (lf 12147925139)) (node (lf 16577405095) (lf 138548129792076) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348761) (lf 7084360467899201519662) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014103650366) (lf 1130512370469748792) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972878684850667656) (lf 1135014319756378152) (lf 8707836071577133973542) (lf 972878684850667656)) (node (lf 8389107765) (lf 9298059816646293913624) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1135024762163740748) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 140753461534830) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3359083) (lf 1153051256106614792) (lf 10134610055)) (node (lf 57727649128487) (lf 109958679560227) (lf 1153052360986968152) (lf 57727649128487)) (node (lf 12101532535098123534344) (lf 810742501530304542) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108608430249) (lf 1130537656418992142) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 123154966773795) (lf 107762206408726) (lf 1171471)) (node (lf 1071961176664260774) (lf 94569275457576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564352149) (lf 7896071247040891846696) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 1130511269615927332) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836371475) (lf 107212853608476) (lf 135253218738246) (lf 47830836371475)) (node (lf 4362543157) (lf 9297861658262689251352) (lf 4362543157) (lf 4362543157)) (node (lf 15101272217) (lf 963865983540887598) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 1130531062973005892) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 13087637580) (lf 140750642249776) (lf 990895282651873428)) (node (lf 516143) (lf 7895918118056491204636) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1130493675550572552) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 7305577260705321746440) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 17180983304) (lf 1597575)) (node (lf 1466531) (lf 1008901980485435427) (lf 9076770962947600744504) (lf 1466531)) (node (lf 140750441922744) (lf 94568469889052) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 1130537656016338952) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3375485) (lf 91268994875406) (lf 92919001325703)) (node (lf 128105521160359) (lf 1135024766928781398) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012041) (lf 810734801861902366) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429645) (lf 1071941933398343700) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6420178585566483398790) (lf 94568201084952) (lf 134151425392676) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 864786795630952494) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1135002775152721966) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 1044926383417786406) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 963877533244899358) (lf 17181868148) (lf 1253401)) (node (lf 499755) (lf 810742501127651352) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 963869283820683316) (lf 1663131) (lf 1663131)) (node (lf 3227925) (lf 1107994370387132486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 882780298319101960) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 963877534721294388) (lf 8560262135479863541828) (lf 8412526040113757855906)) (node (lf 11953940561512599404548) (lf 8265006121918684200988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1130512367516958732) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 123158389325859) (lf 1153029266276384782) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 83572548010008) (lf 15772000427) (lf 15772000427)) (node (lf 1663175) (lf 1134993975838081054) (lf 1663175) (lf 1663175)) (node (lf 7584210991) (lf 16845684774) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496403) (lf 1008889885857701912) (lf 14496235568) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 963875883037933632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1008916279237279816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585663037500) (lf 138003205521456) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119307280507029) (lf 900827139132686376) (lf 1153049058962374692) (lf 119307280507029)) (node (lf 1466539) (lf 7379508360984463310872) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9298167925027583557696) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 1130537662458789992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 8781541966586139164680) (lf 2617319431)) (node (lf 15503532199) (lf 105560632983587) (lf 8781713137456840015942) (lf 15503532199)) (node (lf 48933166964805) (lf 1134992876326748188) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130504671069667342) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 107214061830190) (lf 129752305074196) (lf 86321394720907)) (node (lf 26941189349415) (lf 1134992877669023772) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843345) (lf 7895990182247599030312) (lf 1843345) (lf 1843345)) (node (lf 7986913395) (lf 15838961772) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 878307490923020316) (lf 108864805060676) (lf 99516071190661)) (node (lf 12819161239) (lf 123154966904928) (lf 12819161239) (lf 12819161239)) (node (lf 6510288969) (lf 810743597954924590) (lf 6510288969) (lf 6510288969)) (node (lf 141304157438144) (lf 1071957876786708536) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1286299) (lf 107214062059566) (lf 1153049059096592422) (lf 1286299)) (node (lf 12953559197) (lf 1134990677303197720) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818524) (lf 1008923971792142422) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195179) (lf 140754334695542) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 9395634188) (lf 13355901063)) (node (lf 31339370061861) (lf 117653516156995) (lf 8781713156148537688168) (lf 31339370061861)) (node (lf 128106595147973) (lf 963864888861179934) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 9932333076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 9664593955) (lf 129752439291926) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 900812294115098664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 7896107275837910876200) (lf 14832836805) (lf 14832836805)) (node (lf 16980549861) (lf 1044925283906158628) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 756694358199435294) (lf 130856380121176) (lf 10268893331)) (node (lf 35737953443865) (lf 6641539518842936737816) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 9298122879135705120814) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 1098986071620747332) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777399830) (lf 123156845821987) (lf 1044953867785797680) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 774711505353768988) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 137997836484616) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 82472499068936) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 91268592222216) (lf 90117)) (node (lf 999903581552459926) (lf 13087637616) (lf 140753058463792) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 7895963154052764991516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 891797947497889800) (lf 1990891) (lf 1990891))) (node (node (lf 40133852209157) (lf 3375473) (lf 135249326424076) (lf 40133852209157)) (node (lf 57727112224777) (lf 123158389325900) (lf 1153056760107286632) (lf 57727112224777)) (node (lf 128107668906183) (lf 7084333437505344225310) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960491) (lf 137998641790996) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956871) (lf 138548129792067) (lf 140747555078166) (lf 9731956871)) (node (lf 1369129474381430824) (lf 1134999474738790440) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443449493) (lf 1134999473396219944) (lf 16443449493) (lf 16443449493)) (node (lf 974963) (lf 1107975678689460260) (lf 974963) (lf 974963))) (node (node (lf 10268893319) (lf 810737553727979550) (lf 130857453863016) (lf 10268893319)) (node (lf 12416622761) (lf 8264852997332330070040) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 864790092018352180) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 140754334285892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3424585) (lf 8707601867903835865096) (lf 1597587)) (node (lf 10773348921001831055364) (lf 95668451278894) (lf 9003074058645175894072) (lf 10773348921001831055364)) (node (lf 614467) (lf 7895990175650529263644) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 698136016963354636) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3506557) (lf 127552879132686) (lf 110510650499205)) (node (lf 128105521160329) (lf 1135030259721961539) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167996939) (lf 8265006123018195828766) (lf 5167996939) (lf 5167996939)) (node (lf 138554371817700) (lf 1130494776001740822) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79724123619464) (lf 810737553325326360) (lf 107763280150566) (lf 79724123619464)) (node (lf 64324987297813) (lf 95667176210478) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1008905284121002036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 1098969578946330662) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346057) (lf 1134996726899245086) (lf 1153012775078117412) (lf 48929945346057)) (node (lf 417819) (lf 94568201453592) (lf 417819) (lf 417819)) (node (lf 6510321693) (lf 8265042170506912530496) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 1130533263338471512) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 140746615554056) (lf 13221568645)) (node (lf 56628003282983) (lf 1135006073083625524) (lf 1153049061109858372) (lf 56628003282983)) (node (lf 56630687899719) (lf 900805694897848348) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 85771571191836) (lf 1153040261392826382) (lf 9597722763)) (node (lf 103915460010125) (lf 711654512695427100) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630351) (lf 9298167906335885885470) (lf 1630351) (lf 1630351)) (node (lf 131407344877742) (lf 13153894427) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83417800140907063963435012) (lf 734173611149213724) (lf 16509747248) (lf 83417800140907063963435012)) (node (lf 12416606375) (lf 963880281084444744) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061571222) (lf 11543642188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 130852286480432) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119307280490633) (lf 1008898681950502947) (lf 140748628820006) (lf 119307280490633)) (node (lf 2056347) (lf 864774696439644184) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 8265105225299742343240) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1130534364192292972) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 8781623031379431981064) (lf 2617434119)) (node (lf 1384489) (lf 109956263641155) (lf 8707908156658962727000) (lf 1384489)) (node (lf 57729259986953) (lf 7379454321087469649950) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 972862741193359374) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 109960827043907) (lf 1044916484390125588) (lf 95118293082253)) (node (lf 61026184060943) (lf 864777999537930270) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469747699730) (lf 810740297004122152) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 16846340214) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 963859940924637212) (lf 134153572876356) (lf 12147990677)) (node (lf 1107989974287270038) (lf 774704908015468568) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272279) (lf 8265006131814288850990) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 140749837656120) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 105564660326464) (lf 882806686598234160) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 1134990677303492632) (lf 12684992669) (lf 12684992669)) (node (lf 15101305049) (lf 1130480481410842632) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 8707502788712033533960) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 108860778528776) (lf 1138821)) (node (lf 303139) (lf 138551552737404) (lf 8781532985775163473976) (lf 303139)) (node (lf 1441187618913452080) (lf 783720903631814684) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 1044920334828765192) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152082650513412) (lf 3375481) (lf 828739301008605196) (lf 9740205152082650513412)) (node (lf 57728185999369) (lf 138551552344140) (lf 1153056760912593012) (lf 57728185999369)) (node (lf 15638012101) (lf 8264925058224903012382) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 1130511268542185492) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 878287699444989976) (lf 11006246948) (lf 96217938911371)) (node (lf 7717953587) (lf 109962706681928) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269854691524) (lf 9298167911833444024360) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577880279) (lf 828753601303609382) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 864777994370547742) (lf 130857722298476) (lf 118208171532435)) (node (lf 12416524441) (lf 7084306412609045069848) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 900818889037381684) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 1130531063107223622) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 747672308155727880) (lf 1409359877)) (node (lf 95119098552453) (lf 1135002771931029550) (lf 1153055657374416952) (lf 95119098552453)) (node (lf 1663171) (lf 810733699934355484) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 738675560435449868) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3408255) (lf 17181032462) (lf 110511187435657)) (node (lf 1044936279962468488) (lf 711652313672171544) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 7896107270340352737310) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 972862741730230294) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422740499) (lf 900803493190197272) (lf 130853024677926) (lf 3422740499)) (node (lf 103916265447589) (lf 98965710798900) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 105564659613760) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338057388088) (lf 101165472088112) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846101) (lf 107213927809064) (lf 1153029267752779812) (lf 48932092846101)) (node (lf 1548459) (lf 7379481339386699038744) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1008911876090331200) (lf 1843421) (lf 1843421)) (node (lf 3440925) (lf 1130538760896692312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8560172030501967134728) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 900827140743299136) (lf 8560262136579375169606) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 85769423781916) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 698139315632504846) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 107212988088350) (lf 82473304375316) (lf 13624270987)) (node (lf 846771849111306380) (lf 810733704497758236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 900814494748966952) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 13288824902) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 107213927710748) (lf 118759604551736) (lf 10268876947)) (node (lf 12819308695) (lf 117657408553036) (lf 12819308695) (lf 12819308695)) (node (lf 1777753) (lf 1135024765385277526) (lf 1777753) (lf 1777753)) (node (lf 210014640652382) (lf 882806692436803640) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972861642219094152) (lf 92369916395560) (lf 1153029267886997542) (lf 972861642219094152)) (node (lf 4362575901) (lf 9298023787849274884120) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1135017065582559304) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 1130537662861443182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 1153049057083326472) (lf 10134560903)) (node (lf 57727112241189) (lf 1008916274136809507) (lf 8781713147352444665944) (lf 57727112241189)) (node (lf 57730333745161) (lf 756691606333358110) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 1062934733740933134) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774704907479523466) (lf 117657408552995) (lf 1153040261795479572) (lf 774704907479523466)) (node (lf 91277957943850287122169870) (lf 1008893187614048286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 9297969753449839362088) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 90170355744804) (lf 8389566579) (lf 8389566579))) (node (node (lf 17044108140563) (lf 1008892084880957468) (lf 127556637229126) (lf 17044108140563)) (node (lf 1515577) (lf 702645109854011416) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 8265042160611307880494) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 972885282054144068) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 109964250415176) (lf 1044942872669356080) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 6641539521041959993372) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 698140414741495816) (lf 843877) (lf 843877)) (node (lf 3277107) (lf 81372987424776) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 130851011411976) (lf 1138823)) (node (lf 1351843) (lf 900827139535339566) (lf 8560262128882793775160) (lf 1351843)) (node (lf 1153027620231151800) (lf 94568469594140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3506553) (lf 7969822179145682452492) (lf 84122371432583)) (node (lf 92919941079177) (lf 117660831318102) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 7379508364282998194206) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 1044920335634071572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480967) (lf 756694357796782104) (lf 118758262374436) (lf 10671480967)) (node (lf 1466515) (lf 11543904368) (lf 1466515) (lf 1466515)) (node (lf 1098999269451923604) (lf 963865989312331822) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913369) (lf 891803996086911014) (lf 7986913369) (lf 7986913369))) (node (node (lf 14429708439) (lf 86866519416862) (lf 135255903092846) (lf 14429708439)) (node (lf 106115288604825) (lf 756688307798474776) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 98963563315252) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 1130534361642156102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 8707610875103090622472) (lf 2483134469)) (node (lf 125906229502117) (lf 98961147322420) (lf 8707755023276515573828) (lf 125906229502117)) (node (lf 55530505150469) (lf 7379562406379015110684) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906676901) (lf 828747552983023628) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 972855590743572494) (lf 7379382255801213173892)) (node (lf 10994736874783047434250) (lf 810731505474502680) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249052438445024641036) (lf 963857187447865374) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856929839) (lf 11007123492) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 963853888912908312) (lf 12348489776) (lf 14161207443)) (node (lf 134702591025301) (lf 1135006071808557108) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1135012670757371968) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 108862053597232) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560971784) (lf 864783498371137576) (lf 1153030367264423972) (lf 10330573028832560971784)) (node (lf 1564843) (lf 783709905562746904) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 963875880890449984) (lf 1810589) (lf 1810589)) (node (lf 3359007) (lf 1071984265065775208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3473761) (lf 7969885227341442498568) (lf 1105927)) (node (lf 96218610196615) (lf 963877535526600768) (lf 1153040265150922822) (lf 96218610196615)) (node (lf 15503777927) (lf 9298122869240100470812) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 747682759824424974) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 13087637648) (lf 107762072190996) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 963856091828633628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 94569275195432) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662138928) (lf 16846094424) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 86321931657349) (lf 878300893853155356) (lf 134152767569976) (lf 86321931657349)) (node (lf 16577405079) (lf 1008923973939626070) (lf 16577405079) (lf 16577405079)) (node (lf 5973401673) (lf 810743595539005486) (lf 5973401673) (lf 5973401673)) (node (lf 141304224555201) (lf 1130522266074546232) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684850651272) (lf 95669054717987) (lf 8781623047872106397734) (lf 972878684850651272)) (node (lf 8389107741) (lf 963853888912982040) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 123152819290188) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 140754334629998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 9003083039456151584776) (lf 11208351879)) (node (lf 31338833174537) (lf 109964249923656) (lf 9076897081329353392216) (lf 31338833174537)) (node (lf 12101532535098123517960) (lf 864785697058848798) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108474212521) (lf 1107970730014720014) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603750411) (lf 123156242235488) (lf 108861718052886) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 783718703803252776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443400389) (lf 8265006128515753967656) (lf 16443400389) (lf 16443400389)) (node (lf 7852564533) (lf 891802896575283236) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836371463) (lf 1134996726765027356) (lf 17181491270) (lf 47830836371463)) (node (lf 31339638497305) (lf 6198817661073102192664) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 1008901980485681198) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 1062957274601717828) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 117659288232022) (lf 972886377069330480) (lf 990895282651873420)) (node (lf 516127) (lf 8264852999531353325596) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 747682759421771784) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 8707529810309797806088) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 6125057697579801018376) (lf 1204363)) (node (lf 1351717) (lf 1008901984982138926) (lf 1153040264211398712) (lf 1351717)) (node (lf 140750441906360) (lf 1135001674567352348) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1107970729612066824) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3391869) (lf 9529851918) (lf 110511187370119)) (node (lf 128104447402121) (lf 123152819290147) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9297969747952281223198) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788193594314408036) (lf 1130538756333289492) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 107213927677976) (lf 135250937036836) (lf 79724190736521)) (node (lf 64324987412517) (lf 900815592649981998) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 864790096044884020) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 1130531060959739942) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 1008893184392323102) (lf 17181884534) (lf 13745439023113)) (node (lf 499739) (lf 864785696656195608) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 9298122882434240004148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 1130538759688732742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 891787497708060680) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1008905279020367907) (lf 8707836088069808390212) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 864776897878818844) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 972862741059141644) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 89620399390744) (lf 7969885230639977381902) (lf 7379454317793767399556)) (node (lf 11745452171) (lf 963853892805378072) (lf 11745452171) (lf 11745452171)) (node (lf 1958091) (lf 8265105202209998159902) (lf 1958091) (lf 1958091)) (node (lf 7449927727) (lf 1269808) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 1008913529116033048) (lf 15570108464) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 1008911879311720512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 109962706419784) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585662906428) (lf 127553751547952) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094462601) (lf 92364077334563) (lf 1153051257985663012) (lf 101715094462601)) (node (lf 1466523) (lf 810731500911099928) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1135012667536048192) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 1108013062084804712) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 9002902895471056437256) (lf 4764803079)) (node (lf 127004935774343) (lf 1135012670153392192) (lf 1153051260267364422) (lf 127004935774343)) (node (lf 57729259987013) (lf 774711505487986718) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 882790748645785614) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 107214464483380) (lf 135249863294996) (lf 95117487743115)) (node (lf 26941189349391) (lf 756691608480841758) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101141137) (lf 8264925063722461151272) (lf 15101141137) (lf 15101141137)) (node (lf 7852679251) (lf 15973179502) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 900805692213452828) (lf 118760409858116) (lf 10268876933)) (node (lf 16577454247) (lf 1135030261064368224) (lf 16577454247) (lf 16577454247)) (node (lf 53332287234073) (lf 9297969756748374245422) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304157438144) (lf 1130534360702631992) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302683) (lf 98967589650467) (lf 8781713119864653971494) (lf 1302683)) (node (lf 16980123837) (lf 963853890657894424) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 9298167937122211463254) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244331) (lf 5460875831733246869512) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 107761535320076) (lf 13356032135)) (node (lf 26940786647049) (lf 117660831105100) (lf 9003074085033454960744) (lf 26940786647049)) (node (lf 110514274869385) (lf 1008900885134966814) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 10403086356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 10939924592) (lf 134150485868566) (lf 96216999387275)) (node (lf 35737416622121) (lf 92368641032232) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482329) (lf 8265042157312772997160) (lf 16443482329) (lf 16443482329)) (node (lf 139104664461493) (lf 1062939682415673380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 94568940027934) (lf 134154915053656) (lf 118207768879251)) (node (lf 4362543145) (lf 7084261376612771282968) (lf 4362543145) (lf 4362543145)) (node (lf 778315) (lf 1008901981559586862) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 1130537660042870852) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399822) (lf 123156846370912) (lf 1062968266563715120) (lf 10551960982613777399822)) (node (lf 1564847) (lf 6641584557038233780252) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 828747552714588168) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 6124994647185017716744) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 9127198728) (lf 90119)) (node (lf 999903581552459918) (lf 138550008840227) (lf 140753326932016) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 8264898035527627112476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3457393) (lf 17181016076) (lf 40134926082057)) (node (lf 31339370061833) (lf 7516815427) (lf 1153052362329145452) (lf 31339370061833)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 13355938164705535279146) (lf 828747553519894548) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 96217938927759) (lf 138551552508028) (lf 1153030366324899862) (lf 96217938927759)) (node (lf 11216124835161333678120) (lf 95669055520814) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482309) (lf 8265105207707556298792) (lf 16443482309) (lf 16443482309)) (node (lf 974951) (lf 140748495478820) (lf 974951) (lf 974951))) (node (node (lf 118207768879239) (lf 810734798842003486) (lf 134155988795496) (lf 118207768879239)) (node (lf 12416622745) (lf 711652311524687896) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 900818886621462580) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 972886381565771846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 8781388844198808289288) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 95665028358190) (lf 1153051259327840312) (lf 88255274414891845003001860)) (node (lf 680003) (lf 8264925057125391384604) (lf 680003) (lf 680003)) (node (lf 107598678076773038304034852) (lf 698139315498287116) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 92919001325701) (lf 3539325) (lf 129751902421006) (lf 92919001325701)) (node (lf 828755251310133384) (lf 1135030264486920288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925323) (lf 864777997390446622) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 85222217875478) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 878300893584719896) (lf 108862791794726) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1135002773273673774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 98967590142004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825560) (lf 1130537658029604902) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846103) (lf 1134993975838007326) (lf 1044925280483147812) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 1135001674298916888) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369933) (lf 900825486107148352) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 1071975468972752984) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 1153022668803866632) (lf 10000375941)) (node (lf 56627600613383) (lf 1135006070465912884) (lf 1153051260133146692) (lf 56627600613383)) (node (lf 12027664485213765386246) (lf 9298059818845317169180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1098963530625744908) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 107212853870620) (lf 8707908115977032499214) (lf 11476770955)) (node (lf 130304812884133) (lf 756690508969213980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958111) (lf 1134993975838375966) (lf 1958111) (lf 1958111)) (node (lf 62129856946281) (lf 13154607172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836929063844724740) (lf 711654507528044572) (lf 2097200) (lf 10182836929063844724740)) (node (lf 12416606359) (lf 1008916277358231624) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 138550008840268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 138005084799024) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007061) (lf 1008898686447255592) (lf 1153022670817132582) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 7896071238244798824472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 9298122893429356281928) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1099008061853302892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 9076770936559321677832) (lf 4764917767)) (node (lf 26940786663461) (lf 109964249628744) (lf 9003056061838852423768) (lf 26940786663461)) (node (lf 57730333745221) (lf 756691603917439006) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 1130522263255973902) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293049477) (lf 109964250185800) (lf 1098959680723877908) (lf 95118293049477)) (node (lf 61026049810447) (lf 900806796556959774) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761491) (lf 7896017203845363302440) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 2097307) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 963856087936163868) (lf 135253084520516) (lf 12147925125)) (node (lf 1107986675349635222) (lf 6420169582758764707864) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 864786793483468846) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 140754334187576) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 105564659540032) (lf 140749836845104) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 6198817663272125448220) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 698136016694919176) (lf 17248821469) (lf 17248821469)) (node (lf 3244337) (lf 8781289765007005958152) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 118756383326216) (lf 1204357)) (node (lf 319523) (lf 810743593928343587) (lf 1153029269094957112) (lf 319523)) (node (lf 141300197744825) (lf 810742501396086812) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1130531058946473992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 972854491231944716) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582308) (lf 1008923970718318659) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13490495625) (lf 783713204097630238) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 891797948303196180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 734173610880778264) (lf 101166076067876) (lf 10671480971)) (node (lf 11289920812058490978322) (lf 11543904332) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 990910679371776148) (lf 810743601981456430) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577781975) (lf 1130504672680280102) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 134156257230956) (lf 14429642899)) (node (lf 106115288703145) (lf 7379454317788934766616) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 9298059832039456702516) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 1062958374113345606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 7231871349203642138632) (lf 2483101701)) (node (lf 125905692598437) (lf 864790095440904244) (lf 1153056756886061112) (lf 125905692598437)) (node (lf 1728707) (lf 7896017197248293535772) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 747682759690207244) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3441023) (lf 1153011674090078222) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 756688309945958424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 8265042151815214858270) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554371768492) (lf 1044920335768289302) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570224147) (lf 900827138058944536) (lf 134151559610406) (lf 5570224147)) (node (lf 134702859493557) (lf 963869285968166964) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881991) (lf 963875884916981824) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693417238545760312) (lf 138001057775664) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846089) (lf 783718705078321192) (lf 7969885242734605287460) (lf 48932092846089)) (node (lf 1548443) (lf 783709903146827800) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 105560633081920) (lf 16980386013) (lf 16980386013)) (node (lf 3473693) (lf 140751985139800) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8707745983091911983112) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 105558217089088) (lf 8707836089169320017990) (lf 10847144904496058220550)) (node (lf 118210990497927) (lf 1134992876326453276) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 698140415144149006) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 92369916657704) (lf 1153003977911222292) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 864776900026302492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845511) (lf 94569274900520) (lf 16040845511) (lf 16040845511)) (node (lf 1657386792662171752) (lf 16845946950) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 127555697705016) (lf 99516339626131)) (node (lf 16577454265) (lf 123154966773836) (lf 16577454265) (lf 16577454265)) (node (lf 53332287348809) (lf 123156845953120) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652350) (lf 1130511270958104632) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972878684850667668) (lf 107213658914856) (lf 7969885243834116915238) (lf 972878684850667668)) (node (lf 8389140541) (lf 900803493458673688) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 1008923970718318668) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 1108016360619688046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8781713103371979554824) (lf 11208302727)) (node (lf 31339370061863) (lf 1008916274136809539) (lf 9003074076237361938520) (lf 31339370061863)) (node (lf 12101532535098123534404) (lf 9297915704756752678942) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047028777) (lf 1071941932995690510) (lf 7047028777) (lf 7047028777))) (node (node (lf 774704907278172292) (lf 117657408553027) (lf 8707908119275567382548) (lf 774704907278172292)) (node (lf 131403384938639) (lf 86871083188254) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 7379562412976084877352) (lf 14564352197) (lf 14564352197)) (node (lf 7852679221) (lf 828752501791981604) (lf 7852679221) (lf 7852679221))) (node (node (lf 17044108140551) (lf 1008913529384468508) (lf 129755660517446) (lf 17044108140551)) (node (lf 35737953542185) (lf 8264843990133075312664) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441666201) (lf 900815590502498350) (lf 119311441666201) (lf 119311441666201)) (node (lf 3293443) (lf 1130522266879852612) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 11543347235) (lf 1062957271447273520) (lf 846763051944411276)) (node (lf 532543) (lf 7084261378811794538524) (lf 532543) (lf 532543)) (node (lf 876645) (lf 10402988040) (lf 876645) (lf 876645)) (node (lf 3309875) (lf 6051198663690790535176) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 134149546344456) (lf 1204359)) (node (lf 1368227) (lf 963865983540813870) (lf 8707836081472738623544) (lf 1368227)) (node (lf 1153027620231151800) (lf 963864888726962204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130534357481406472) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 3187075) (lf 1153040261258608652) (lf 92918464454791)) (node (lf 128104447402149) (lf 1135024764781297750) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143177) (lf 810734799445983262) (lf 15638143177) (lf 15638143177)) (node (lf 62129722662989) (lf 1130531059751780372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222791) (lf 94568200822808) (lf 127554355527716) (lf 11745222791)) (node (lf 1990835) (lf 138550009004156) (lf 1990835) (lf 1990835)) (node (lf 1098999269854576788) (lf 1008901985586118702) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913337) (lf 1130512369261789222) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429642887) (lf 107212987531294) (lf 17181818990) (lf 14429642887)) (node (lf 864792845361676440) (lf 9297915701458217795608) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 1135006070465986612) (lf 1728667) (lf 1728667)) (node (lf 3326223) (lf 1098987171132375110) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 9002758780282980319240) (lf 4630618117)) (node (lf 125905692565637) (lf 963869287243235380) (lf 8781541999571487998020) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 864776895462899740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 882790748511567884) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 98966985793588) (lf 140747018207246) (lf 7379454313395251101828)) (node (lf 11745468587) (lf 864774701003046936) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153036) (lf 1008893184392658974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211047) (lf 16845668388) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 963877532842246168) (lf 13153894448) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 900825488254632000) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 109962706124872) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 138001997414448) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 900812289282998307) (lf 8707836070477622345764) (lf 84122774184073)) (node (lf 1564827) (lf 9297942723055982067736) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 9298122889031309770816) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 1130534363923857512) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 8560181037701221892104) (lf 1006706695)) (node (lf 127005338443943) (lf 1008911876090257472) (lf 8707908146763358076998) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1008892085954936860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1130494775464869902) (lf 15638257831) (lf 15638257831))) (node (node (lf 1206980094170578948) (lf 95668451541038) (lf 118757188632596) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 1008892088102420508) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843401) (lf 1135001675372658728) (lf 1843401) (lf 1843401)) (node (lf 1657386792527921200) (lf 15570526312) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 99516339658901) (lf 864780749122306076) (lf 135252279214136) (lf 99516339658901)) (node (lf 12013854871) (lf 117657408766038) (lf 12013854871) (lf 12013854871)) (node (lf 48934106505241) (lf 7896017207143898185774) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249042656) (lf 1044936279022436408) (lf 17249042656) (lf 17249042656))) (node (node (lf 237595) (lf 95669055676462) (lf 1153040263003439142) (lf 237595)) (node (lf 12953559221) (lf 1008889885857775640) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 1135030259721961548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424553) (lf 1130538762775740532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 1153052355618258952) (lf 13355835527)) (node (lf 57728185999399) (lf 1135017065582231619) (lf 1153055659521900632) (lf 57728185999399)) (node (lf 13490512069) (lf 900814494077878302) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 698140415546802196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603750407) (lf 123154966773827) (lf 118757322850326) (lf 25840603750407)) (node (lf 1071961176664260750) (lf 810740301567524904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14161584277) (lf 864783494948585512) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 1130512369127571492) (lf 16980549875) (lf 16980549875))) (node (node (lf 10256777027746147745798) (lf 1134992876326379548) (lf 127557845188696) (lf 10256777027746147745798)) (node (lf 3825639465) (lf 774706007527112728) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905540248) (lf 1135002771931103278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 1130533261996294212) (lf 3482023) (lf 3482023))) (node (node (lf 8117414155484147122316) (lf 117659287601219) (lf 1044943972181000240) (lf 8117414155484147122316)) (node (lf 1581247) (lf 711654510547943452) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1130494775062216712) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 8781316786604770230280) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 738665108900970504) (lf 1335435)) (node (lf 55528894275589) (lf 1008901980485607470) (lf 9003056044246666379320) (lf 55528894275589)) (node (lf 1597507) (lf 6641611578635998052380) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130538755527983112) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3416479) (lf 107761669537806) (lf 110512261111943)) (node (lf 101716168319113) (lf 123156241973344) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 7379562407478526738462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144652) (lf 140754333892628) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956877) (lf 783709901133471768) (lf 17181212708) (lf 9731956877)) (node (lf 31339638464533) (lf 95667175915566) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 900818893063913524) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 1062940781927301158) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 1008893184392585246) (lf 747687701318516772) (lf 31337759301653)) (node (lf 516147) (lf 94568201158680) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1008905280094470196) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 140754334302278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 972852292208689160) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 1008905283517022260) (lf 8781623064364780814404) (lf 8412526037914533249156)) (node (lf 15369543813) (lf 9298023790048298139676) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 1044920335097200652) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 83572547936280) (lf 1153030365788028942) (lf 1138699)) (node (lf 15772016811) (lf 1008889889079164952) (lf 15772016811) (lf 15772016811)) (node (lf 1663119) (lf 963857189192777758) (lf 1663119) (lf 1663119)) (node (lf 13503521126143666995246) (lf 2056240) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15944596496389) (lf 89620399128600) (lf 15838576688) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 105562780860480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1135017068803883080) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585126035516) (lf 138004279394352) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280507017) (lf 92364077555752) (lf 1153052357497307172) (lf 119307280507017)) (node (lf 2056371) (lf 7896017195049270280216) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1008916274136842312) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 140753058881640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1153030365385375752) (lf 1543626759)) (node (lf 11745419399) (lf 1135012667535679552) (lf 1153052359779008582) (lf 11745419399)) (node (lf 40136939708425) (lf 6420223629252828135454) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130511268139532302) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 105564056191040) (lf 17181081620) (lf 95118293049483)) (node (lf 26941189316623) (lf 94568604368926) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034024080) (lf 783718701655769128) (lf 15034024080) (lf 15034024080)) (node (lf 7852679219) (lf 16846274670) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147957909) (lf 900827138327379996) (lf 127556503011396) (lf 12147957909)) (node (lf 16577257623) (lf 138548129792112) (lf 16577257623) (lf 16577257623)) (node (lf 6510288921) (lf 7379562416274619760686) (lf 6510288921) (lf 6510288921)) (node (lf 17248813248) (lf 1098979474550980664) (lf 17248813248) (lf 17248813248))) (node (node (lf 1269907) (lf 98967590559796) (lf 1153051258119880742) (lf 1269907)) (node (lf 12685058221) (lf 9298122867041077215256) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802136) (lf 1135024762163953750) (lf 193520556802136) (lf 193520556802136)) (node (lf 3359023) (lf 6051171642093026263048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3244399) (lf 108861046964236) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 123151745384483) (lf 1153051262549065832) (lf 57727649128485)) (node (lf 14564270279) (lf 94568604106782) (lf 14564270279) (lf 14564270279)) (node (lf 128108541313192) (lf 738675560972320788) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9731956875) (lf 9664593987) (lf 135249997512726) (lf 9731956875)) (node (lf 62125695688745) (lf 963862688898400296) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 900812291967615016) (lf 14832836757) (lf 14832836757)) (node (lf 16980549813) (lf 1130533259848810532) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421443301511) (lf 94568603738142) (lf 135254426697816) (lf 87421443301511)) (node (lf 4362543129) (lf 7379409281792660979736) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 9298167915131978907694) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 1107993270875504708) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572064459407374) (lf 123156845822019) (lf 1071975465952673840) (lf 86441664369572064459407374)) (node (lf 1564831) (lf 7084306414808068325404) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 1130504670667014152) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 7305586267904576503816) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 101164197019656) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 138550009159804) (lf 140753461166128) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 756690506821730332) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 972862740790706184) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098481635332) (lf 3482023) (lf 1153011673955860492) (lf 9740061028098481635332)) (node (lf 57728186064937) (lf 138549404860492) (lf 1153055660864077932) (lf 57728186064937)) (node (lf 128106595147913) (lf 783713201681711134) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1130504671472320532) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671497359) (lf 734172511369134104) (lf 1153040261929697302) (lf 10671497359)) (node (lf 1369155862660497448) (lf 98967590404148) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14832672917) (lf 9298122875837170237480) (lf 14832672917) (lf 14832672917)) (node (lf 974935) (lf 91269867372582) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 878300893987373086) (lf 135255500439656) (lf 14429659287)) (node (lf 12953526441) (lf 9297870665461944008728) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 7896107282434980642868) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 1130522267014070342) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3490121) (lf 9002749773083725561864) (lf 1089541)) (node (lf 10773348927598900822020) (lf 107214061568046) (lf 1153052358839484472) (lf 10773348927598900822020)) (node (lf 1614019) (lf 783712104586002460) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 698140415009931276) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3359103) (lf 130851414065166) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 138549404860528) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663115) (lf 9298023791147809767454) (lf 1663115) (lf 1663115)) (node (lf 130307833233580) (lf 882790749182656534) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 864780748853870616) (lf 118758396592166) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 864790094165835828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 1135006073687605300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862825528) (lf 1130538757541249062) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 8781478931584518651940) (lf 31337759285257)) (node (lf 1564861) (lf 6641611576436974796824) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 9298059838636526469184) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 1130534362850115672) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 7305793433487435923464) (lf 11074117765)) (node (lf 10846892702916925472774) (lf 1135014320561684532) (lf 1153052359644790852) (lf 10846892702916925472774)) (node (lf 12027736542807803314182) (lf 963856087936237596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1107970729880502284) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 89620802043934) (lf 1153051256509267982) (lf 13624254603)) (node (lf 130303739076749) (lf 94568470151196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 783720904437121064) (lf 1958031) (lf 1958031)) (node (lf 62129856946225) (lf 16845930564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 756694358065217564) (lf 107764488110136) (lf 86321931657363)) (node (lf 16577405107) (lf 109960827371592) (lf 16577405107) (lf 16577405107)) (node (lf 9076798002144061472918) (lf 1008923975818674262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 138005219033136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007049) (lf 1008898681950724136) (lf 7305793449980110340134) (lf 119309428007049)) (node (lf 1548349) (lf 8265006119719660945432) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1008916275210747976) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 1130537662727225452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3457381) (lf 1153040260990173192) (lf 4765048839)) (node (lf 31338833174565) (lf 963880277192015939) (lf 9076843038133824847960) (lf 31338833174565)) (node (lf 48933166948361) (lf 7895963155152276619294) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1044920335231418382) (lf 7584161865) (lf 7584161865))) (node (node (lf 702640716170477700) (lf 9664299075) (lf 8781478922788425629716) (lf 702640716170477700)) (node (lf 61026049777679) (lf 86871082893342) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 8264952085320225423400) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 2097403) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 17181474884) (lf 6641530511650192507012)) (node (lf 1107989974287171734) (lf 6641530511643681980440) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564384921) (lf 9298023799943902789678) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 891820488761327684) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606868) (lf 109962706092067) (lf 891820483057057840) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 774706007795548188) (lf 16980091037) (lf 16980091037)) (node (lf 17248821465) (lf 1130481580922486792) (lf 17248821465) (lf 17248821465)) (node (lf 3309873) (lf 9002650693891923230728) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 127552476479496) (lf 1335429)) (node (lf 352291) (lf 810743601377476654) (lf 8560181064089500958776) (lf 352291)) (node (lf 141300197728441) (lf 864785696924631068) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1062934733338279944) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152083657170950) (lf 3424633) (lf 140746883989516) (lf 9740205152083657170950)) (node (lf 89464347826477860678565896) (lf 1008923977362178134) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 9297942726354516951070) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1130512368053829652) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 711652308504789016) (lf 107763145932836) (lf 11745222795)) (node (lf 1482931) (lf 117659288076374) (lf 1482931) (lf 1482931)) (node (lf 1098999269854691476) (lf 864786797510000686) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805928259798) (lf 882796796832153638) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546503) (lf 900806791725080606) (lf 135255768875116) (lf 10671546503)) (node (lf 106115288703129) (lf 756688305382555672) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 963869282075770932) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 1130533262130511942) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 7305658325498614562824) (lf 4630585349)) (node (lf 99517145063557) (lf 878307492533633076) (lf 7969885260326791331908) (lf 99517145063557)) (node (lf 1613893) (lf 8264952078723155656732) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1130494775330652172) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 3473791) (lf 7969741115451901263886) (lf 110512261243017)) (node (lf 1400875) (lf 94568201715736) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 900806794409476126) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 1071941933532561430) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 83567984533528) (lf 135251071254566) (lf 10134659219)) (node (lf 101716973625493) (lf 1008905282241953844) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1008911881190768704) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 107762541953072) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560988180) (lf 810740295393411107) (lf 8781541981979301953572) (lf 10330573028832560988180)) (node (lf 2056381) (lf 7895990173451506008088) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1135012667535753280) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 1062977065811017832) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 8781532959386884407304) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 107215269232704) (lf 8781623065464292442182) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 8265105201110486532124) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 10403037198) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 11543904291) (lf 9932505108) (lf 1155085)) (node (lf 1062944631225090188) (lf 900805697045331996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 963864889532268584) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510992432) (lf 14496235547) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537312403) (lf 783712101566103580) (lf 129754720993336) (lf 10537312403)) (node (lf 12416508055) (lf 9664593996) (lf 12416508055) (lf 12416508055)) (node (lf 6510288983) (lf 1135030262943416416) (lf 6510288983) (lf 6510288983)) (node (lf 210014640521278) (lf 891813891691561016) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7969822186296669536392) (lf 1134999476013858856) (lf 1153030367398641702) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 7896107267041817853976) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 117655261069388) (lf 1826975) (lf 1826975)) (node (lf 3260711) (lf 1130538762373087342) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 9003074032256896827400) (lf 13355786375)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 1153051261475323992) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 783720903766032414) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 1130534357884059662) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774704907479523460) (lf 117660831580246) (lf 1153049057888632852) (lf 774704907479523460)) (node (lf 855780147877691534) (lf 1134993977180651550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449555) (lf 864783492532666408) (lf 16443449555) (lf 16443449555)) (node (lf 8389566565) (lf 882795697320525860) (lf 8389566565) (lf 8389566565))) (node (node (lf 47830836387863) (lf 89620667564060) (lf 134153707094086) (lf 47830836387863)) (node (lf 35737953542169) (lf 702645112269930520) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272265) (lf 9298059828740921819182) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 1044942876092203076) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 11544059980) (lf 1098986069003108400) (lf 990878240020267148)) (node (lf 4228243487) (lf 711654508132024348) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 738675560167014408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 6124985639985762959368) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 135249057988616) (lf 1335431)) (node (lf 1400995) (lf 963877534318641198) (lf 9002983986652628320312) (lf 1400995)) (node (lf 140750441922748) (lf 1008900885000749084) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1098963530357309448) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3219847) (lf 1153052355886694412) (lf 110510650499207)) (node (lf 101716168335497) (lf 1135024762163740739) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270217) (lf 8264952079822667284510) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 1130533258775068692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745353871) (lf 94568939978776) (lf 129753378816036) (lf 11745353871)) (node (lf 1482805) (lf 810743600102408238) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 95669055258670) (lf 1761367) (lf 1761367)) (node (lf 7986815065) (lf 1130522264866586662) (lf 7986815065) (lf 7986815065))) (node (node (lf 7895918115861830975622) (lf 963857187447791646) (lf 135256305746036) (lf 7895918115861830975622)) (node (lf 516157) (lf 783720903363379224) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 8265105214304626065460) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 1130537660177088582) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1153012773199069192) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 963869282075697204) (lf 1153030369411907652) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 7896071240443822080028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 891797947766325260) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 109964249595939) (lf 1153022669206519822) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 900803498022076440) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 86868935409694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856897071) (lf 11141341222) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 1008889885857439768) (lf 13288128560) (lf 1220629)) (node (lf 6936804533563976614036) (lf 105562780565568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 963880282963492936) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585663037532) (lf 118757658394672) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094462613) (lf 900812295390167080) (lf 8707908128071660404772) (lf 101715094462613)) (node (lf 2056383) (lf 7084360455804573614104) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1008911877164236864) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1099005862830047336) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8707754990291166740488) (lf 1543577607)) (node (lf 11342766215) (lf 1008913531800387648) (lf 1153049061244076102) (lf 11342766215)) (node (lf 1646665) (lf 9298167905236374257692) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 85221681004558) (lf 16577847527) (lf 16577847527))) (node (node (lf 1207006482449645572) (lf 95667175841838) (lf 127553281785876) (lf 1207006482449645572)) (node (lf 1433647) (lf 85771571560476) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 7379481348182792060968) (lf 1646737) (lf 1646737)) (node (lf 1990771) (lf 16846225512) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 864776894858919964) (lf 17181376568) (lf 10537345173)) (node (lf 16577355943) (lf 1135024763506229334) (lf 16577355943) (lf 16577355943)) (node (lf 5973401625) (lf 8264952088618760306734) (lf 5973401625) (lf 5973401625)) (node (lf 17249042624) (lf 1130531062167699512) (lf 17249042624) (lf 17249042624))) (node (node (lf 253979) (lf 95669054890030) (lf 8707908129171172032550) (lf 253979)) (node (lf 12953559213) (lf 83570400526360) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 138546787516492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457321) (lf 140754334679156) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 1153055654153191432) (lf 11208417415)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 1153056759033544792) (lf 57727112241161)) (node (lf 119310502125765) (lf 94568603811870) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542568) (lf 1130485979774369812) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1215997189164187654) (lf 123158389719136) (lf 127553416003606) (lf 1215997189164187654)) (node (lf 1071961176664227982) (lf 864783497096069160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400341) (lf 9298023796645367906344) (lf 16443400341) (lf 16443400341)) (node (lf 139104664576181) (lf 972867689868099620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421443301523) (lf 1135014318951071772) (lf 129756868477016) (lf 87421443301523)) (node (lf 3825639449) (lf 6420178589958019465240) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 8265105211006091182126) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 1071964473856475204) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 117660831809622) (lf 140750776483888) (lf 1302559)) (node (lf 12953575599) (lf 9297870667660967264284) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 85221278351368) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 1153002877594271752) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 7305649318299359805448) (lf 1597579)) (node (lf 10773132748219717271556) (lf 1008913530592428078) (lf 9076843020541638803512) (lf 10773132748219717271556)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 140747891343368) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3441021) (lf 108861181181966) (lf 84122371432581)) (node (lf 128105521160357) (lf 123152819290179) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 864777994974527518) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 738675561106538518) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 783715955561054232) (lf 11140464678) (lf 9731956873)) (node (lf 64325255864357) (lf 963865987433283630) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 98967589847092) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852597305) (lf 1071947981182058534) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 89620801781790) (lf 7305658340891777351716) (lf 48929945346069)) (node (lf 516123) (lf 963864888458526744) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 9298167918430513791028) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 1044953871208480856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 1044909887320358920) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1008905279020490804) (lf 1153040265016705092) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 900805692481929244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1130531059214909452) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 107212585435160) (lf 8707836058382994440206) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 83572548304920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827015) (lf 9298122870339612098590) (lf 1827015) (lf 1827015)) (node (lf 16040943791) (lf 12349300792) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 1134996726496591896) (lf 15972810800) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 1135012668878323776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 117659287601228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 129752774836272) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007063) (lf 107213658619944) (lf 972868784883105830) (lf 119309428007063)) (node (lf 1400987) (lf 8264952076524132401176) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 109958679593032) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 140754334580840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 8560262102494514708488) (lf 2617368583)) (node (lf 15503581351) (lf 1135014321366990912) (lf 1153055658313941062) (lf 15503581351)) (node (lf 57730333745223) (lf 6641584558137745408030) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 891797947900542990) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 105562780491840) (lf 8560027921910960783380) (lf 86321394720901)) (node (lf 61026184060967) (lf 783713206245113886) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 7084360464600666636328) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 16846323828) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626117) (lf 85767007789084) (lf 129755526299716) (lf 99516339626117)) (node (lf 855785096216887446) (lf 5829873772398985314328) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973286937) (lf 864786791067549742) (lf 5973286937) (lf 5973286937)) (node (lf 141304157438144) (lf 1130537659237564472) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 98967589773364) (lf 1153052357631524902) (lf 1269899)) (node (lf 12685058205) (lf 1008889886931681304) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 1135030259722092640) (lf 15101321433) (lf 15101321433)) (node (lf 3457327) (lf 6124958618387998687240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3285391) (lf 118756651761676) (lf 1122313)) (node (lf 31338833158153) (lf 123156241842252) (lf 9076897090125446414440) (lf 31338833158153)) (node (lf 15638012103) (lf 1135001674701570078) (lf 15638012103) (lf 15638012103)) (node (lf 128108407095464) (lf 1130494775867523092) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 87420906365063) (lf 13087408240) (lf 17181098006) (lf 87420906365063)) (node (lf 62126769446959) (lf 1008898685172187176) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443449541) (lf 1008898681950797864) (lf 16443449541) (lf 16443449541)) (node (lf 1135041812513980596) (lf 1071946881670430756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671562903) (lf 107213927727134) (lf 17181638744) (lf 10671562903)) (node (lf 3825541145) (lf 711652309108768792) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 864790089602433076) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 1130538759554515012) (lf 3227913) (lf 3227913))) (node (node (lf 855771350710796430) (lf 123158389948512) (lf 1098997064119550000) (lf 855771350710796430)) (node (lf 12819226783) (lf 7379454319987958022172) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 882790748243132424) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 1153003977105915912) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p36922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fd602d844686b71b8c1e2435786ae0d6c1e2434b86960f1242ec89710ba17ba9f9c62b0cf54fc640c927281231a1c353408f811e000404853ef85be1af29f6c4790ce94fae326936aa7d3107c9f153e7857a0f129b7d36f10194f9601793cea7c700bc21b464b841a192c12653e1841a193412653df85ba092a9eec78327b71fec40f9272a7b313942a453d7a60a20622a3c5470fa54f5642587d08c07180c36153d3a6ae21a29e8c2df04954f3e20f861f086d151e3fd881f088d15162a285890a8d4f362b39334a7971b8431a860c8c9319242908448a79302343c0c84b0f014f1e0de806b016d0d9e32e806f08a90d961b283b106cd4e7601e811b27394f16314867a81df082c07753bd841a4ef29e1c7cd0f2322243c853c18a6611529dfc009032d4ef6320806304991e8643f87a086830a8c24d80b8867b0d041d4833ca777075c2dd83f30e9e4a7c0fc53b98b96112c29f53b7830217342a153b582ae16cc28753b3891618ac33a53b1879a0f2469350d1a76243440d4914aa763069c0d690d4a333466488e832321b94ebe1f585bd26892ede1bf837b176d1ab609781668d531ab42f986a8a75b16cc0f744f589ea166a9d5c6870d854ea637086fea74f1b8431a86fe821b0434012434d869a0d1c1e253a587f60d7a9d1c5f30d8507ce0ec81f290df1fec4374223841600cc11141f38b6607ca9d0c16306754e7e2e5859aa73b030c074539b8e5e1d629ccc14f27294e5e1fb930e8ff30e9440487f8a72b16cc205420587fe08129c9c70f06ba15029c8c3530a814e3e0ec81f2a71b030c073538b83be07640735389842e0adc012536b80b64daa9c3d29b0726059a9c2c3f70821205e02d802d26d51d8e3bd8763102e111a9c1c0170c1949ce32684478842111a914c04d0a1d4866914871f0e3a4862914d2290e4649ca9c0c42100ce11229bfc05900ce416a9bec30f07894dee38a871324254de61d683bf05954dde10a865b0c194dd6957877aa6e70a5c32d806d04c14dc604587bf8f7e4dbe44b877c8fcb22243f2536d8cde092c95788688fc322543f0536b8842111c0459369902e22543bd5367856a0bba9b2c3d710f51b9630687310dca166a9b1c73f0d454d862478674a6bf193c33b535d87d2100a9adc3cb0809223e44f87290ee71dcc4474435883e10d29acc7bd26af225440b5355a6aa4d5c894826522294d5e13e827122114d56885913b04d6447a9a9c20b04454d4603580b289df13bc2cd473987a21ce29a7c64f0ce94d36199850c81df0c7430b8037044903ae37e8744801703ac00580eea5670ff49595345a68a175a997c3e9265d4d2e37c86f50c194d26383874aa68f17649a2c4070ecf215442b88048407076c101441ba5fe1eda20cc213008218dc198829d047902ee20d83a7083102e605d800901711d9600387670ec94d0e06380e8a683176499fc751267b4a74426533b836621443d2c8910f494ce630b8222a64710a499153378982429a99ac4e50a851416298845489e713cc282859aa6670c541e25331861e0d82997c3cd080d4cb62138213009e009243dc2b5059514e644a887a897f12e425f85390b354cae7378e6d0b354ca6992886aa64f18e4027843e9027212c4095325912e1efa991c53308fa11523e3c13107891dc63b887c6819b077c06653218cb21984178531f8986130417a47798f7617643bc8858a62b16a42d18d4e8f674c543d9531d8d5e0bd298dc84d0bb14c6631986a68f5f16bc3d7531787c607c298ac8a910994c4e0b0814f0049056e0a5815b00494c4608b930f856a0bd20f8c5b303e14c361b58412a6174c042ec42058b9e076c08b8204a6130f6420b5307901e1e264448788a5fb076497e4811828a20443cdc87f0f3521de44488768e8f1cbc3a35305912e203241bc8a9106d4c0e3d4884ea603226c427483b90ae20ea97fc77310714bce0ec92f2a5fb0f640f952fb9026212c3e252f987ae4b6241fc80d112e20fa979c5b525e54bde15a92c8a5eb0bfc58d52f387ce07ca978c3ed07e23572977c6f107a21cea976c6870d491b4644286d0a5d70ad417852e98ca219d233fc67f0e3a1c7c8a5467fa29a1c848ba467d8cfa17c433f5153a2a645ec3919184a5cf1ddc45148a7819e1a3c96c4885914e22a444147758eea2212972d29d11314b8e45592e191364b4296fc3d708214b461e792d0871f0e3c94c52dd86d20ee417c52db842e08641e252d9856a0b4296bc18703954b5633486d2a5a71c4c3889174a5a316a4378873aa59f4af420252cd8ffe1ea644e87a8a5974af420152c984520f7416547ef913a1fba963c42b085a166a962c1370dd2143a961c30f25830ad41ee83c4a57f07542d481e6a57b226c3ff52bb87be055420552b98716074295bc5a90e754ad60ae81d2a567076c0bf8202a5631ef4957c8950f914ab69498408a55722cc20188078ef2201a42dc76310b617ba3efc8870fbd1f7645487dca55304bc01252a783b60812952c4e50a1d226e44e889aa5471ff4950c8a90f654a7e45887b990ae1ee294ec8a9114d4a6e1c6929987aa104294bc3dd05994a562039293914e22a43fe47af87c607ca3bbc7770f5d4a461f385b503e307640ab81f0881707640f8440988160e5c204528f83aa168c1e581e68bbb075c2de83eb03f1176e2ee85770bb54a3634683bf0b35) (ReplayFast.packedGroup 6 0x4d2a55c7c30f36051297dc62326a64bec21b54a98caa18b4a53c261047a50f411d54a58c7208f2a51cb43156e05bc57254a18086123405a549f8c7208eaa4ec041046d526e2e5853ea9334c9411247e18fc210daa4bc5cf040552561b58364a92750849e55491807610daa47c64104ee092aa46c5d10eb9522e02c8277285d4a36326806705be4a328a9c2ed22a513c627e84f0a9130e24208548787ea104aa42c5d70fda213aa41c06127ee0b8c4065481861e0cdaa3fc65f04c151f615e860ca8f717ec35140c5818a0afa983c61b017e00d406b9307086951e632794778c4e19daa3ac7d1049d51ce3d4928ea8e30eac9c7546f8666142aa36c5ab0a1951ae2ae854f157551a6957824c912b4d5c14048558d0e21520a8c151026917b643387cd0bda22525c6cb8d19f205bc63154678c2a219aa32c2dd04955166a2c80f6a6730b7499c546387b2102aa30c3f903fd517e01c93cea8bb0a6c03680b4a8b708540128313026951663c88768a7af4f5c2245457887e18d42875455817e1d92a29c06f1111512602194129deb3bcc77a859aa5bb0fec96e54438b9e0802a15d3cb0c2a00e4a10c86b283b4c1421b54138c5610fa9efc54f0aba2f3a9eac05f05ba190412553cb8c2a19ba9e1d3d527c14d860309360a51b4a3414053938c6210fa9bdc3fb06c14db606c8024a6c30a0432682dd25194d262e492a6a67303dc9e1824aa51b207c3e9824aa2a7196c13048a9807210da44ec79b000d225e0cb83fd0b9e4a9a44ac87d0d79224633084549113194c22a48878cbe4e4a43fc47b289121c6137941290cf19049b648658c225082283c6570a0d206e2af881a90c71ccc946467f8cfe454a430c0552855217e363941c90af01649ef4855884e4f2a324c4210c91212e388937a9093082c99c40eb8e5e03aa423c5bf2691210e315936083cf07540f341fb83ae07ea110c20b0441089e1058226843f082c10f4225841608920f4c1d503d107ae0ea81ea83c707540f141e583aa079221cc41f087107f60eb81fc83f3075c0fc424f841a093a123c20d048d11262108448849708341254249841a0922404c46528851eee40487ba8f6320243d847f590ae1fd2418c85710a9209e42b88308ff7215c413476f8ff61dba3cac7fb0f291e0e3fd87828edb212c3b6481d909620723c9c84b0f251e2e425878a8c4b221c312482f910e20ba412c88710491f5e44387d69047224441147f191221fc23eac8910fa91fb644e87ec8fd322743f4482d913a20b2342c8a90d091fde45487f68fd721fc3f547d990fe1f62159c88905651f6e44b87da8ed7225c3b54787912e1e1a3b0c8950ec11a1643886848c4b219c31245ef90ca17ba420c8630bdd20d643085ee9067217c2f7457d909215f23fbc8410af91fd6423857c8fdb210c2be44e3906a138a3f5c83309c50e963fb83a48fd31fd41d2430d8fda0c323edc7e906191f663f5830c85671f6c159476b8fb20aca003c76b000d1da63b480068ec31d84003476d8eda001a3b7c76f000d4eb60ec93aca7ef01849fb4341838e0d029f0c06727c10d9e2148366a6e708549b952738c3a088a140c06724e503be14080eea8a30fdc96f532380f24c8a3d7c1d90f5d04d60ee81348dcf1cc437342bf842e0afa130c21504c107b60ec81ec83df07640f741f583b207d211fc213047d08f6109823c8473084c11c423b842608ea346c7330d191d1639787448e871cbc3a144558852115211bc213046d08060ed8200840f076c10341ff83b607fa3a4c72f0e914ade1e992b6887f109c21f453d8cba14f2993c427264d513e1dc83b306c1513601285ff04c1512e272853ea6c705dc01242d58c5e4d8a167c2cf07560b52a24c043085218d421f544788ca50b2a22c0bf01ed510e01c942ca6db09c49b65441890a10a42988366a87f18c4a01543d87f64b0a3e9c7fb0fa550861439420a8770d0c1e254398cae1c3a9b6c20d05be1b249b645478c7e151a9a0c5bb26814f4e9e9866ea86f16442a445078c061c3a27ac50709e950d610682e7049510de20f8436a7c7107c30a93e2849b0834126543387c20f12a18c63f088d50be01581a90119043e0878024a7a308349e8542d883e185421b48458a4620e62be883911222112a15c64127bd50a6063859aa84f185431e86c90cdd5096344859a90df1e0c437866ea84721bc3c154218d9619baa0fc127033e05d2a0bc1c1282d4fe69ba80868a7714ec9fc53c180f24f02278c4f10b35133e267859a8a7b10a403c853d08a921d644b88748f1b22543c6487d911221f2a0ec61b095a5002a0dc7c9060d50660e19417807e02daa0ac6bd11031f4c3fd88808fe722a43f983a4a7db194c9f65413841a0b740479375048d4f7e106826f27bd50463138090a81f1e0c3fd881f088b1084222540d8386502e01f80b2a7b7019c9ed93e08a2b06d405b45118a22160428a53dba7b61f4aa04c3d705954fc6314935e9037193403384210aae4f849ea8448901b03dc3c8881a8fc3203444b806727e11f263f087c8a80f19340338546a80b0eac17753f38caa0a6c24993f28f3b22543ce5403884e012421f53dda7ba0232a00c6810d394ffe0938174a783194c214848327814ff62ff860100494fee1a283c4a7ab4f5440e53ed8c564fb29fcc5370b3514162148651090614129fbc645088d)) (q (ReplayFast.packedGroup 6 0x12b47b396431ede280c34b8a0b0e924d7ca7a82630536115c6ff964580b65502b20c5f70852109cb2089f1095a3bbc11d82951ede590e3658a02ac8338d471b8e2b0c3608ec1318293052a378471e802f08d21b2c31f949293b307740ef89d913aa0092a15c1df03ba4cb471a8041009637847128469285503ae2d883e101d5529e330807b294d08e61988238ac7f09441c582aaac7b05741c881ceac7718c4317850aac73085c10a82ee819716cc06580c30b360ebc9c756378b46560ab1ad2f3008a582a0c8c18b03220092b19c5bb03aa168c3f6563189ca159428646fb8dee1bec306562f87fa17340c98202ac5b0ff40bf81feac5717340c08200ac5317340c08202ac4f0ff40c781feac4b16442c58542ac4707ec3d9c7b30bad58862b39616ac3f4a7495083f32bea07ec35780f109a550de2e5943709a54eee27285cb089615949dc85410e0205a49dd561d87ce1d120fec3f303f957862da95e0ac1716d4b0551a1a04646dc13b91a0ac3718dc11f560d8b6a583217bc38b04ae0a92179c2f707660bcab0cc157275957ce1ef95f2ab7b56f439e561782ae1432b0ac2512c27513c1785611900e15f2b07c5af257558360aa960b87ce102ab04d2930e9d57be2d695eeac0f0fdc17856058b424bba275c4eb0269580e01f80b4882b0f6c3a98414ac0315c42f455ff87b61d1aafec3d903e157ee3788728abf314f44488360abef1ae4afac3f30b861d42af9c15503d9566e09b959aabe30fdc1c755ef8ea61d1a301c5fd0c0557b62d2873c86670ccc37f55eb87aa55caaf4c707111e4adaaf3c7292aea1d3a0fed29f03f94c76078931caad716acab555e584a20bc239cc6f10e71578e31b86330e9157861f38746abbf0e7419340fd894e03f2aeec25d2749576e1f695ad8b7e56b2aecc7072baf0fb43a7548987ea5222aeac2b52ba7042417755d19076149aae7c387082157361f180e303da051c0a9809301524e24ad455c381c2570aae5c36d0602100aae4c229066d571e32a8674ab8b1ae43a855c381b6009207ec0fd0199570611482a4ab7f0c3c19d55bd8fea228a965d2cb0e7556ee380816906c956e620195b7a57a1cf2413c827096156d62d787af0816011406e81470049569e1e895a6ab6718d421f55ab87c656aaad8c3132959470613491c0ab5f097408082eeab5b1c1c3a755ab8b5e5582ad4c0e303da0b4416581530c6608f2ad3c3270fe2227c39d55a584520ce2ad1c7750da556861eb9572ab3f13942a0559d81c64bcaacdc6e9067556662e2856b0bd1565e0ae833aab2b19a4393559380e60092ac8c5c70bd1559e14e9566ab1f04249cb46d18da21d42ac6c5c9256555b61ff956cab17153c2ed558987e61d3cac3d29f03f5561694e874eab0704fc0f3558191364bbaabfc3b9059955f6208957b87660b32abcc163081555de972873aaaeb1dcc456557387ee105aab8c1372adf16bca31556b8b8a55aaab6c105269155ae2b185e8aad31dcc44f5567808202da41dc83b1161209e41388a2aacb227c3b9872caac710bc258556181c64e3aaafc6312abb0b2caadc2b90d455566287850b2aaf01349c9529987ea0e0494c5555809608daaa9c1692aa31c041b1554f84a20bba880c5af25f93ff62d7938e882b0fd41c484149ff744047fe806700ca3fea7fed101205e018c7fe510180ae016402d9100a6d30164230864d011a4da4224554d8c46088aaa5c62d008208eaa29c48728a5552602a8086aa8f069ca6695458f7e023a954c0712551550e326824aa8670c3ca195541a6e2088aa9fc02d26e2546aa9ec64100b20932a9dc64f0c5a19e2a9cc62d0ced54de015942f26de511aa9ac6390912500a8a9c07322a551a6320805528d21deaa91c02b2a4554ce023823aaa630c7410f552f84f6188419180872a5b1efc11254fb809653eaa48c623292154ae2e692a6aa5318b49af55278c520a649af552588ae19d2a91c467086d529e31c804f294d5486a1e8260aa3f012c31b83350479547630a941caa37185c111551987ea0e3aa8bc7e5060d545631f8463005a544e30b9504aa230afc1e2550f805e0232a86c6170c7a1b24a5c8222aa1700a4a84c0550115541e299847711215416437808a8a5b12e4295c52d0a56166aa55d4ab0449540e173948eaa0311d4a0154ff8c56122ca0154fd809e52a2a6bc621044552a614a94a8899f18aca6b44cb8996133a9e8c64727a153ee14f862d29f30cbc11e54f78c8e215aa79c31f29e553d63148674a9c3191c01494e0a9e7188411254f1863a3382a77c64529db00a49b554eb861e0d8aa74c7630119539e09782028f9f1e6c3e754e58c56123c33d54e38ca611e49e254e185ce022ca6fd37504955376a0e808ca9b7125433e44838ca6120c33d541da83a1df2a6cc6550cf5535e23c843ea9ab198413054d38c8a016c014844726d20222a68c06d016d1e163b0878501ad4d460de9350a7a74f4c22354cf80be4ce2a66c039063a089299cc0bf2671532e31b823ca9930c3c1fd8362a98f15fc2a154c587ba4b62a61c15d254953060bd8134a97f09c416e8cd6a97b01ac0dd80b6a9770a84020806d29511f8630f80390fc152e6992886b0cdd4e7e272939ea96f00ec3118437063a20543b88224a96b00ec311941ca967019c32693d0a96322543de54af84fa119497d54ad89d2) (q (ReplayFast.packedGroup 6 0x3a240cd81a728573a9c1a78f4a9f8338d422e8fc0a82b1b1c04595170efd4ffe7218f77095a09446664d4383be0774996805b1f82350c2618f909f83130c71b4d438d8e0c1c3f1887510be277e2618f668a0b009c2cc858f0b0e16547158eff0d8e0c1c3f187e710ea1e0442f8eef009a39f44d58505010d26ae0d3819b1dda0d3c74f42e193560b847594877804e16642c785870b2a21dc045808f00b6015c0d68ef51d3e4f0477b4877804e16642c785870b2a12bcaa480871ca2141602d84c31de912be0d381ad034239f477b8e9f009a4f04777845d1de50b866a189ab05c2098c7b9827b04fa098432a8e0a85c3350c6f685051db61a04363861d24e61f0443b869d095e1f947d78d43060e0b841d683bf05a22c4c09181db18fa135c26184d91d9634ec6a684610d7716f4b1145059a860eb41df82d108f226ac76d86c70b0e163c2cc859510c6009c7158de10c3a09ec9a987bd255e3f042828e2d00b24f42282c6810d8e38ac30e802704f64d4c992886b0f8a1e043de879d0416003c00883ad07764ffc71e8655053238cc35d8e35083e141442d86d70c1a18a47228339063e3492282c6430c8a391c71b8505098638ec71181ad2a911aee7198e2b0416003c00883ad077601343158e25066e183418e86d713be343435d885aa7ff18f4337845708d2118c2358e351c6e38ec026950711223894713851700ae4f260cd93fe9f830eb41df82d119a5350e6a18e289f1b077c0ed96449a8711e402183ad077e0b444d58edb0d8e077c0ed8d431f1a49cc3e088770fca217c7d796451cb53ebe17183069f1b010c0ef81db1dde12b46888ccd05c6028408c8e509a87010c3638d431e3a3bba6a1c263008609f41328d43095a3dbc7078f0e9a871b1c6a14f3f82721db277dc4ad087126ae4d58eda9c1f195413049ab83be0774996847900820eb41df82d10d021b1c7078efb1bc226ac71682610c76195471e8289285526ae13789aa9df71b1c77d8f1d895a350a77dc6c71bfe3bec78782610caa3dbc1448cd29df70b7c1378cc69c1f1b1c025804103be0774996802704c6383c77d8dff1d123c7478782df0c8e016418387c904953c7613181df03ba4cb414882951e963dbc0d3863d1e3a2194a11808e9e3b0ed41dd845708c611ac7b38f6b11221984991853106c53bee256861b10be390643c88130871383e13186c70d0201046f089ab1c5a0a5471e863d285526ae16f864700b2505412544799db20eb41df82d103be07744d58213004a4f2410d8479076a5904178964f2c9926ae23c83ad077e0b440ee83b503be3cfc7c68f1d05ea0bc410a80251356383c72186c71405383e21384ad1d8926ae0ec894b1c823bec06988d32c8e3ebc08f89ab04f6383a78ec1dd03be2764b26964f1f823bec16f80331e3a085401285ff2c8e09847d782631355593e4ec8f8d095a593c2cc81dd0b1e077cb218215004a10a4269564f83ba077c0ed811909ae594401285f9140210fcb275651884e280cb27c6c71eed59364ec81dd03be390472186c705be38b410a8a030049590eb2182e305ba3c7ab21c5990b1e161c2ca8e5305be4caa79fc3ad077e0b4479f96431c6111e61d683bf05a211e479f8e312792590e77581dd03be3e342568f2f084e009410a85f91e0e10fc246848b1bee0aa413489a8a79338c479f83ad077e0b440ee81df04264cb4b2580251e5e098c21484ad0c3600d479988e92792299421a80ad102a37dc3c19642a793116c22e8f3b054237da23cc3b5075a0efc16893c9098e0bbc23c81dd03be593cb2689d9004a109c7c684ad1e1e0b7472d564f9c5a388c16e89d8ac9b0eb41df82d108f259342fc8f8d095a234426b843f14021b2c7b7564d8c0217e446884d70ce9592e0ee81df0476084c2fb80249f8b0fac2024f8d83ba077c4f789f100493dce7b9826504f637ca7b9cee904de37ba735ce6b04fa09c47744e6b9df2099478c4479875a0efc16893c903ba077c78e8fc5004a084c2fc8efb04ca26a47358f7308f23e343268e4104263bec4d480330bf210fc22b88d126d602b47074479887e11ec23c82a89cd73c741098efb04ca3904aa687bd255e39ac2608f8c9cd719340338e6a9f8b0eb41df82d127923c74720842708523dcc7c680350c9a019c7e28efb0c4609949a987bd255e39aea3284c71cd53f1678e84291f1a19342138f73006a17dc11d823f04c63f147d782a11c1e11749b54fc584c63c742148f8d00ce19342138f7308b63f14b25881d088d592e033864d03be076c3e893d5049639ac16b9645823e04627e2c4271ee610a47c6845b0cc6098c78e8067006a383c155833101163f143be9305279d4f260ee81df042a009421384290bee4f247208f731f1a00d4b228efb0476098c14982951c1e3ebc23496498c7e4daab22c4271ee600d42fb865b2c8e3ebc4d5826304f619e424c8e0e9357109c7b98623006a10a47c689ab0536383c22e9644ac8f234c2148f8d084e3dcc22d827d109227ac4d587c5015a1e04707964380b6022a9e4c4270852590430e89f12c8638d471b803b279238f4365863f08b609f4a5c8848a793161c21389f12c8638d401d84291c6e18742fb865b075a280c34b8a0b0e92549c9af94f51c66098c14d8457092a4d4c6f08e3b0f8a016c0d693c8ac8718742fb8429084e196c1d685870066) (ReplayFast.packedGroup 6 0x3bec7e0c58f0b2a3e6478986e1110d3d66017951c9e3b016c2244efb8982130c721950b1cd93a7e34393769c8314340ee81d90b0e1654a3781669c1707740ed8533032d350e02c80571e0e0d3c7524cd384c60a2c1418f2b29f23baa664c63113db122421f49df8e7e142a43bc05b04fe21da4d5c27310ef06b4046486f83ba077c9fe48438c4e125433a47e78c56123ca6c45058f7e021a23cd54524e500160028eba84730a24b244005800a3b62051c0570336021a002c479014600142ca858702cb010c01f850c800b028c23c8239000a05940138e071086130470187e7095a3f046ff861d009a37a4282932510d60c0c70586cb04fa18fc22f866e90c702fc06b484388f208e40028165108612b43f3484388ae3f046ff861d091611d47058e030d9609f431f94b924e51f9e11c83ad077e0b4426381231619028e1d683bf05a211e411c8005014637b2282c61d043649cc11382631ee609f4191865b1c164f1470b40a382ca010c7628043007e186c25680a3095a125c2608d351d1a116c749864f29ea1412170cecb08b63b52051c7e705c2028c58642e185c234d402081d91826009c6668843173a04fc21c88150ee219b41138ef89087027c58642e1808600fc282864f278a0764609803f00820eb41dd80a505462e7419b813f1a3d05960138de10086010401f8e351c56059471e82e10a091b5e2c385950a190b86327849929e9059630d86cb04fa2124992886b098238dc22d863f0cdd0016714823908f2009c1d683bf05a200140b282e10682131c733434180b61b2c308828908c618fca8242e180b6108401380bf05c20d047b7804f009a3be4749820b04f649cc3de87c10f8a1d843c4878101aa04e4043434188ba0d02170c6cb0c220a24231863f10de542a0b2c02709823e24365828902ca1df43e582e1009a3a342638e5f27aa5524789819b034e3aa434ec34f1e9d0b8678e8f6682cb18442cc81dd0b1e161c2ca81df260a4c949398ef5265a3d9c2568469086900160b2827b0c3a088c3e28781047211e401384c1000a5504a85805b098e397a002c3ad000a09ec30e82230f7a4abc32783bf05a20b8422e84610d3a4ecc7b5469d8c9e1a744218f788d3b016c13d864f0d3a536c14c88431e1e1934a3284c71cb51a762c383ad0e92086c1dd83390d3a0c7c257c4af1a3d1a764218f4a85c309ec30e82230f8a204c01382e110863bec7b342e18b0e16547c2846724523d9a002c27b0c3a088c3e087890c9e009c31482e101ae0014a92954085c3009c17083038c9e4eca170c4ad0c521874327867504f6115c23f954100b63d9a0b2c2390c9e11e40ee85870b2a077c170830302ca4cb4025862d0cea125428645058b0e165428944af9a4a1a5c6934165804e0eb41df82d10b0e3ba402c85050e923c04257864f00fe35149d986f100a2059468f450584c618a4257864f276619d477784570c3610d49b7808a895f193c282430385c201fc11c83ad077e0b441818f7327e20eb42c3874919aa334c34b8ccc860754a411c42e1847211e41d683bf05a20b8425795290c9e098416b828506d60eb41dd88770efe4fc43f2833906060dc466444af85c208e43278479004e0a542638e51017e12bc3be878701ae141625693b31ddd12be02a8285004e022c257954885c30b8414a82991dd90b8611c864f2a720b821a0c4ad260d0b8677683511e06536ca938ef70e263c0211cc479001e00441d683bf05a216642c783b50b0e0eec2ca886305c20bc42828263068209ec14482850dae1a7477f8fb304723d6236bc3bb0b2a38ac71e8e33047318b432a835104711a762c3859908f2163c2ca8863077e0ed417082f10a0a098c1a0827b05120a144d582f5004e003c00883ad05a21b5c34e84ad13bd1b5e36b8f6f0c36217c256845d10e721e440984348daf191421086810caa350c7768f4b0c5a186c42f84ad0c1a21cc4f686d710b5350e32a83bb0b2a0d3c1a88d430c5a08e630682390dcd350e2c784410b2a15247778e9f1e0612b42908d3e9357003c00883bb0b2a013c0268e2b1df23bb473e86550c560d444d5860d0dce4f14a71845729a63bca1a0c50504c60efc1da82e105e2161c2c785990b2a218c23c800f00220eec1a08d43085e3f0413e82791c1637ec32a862b06a21834373848b2789350e1a08de1075a0efc16883b505c20bd46ff84ad0d3b04245864341877e0ed417082f5021211e402183ad077e0b441da82e105e2141476d858f0b2a1a747e0827d04f23dbc7a58351069e0d047be8ea71ed6150c28e8b0e8d3b0efc1da82e108f2010401f850505e2009c1d682d10d3a38ac2568b0c8d3b1b1c13185870b2a09f413c869d095a38f471984990caa4f141a0850e8d3b186c3408e410d3914161df82e105ae11e41d682d10a0a350a9ffc0411d65350e0138d430d8e4ffc6f08043008238d4715861b060e4d4ca0ad3250fc54ffe36383070fc621d4992885f24e63f067e0804f008637ba7e0cdff00823bba6a1ce431c26010c7bb84ad199a1f9e0508b0c8a0b0efc1da82e105e20bd416b8479004e1f9c282861d26a61f043f283070d961b1c7d98e430caa130c7c8805b2a82118422e8fa510863dda3f3c3bf076a0b8417882f508f20eb4168804b03be077499682d7004e350c9ff86c7282a3f0418387e30fce21d43c0885f010e)))) (q (q (ReplayFast.packedGroup 6 0x38b478f8f131ce6394a757c21303ba077c214847f004a08ac33c4e47875a0efc6f582cb000a189c72384570cfa08ac731c86f0ce938d6014802f1c69391e26181df03ba0eb41df8deb05964cb4002862713ae3aec7628ecb005e016c723881f0f06022c13782851d6e3afc724c6551cc5391e76d84c31d9619149fa4e1b9d8a11747654e0b8b32163c2694dff960a2c246fdc2ff162537ae00285871bd637fc2ca8e1b092a142a6f5c1df03ba001431386a70c0a181c01280270bf61aa46ff8deb13ae3aec1df83b50e7e386c22b849508fe391c72582f11bf6398c7578eed1e0a382c7244f059dfe3bcc322936a9c93022c047805b035a3e12705ce490efa4c947058f809ddb3abc7198f4f1e963bb402d86232a813abe13d82851dd9398e14c86769c97077c0ed84d70231391e70d847f0b1e275c2cc84d29c370014703c6270d4e17ec33a4dff8c4e1a9c2fd93b29bd7275c6f080051d761aa46ff8deb1c3e1cfc10985870b2a381c70bc04b0a25381e31381dd03be009430286a69bf719541834deb9c26189c7238e4b1ada391c6f58dfb1c3d37ae2c7859505320d441a794db1c3637ac2a18e070a3a333a6fdcdfb0e7e385c42187211c0d392e6f78e131be63dcc16f86472a9a1ef495782489c8f37bc31d86550ca637cc7b98e0305be019caa68de9a562092a4ebc00513ae50446f44e2b9c56118422e8f6a9c573d9c2338f849c4f00b40148e2a9c1709ecaa64de984723b524ebc23913ae3b526b6c2630ced28861df83b513a5275e32780050d0e0eb41df82cb0c660ed433b829513a7131c3f1c2ef0d850c1e14a8676847300141df81dd075a077c11c830706664cb41658f7c86671304199846908c6391a199ce0308b637fa183c23908ae3aec00283bf075a0ccc1658a2108d611a423183071c7638ac71a8e37005a555c2618e2509fe388c72280552a5e06640cd8e26860f289476d84c305121b244e983071dee1f8c73149d38d923bbc3f18e5a860f1b242618289075a0eec664804d09fe0cfc1838e7d1c961f8ea8d94151f5d0c1e1df83b509860bd4364802905120c1c3c393250dc2394405f805505c603544e989d71a1a04ec3b2430780521df43f180a31f5e0c1c72695072c85289601482890b32163c2c385951dea3d9c7c88f852a36332402686c90f821f1474684ff0fca1e047ca830701461c4416f8ea91f320d747894a21875a0efc19982cb04723aec00283bb1bc2384c6f786c904fa546c3e087e51f5e37942618e0308be116c7038dff199201346f484ff1c2e0cfc1918d24866708e475d83bf03ba0ed40ef932d0666384c6ff86c908b6380c2618de505ea0b8c510826304e253546f94a2183be07741098429004a33741158d168667077c0ee932d04263aec144846908c638d47bb8f670d9210a401284c300963a240148f77077e07641da82f51cb602fc02a82e3144a33746138a21045e356409d813f0eca1df404342399d760ccc6f682891e4608e40148f051ada59247ac4d6d9e0a37b475d83331e4608e40ef81dd265a084c214802500960a241df83b509864c7c705877b0f024abc3ce886d1f4a11f46b68e6d00aa218478f866111224c8c28b8eae9adb1b24a138d6d05c6396a757ce9927923aba7d2cfa5284e3daa7e6c05500ae398c9918e4c9c1700a4047950b0116066473180571c1639327acc02903be077499682891f223d9c78ed4270c2a5082782cded1d760ccc79182390052077c0ee932d05123c147238615098e130472f941d2a153c166f68ebb06663c8c782823983be07749968ebb1c7638d478e82391c853c760ef81dd265a38d401786151d760a24364863d284e3c744348e3726ae4fd211cc02f04713c8e75d8ded1eb21b247918e2b1c8600b411cc4c1047238da7bec63101213d6675d8ded05120ccc7e6802924e63df49838f591ded4c1e1d683bf059611f469d52738c7e016c781808b1dee1e04436866f2796184c77784ff1e013f3675d82891c7638ac30b802d1e3a38dc31f805b27a53c7675d82890982390c31e866f28463c727e0ce0b1d4d3c8e75d8ded06663c147be8eb31e463d627bec2890cc616642c785870b2a3bd4a9f950d00b2015402b8f911e26397c7549153069e0ab27aecf671e063bba7acc2892a7e543402a8fa509a2398a791c2892a3654fca8687c500aa015c3c0808f0332382c75784d11c993c76047808b0332015c713ce0b1c4d3c1601482389e07016ca8a4efb8c2a524a73ac06710cd39ce05f94828dc309f4a8d43339d7600141df81dd075a077c37083331bc237fc318932d059637bc13e950d1c261a1c38e8e171c3e1cfc3524e4789823d9a199cebb0512152c00283bf03ba0eb40ef87230e3a1c5c199932d0596391c73a8e451eba3c04a9f805906a23c8a723c2891c8e3c0ca9f950d00b601547e68f9909a239ca73ac1df03ba4cb414485091df63d8c7248f051cea5514a8d4efb8e7e1aa273ac1a303520d4c73a43338b0e16547a58f791f020ccc7be46e18a963aec002842f0e461c7438b86e105123bea370c5870b2a37ec70b8e1f1c360cce31786e10e7e0ccc2864efb9d761c5c38e854b005e3d649f1880b260a4d5c435942724e64c1c77d8fc100b63c742ab808c9f833f047ca530780b2022a939cebb1eb24f8c982886b284e1c5c217854b0b0e165431f86410a16) (ReplayFast.packedGroup 6 0x334e234953e998f389c9bc800500a6334c3e887810116350c1738cc69bcb3cec2348f2e99a7191c9e8824b10c30b9c72b46e7800a01d403d807900a601fc13c86e7055613046b688611e863cbc7838e571e7638c423494e090c309e466988611cda399c72994671cb521864eb877b0f024abc4368de110c253dc7d94de19e323c7ca138f0e9adb11d49934cd384f2115c9938e351a86334c2348e031e1e3a9c6f088611d121f443c080a299a738d47568f191f023dbc2338cd29a87399c2348e5a99a73e347cf877b1bc2028c74949d7aa1638a2373c6e71e7638c400280751cae01ec783805304f2275ca7084c11e85275e22b8469264e3cba3e4d30b0e791b9e002807500f609e437384c12c851b9e1da800500ea0efc03d82ef00fe379213cced904c609e49fc87c91f2a1b5c002807b04c609e49fc8f950dae00143e4807327f216642c784d30d0e09e413183bb0b2a1f244eb834f19a60a2413d8ef90c661b5c002801900124ddc11e833106a21b9a669c27913ae098c7558ea51e663cec6a182830c7e3bac22386330dae207c0028e310f060024014808919a6066c74049d793ae0a2c1448f2a93af275c79d42e19dda3c1a13cc26329b635b432a8f0104c6189c36b8005001208f413c8ded05c20cc4a7d85950b0e143a170cf7305c23c1a7b9c26f04e63caa36bc0470dad3c0613c8f010caa35b63138d6c9e033dcc7838eeb04d237da77bcef70a121c7478053f984f237b27caceb305063b5275fc1870399206e0da80b08daf18cc163823a84f3206c75b806d0dae098c75d80051f2a09e240dc6d71d7e09b475d411b8236001236bc81b038e070466586d69f2b0b1c7ca481b90363906004803d000927660ee81df13b1206e7208121000a025c03682630cfa206a720cccb04c6161c2ca80b9092e39029fad36f285d4fc631083232955120e14f8482a7d709bc16e81a12a924dd412353d3a5624d4a9e5c3bf075a07640ef80e70016011c16653c988ba111a9b8c1d903be03b29b4c121007a02d299cc1dd03be085403d8024a65b188c01d937126a54c1e3168482a4e70cbc2874f8da55e091a7c2c5c303f53dae2d483d30e793d5695184049e1700140048ed508d211ac2318f6719923e12755cf3b08c63cca701c46908d63daa469c07b29a922762aa816f1d55206e75d8ed504e23ada3e4c7c91e0e0a2478c47c984de09dc79d45f3895a3442170c2851e1508e616f941b27a1028644e81448123068c28d9368800b001411c8ccb05c2024405680a7077e07741d681df0142009410982cb11a1028611c80910902125c0028ccb05c202bc05683bf075a22fc7658ed101420b2c46940a184c60a4c40d8eb6812300141d683bf04721f2402082cb0142024466582e104c63aec1da8edb1c060bd417884c305364f8c2f94e039f1a393c1718f548be73b547148eb32a1a3b6a050c0050c5e189c2f985f1075a0efc11c87c900820b2c66582e101423aec2c386a909ba1d143a980a1007e010413183bf076a37fc98f93071c062882735d2731cd6116c2328f84a60f00fc0208263077e0ed41788e03852e380a939cf671ede117c7b54e6ba7923e22701ced51d663b2c73d8ec51d7e116ca5b47c983ba077c3e489d98bee17e401247c9800a08e466582e1077e07741d681df13b2009430287c90542380a3e4c1df03ba27640128605000a1a9c71481df03ba27640128429000a08e466582e104c63aec2cc83bf075a163c1da82cb05260a7473587c91ece3c3c31f806724e6332c78784c72672396a735c4291e323e2432680671cd6131c99c8e669cd710a42cc83bf0b1e0ed493947c988520efc1da8e6b05e23e34b218a1308b63c4c72f8f9127aa1b243e48fae9cd710a41df83b5098e0bbc735845b1e26397c32094ce9cd70eb41da8a7314260bfc2088a4a93b3001411c8ebb077e0eb41da8213042a0b2c04882f11f1a590c4ec4ccb8c62010c246843e85c34c1c75d83bf075a0b841098215059639ac4d442e1a7a60eb41df8239279601041658027265a4c1c75d93ff1c523b1437087c10f8a1f9440994471da2125c66582e10982130c76d8e4f0d923eba9e9c239279601049968ebb04fa3aca9e5d32d1d76077c0ee802527a60a1c2fb8239000a0efc1d693eb092e4f2c1658ebf0b0e165420c850aa7d709f414380b71d663afc1c2823ca7a710a49838239000a4f4c4dc93e385c23b129e9c6050bee161c2ca84970d46277c77253cb8c0a17dc35353c988b23e7a996ced5260f08e40028599077e163c1da8627093219e432786550ca649ce1788f8d09a53e963708f99aa2e1f027cac0412c9509e675982791d7d3e0673382dd1e313d6677482dd1ca13d5658280a1198d3d3e05688d09e970efc1da81df03b6046426882f09e471414a984f0584de4faa757c3910549392e313934e9c8f195433b4e138b865622705c6870c4e0efc1d68e0385961a9a6f9c08b26ea4f426f5c05927f24f426f2c12315e537860ee81d900960cbc0e2816693af0a147aa423984723b544eb8ebb000a0efc0ee83ad076a077c3138deb0596084c7058de11c26391c7578e030cee08ac14a80251be60bc416f95251ce6284c7258de49c8f077c0ee932d10de08ac02594db0dad382e72389d70b32163c705865309a5382e72383bf13ae0eb46f582cb000a189c7578e0a9ddb)) (q (ReplayFast.packedGroup 6 0x3b64125825b0ec6000c3ce8e1a84b73b64001862705c2194c12d42e19d96000c37382e1005200ac7128e350a0238ec71394fb1c6614243908e448dcf0b840168eb31db2092c0ec81df0dcd1f8e14a86d685c3092c170805b04f2022c3be93251db24dac2f59371058e4d4c759430780324e0a170ced90006001417086870c9e0c1c0398a20860f193c34383bf076a1f8ca3c82951c150b8602d827901161dec9ab92af1d763b640018627198e0b8432a936b0bd619147219541060e38a2170c44105c2590caa14cc780b6022c3bd92af000a01cc76d93d11d6d1e76245939284973aec004800500921d8c76c800304961e74023802704f23acc97d8ec48f3b195400480050092210c715424b84961d8c0048005008e012413c8f0f1dd23c4c02d845d2659092e3b18009000a012400182791db2090402c8cc71c56334c3ce96431bc21dec95793d1049619347c84de1804e022a669c6870c9e2882663ced90ec6000c12089d7801216642c788430c9e2186269879d877e0ed4178800503be076c08e81188ec7000c1998ed88d3b188caa346498c465332199c6530c4e096e23f8674800701fc13c8ed9077e07641da825b0006115ca1f8de51daa118c2348e031ece19240048027008a011c1998e891dde3ddc26182f50c2e1b2472d805505c6309c34e80871bd61df43bd8f0f264a1e743308891044a4c8c28b813b02ea3a9a34ec19903363f02324c42904f23b640ec81df26724e2c0768f0f023a0b1c3208e5b1dde215c301c02d25622122176c213008e0092001ced504b601fc76c80030852180c013802f005a00ac99c89d705d9180e00184c104b6000c324842904f21a7499c8049008a011c7978f770d92180a34ec25b0006192434e82791db2275c787876300b2218404549d78c625402430cf2f2c86275a34eced904f20024029807b00ea350c0458f0f28d2396a324c00304b609e476c81d903be10bc34e86490012014c03a84c101da0b1c045932d1dd63d644eb46498006130434e8615085e000c214825b00fe09e41df83b505e219247838f4300b2331c02280471d020aa4a9b8f3708fa130c4308cd6998f09e40ee81df004a084c9968eea8c931d8cb21864900aa022c4ebc77b0f024abc436948f1bc11926729864900b2219a3b1c11d1e951a7612d800308524ce4022861504f2508434e8e81284e130474c469d84f2000c30a941d0c2a5084330808b011e01540d48fcd09a21924a138eba8c9316642c785870b2a130c99546039dde3a2430b8f770c7a19bc435886d264a1e0407780a328550bb67778e890c661b5c163823f065e0aaa001c25b00060bb4013802f005a00ac76c81d903be03b41638eef1cfa332477b42ed85da09e4301877d0116016c765460384f23b642cc81d90b1e161c2ca81df264a03b416388490c923bd2176ced90d0e180c023800904f20384176932510923aca176c2ed103250c476542ed83be076c02d805900aa3c4c72f82ed0231180e0238045009209e4301877d0116016c02c80571ece3a347798f131d521854aa3869c8c0709e476c93250bda3a247778617044a1a9c191862f1ef117b6982942c8007096c13c85ed042a180c00186491f2218f43648f1d04f23b640ee81df1ece109c024802513ae014ca89464984f25922001c21504f23b640ee81d903be009c001802f005a1d8c36489d7290619240398025084e1b9c7ae49d78b3207642c785870b2a077c3738ef48ec707640ef86e71dfd19260ec81df0dce3942301c25b04f23b640ec81df19a6009c3b145ed84b609e476c81d903be180c32085ed1e6619249b58763805a3bac373c2c701d917b62f686028c93009c9b545ed9db6190402c827905be1b242f693d08c07096c13c8ed903b2077c7838f131e3e1b247818ee9058e011c076425b84f23b6400286e704b601cc3018f0b0c9238b478994ef1e3d192613c800504b601cc3018ed90dce3c2c32487631c6a00a40158e311c6e390c7128e750c26142472247638c820014029827901161dec957948f0ec60b7c9b58f328ec709e4320936b1f21192600280531e7638f478c8fb3005237ca301c4c704b71b9c002805304f2096c3248f891e66397c71b80bf0ec6542c3bd92af0f1a4f5478980f705ae0b8c7c88ed90c66001400c86870c064dda3b1c45708d24c9c7b34649800a014c13c864908c618fca76863f08c609e4711876313ad19260028053001209e476c8f3b1c7a399c0148e5701161dec95786491d5a01dc78c8a258c9a215a324ced91e76399c71e80050012395c7398fb30dce01fc0b4807d0cb6192416b93aa8c933b640048e5700a609e4014808b0ef61e34a22425b8dce001402982791db2389c512808b0efa4c9412d864890ab097417746499f122124779425b998e09e47138ed90dce2894b24800500fe0aa412d807700a609e47138ed90dce2894045877b26ae1df499280171e763be471e8e671d5a5534aa08e730c923dbc3108fb31f7621547db4a25a6f200140048eab1cae3e2471b846908d63d9c7be8a249caf118c230845d1f3e33247b74e299ca24fdc77f4cd39d563ccc79d8f430c7a4daa663c27926f201fc0918af08dcf01fc002807b0dce0aa41da8075077e0bbc029800904f23b642608d43198e3c647748e2d19a63c3a6a1c4752725331e0028053198e3ecc77f8e431eee) (q (ReplayFast.packedGroup 6 0xd8c32f826100e607fa9e5c68f279552e615a82ef25d603c435794b91f091e76119879ca9734a7cafa54b78b7e3bcaa57c16904053d662d98f58a9571c040b48368a94740a4135906aa93f4afc95b8f81826e3e02a49c311025e0cdaa47c3b9067d522e1e6873aa9074e6c773547d8eba4512a37c7011c7551a61e58c16a8cf043495354658b621d22a24c5cb1121511e11482cea85b159ca15c3851d7d1a360bb810c857b0af4346542386f6301271ac385061e38d2a10c75d01d5506e2d883e128355076334913aa8371bf43a44de980c637a2a0acf431165504671d93ffa53e07e29fece3b2aa607e29fcc37b08114fae3ff8406a7cb08647c8531dabea4c747c253dfa5ce1d8a9eac89b0f5216a43b1873d019e1a3ca6253c98eb645129dac73305720f129b1c17d26c5044e03480b4821b044c08653a183a6073403580b4a717159c27293b4a70716a439e410f822a043a960c1dd06224b02088c5a907a64e0c0f3410b8222042a9c1d2e7256d4de60ae8336829b05340af8024a6ef4b34203533982fe38b2995d2a3080d4bee19e8e6b0a2148661ef93a0a42f0dec1be8b909f9b0fa41f58c8a9f8306441014fbb87720eac19c410b821600927dbc14900492a8619c833b009608ea4fdc9fb13fe183254eca9d154218327d9c5a50b5231227cac3dd02c616cc0fa82c706791a36252868c9f230c440124f8dab46200a7c4c6d7067d3e06374833e9ef3102c7bc938e9efb4b6ca3e83c49ef301140744f77a59a1022169c2d3067d3d9e1ee8f66857f1a5c8c840c981920afa7b9c231059d3dbe772943c9ecf0b347aec32907893d660b181f49c8716cc7214f4b89ce142a7a1c80708093cee09b86e90a213cde2b996169e6717040fd4f2f87d607ea795c3fd07893a361ef8e8c9e3f1a5caf64f1d85762e3278cc37908110b4e1dc82d29e270f7c2054f0f84520ab2785c2b505993c1e22585449e0709ecaa04f019c4e573277fc0372a5d0eee22d83ba9bd709bc6f54ef980b24faa065c1d9019526ae02c89aa90ef118443b4ef784fa54fa77ac03b295d21c602c88709de70fc4ae240978c42025a777c05b27910bde04c82f69ddb1394b1040a38056028a775c3cf2b053ba61ee95a49d9711aca454eb7806e54c2759c27d2a193ab61418f029d570164a814ea98ab24f7a753c05f28c91fae21287ea89c71094271430d84220c323ecc2110fb11f6e10887da8567083c159476b841e1daa71dc5c31c751d8e1e9876284b701bc12d4ea58cae4eaa750c46727c93a661f195609d1b16ccabc4e8980f2541a740c27127a939f61fc93489ce71a0435e4e6da4321c4438c8717242d38b62e78e2c8b1f18cc2c74e6b809e527a733c3db2bdd398e2da961c9cbf0a84aa54e5b89265122448c07b1121394e1f992a1253a394a72bc3f92c51394e2e18e3b03f21c040b485429ca3167c2ec4e4f8b925802726c5a3079e15742eb93032c6d392e993943f059539169c7963501d1390e205938f01864c4a720c16103e938f62e18899114a4a8494e880703f657d4171932e9c770fcc3a74e3787a616a43d4889b03ce566c95b4e3587c2057437e833a9c6709449d24e318b7e0fb438396091c3538b61ff8117040d38ae2dd85d69c530f8cada4e2781c657ca712c84d0bad388e2dc85a30bad386e1be84089c17064ca214e0387660e9c1664df787be07c2050c0bf006202826f9c5c102de07e26f6c2ff26b937962de85d92682213435792a1272e03c40fd4de18b9e335e08392a699a7175c663d33d0e9d2e361fd954e93af15e42bb83ed0e0e57443a7489d82fe0ff41af486f87720ea411482cc90c30bc417a80c32b251e761ee957f06711d8e2d481e88dcf1de40fd458f808e0b1c11f44858c5e3a7a1ddc02f0c2a537431f802f0c2a155c9eb843685db0164a47425b89024da2125c487289108960ee81df05d9046e39f809b8bce1d5204bc3230449000e0018ded0136025c034811a812f3b6412d8097049601bc66583b48497390412543b59d8a3b4422c8eca812f026c720825b04f2025c125c7630009025e1df858f076a16540ed806f012e01b4035809501260bbc2a08cd7171a0eea04dce41013602769c580048137092c12d82790b1e1654037806d013a026c034806b0a820ed41df82ef03b62bcc5568adb15fa05bc1ddc79d1d49092e12d8ed90b1e16541dd800500de01ac2a0824b090a3ccc7528f370dce146c5a1448584f2096c1dd8005076a01b41df806905de1214125806f0b1e165403585411db2076c373879d15f20264a51479d9d420b7472646e7999639aa242c06f0b1e1654035854103b62c6c5798b1f15be026444e8ab084970eec0028ed91c9601bc12543bb9c824e2a12dc6e704b601bc24284291c824ce443784550a6651041dd83b506d10b8605980b5038e0a9a12dc0031bda39043ce82e104b63b641df83b519961d8c002806d00d20bbc4eb88611d75275e0348e4e90c301b49f18eb7297e0b7404a8b1a8f3b096c76a42e1892e1b9a12dc00304b6126c6f6425b9db2189cae38ed91c96000c13c83bf076a0bc412d82e10dce01a4b21879d10c2025433e4861877e0eb45828af305420b2a3cec2e100121b9c3b1c12127151b9e0018dec8b3300ec311935285c33b644eb8ed90c4e398a12dc5990b1e37dc430824b8b32163c03484d28007) (ReplayFast.packedGroup 6 0x5bde2a78b9eac4716f41f59622adeb164426956f39062176ab15d62b16095b762ae872aad6f0f3458a562b85f62bc298ed29d25420ad41fd931cabff041cb155587820e58b2955c3ed255656b2aa5c3fd1bc154a60b7855707de552a293c52725dd4c56ac388ae8e871d0c1ec96448e875adc66b966f07ea4c546ce8ce7192e30bca94872f07b657fc20986690e86355cb6e8d22aa5336746cf85c32cde339c691965d1aae1ae417e8ef30cd2481c45592032a524e0ab78c8ab1de54c5698a96ef871202eab6ec1092db957fe2c395ff04f14c5698a83db2c891d0e35c82fd240e1d0c9015315ac8a0f5c98a8c16ac8b0fd420b53159a9e2e8498a9644addb097c36082f2ad6f59bcb5b95a116215ade5ac8b210d722bfc17e8669240e480c9d1d35f0c9e4e8a9c1c3d30f52226c3b19383019e5adab75c55702de552eaa58df2add33bcc9728f1eadcf16cc74c4cd78b9e0fe466b56e58b4e3baab71c4e51ca55b8612895d2adbf4b9439e56dd856a0d0e1e2834305dd4bb631392ecadb718dc37f4eed8b663bb2b6cc5b30a195a16072815303d959feb42967eadaf0a9c15280af0ce9439618f831d21c908be1c8822f014a0a9208ac11505e55a9634796a4adab07540eb8bf2ada716c4285567182f259c2b68d5750e5552be2e794ae9f8317347e04e418b660f8c0728e40ad9f15b47834743a8f24d7c3148742ad9b081463d40c98d160322b65c2e723855b262e58e529c5b064c7165541aa820c9ab63c3cd0e795b162d9939ea33b04348ce80248dcb197437256c38b4a4bbab60c497281954fe1f9953f2b5958062e59600a8230fec12883f30b8638cca088360ad7f353c6a686971a813dde1b78f771dd55af61f283c4a5c30f3c97056bb85961a1cb5cc6330d451ade09f8167219d199635b86650da55ade34782ce8dc71b8c37f4325879e04fc1928eeaacbb0fdc1eb965cad6b0944b59c3fb29715ac612896af87f64baaac9c3ed2b255ab624080b2ad2f5a5c3a856ab8b525a62b54d2a1253a4c72b53c117272d5a962d88746ad471d54ad056a187925a2ab4fc3cb080d573e1fa95cead3b58bc6cb569b87a23c7ab4bc3d32d2d5a661b791a51dd55a5e45588b32d2b4afc7a1566d8426085415343a187420c24b3656938be21b0ab48c3f92d1f0f5c20b568d8b525912b45c3ed2ce55a263fe929d2b595a1e2e693ccad074a8494e8f852bea03c4b41568586e20ddc5e356838d5e0be2b3ec3f72b9d57fe34795fe8de70fd4b3e46ed8dda1bcc2f756818ca61832b3fcd8106fa2efab3ec387082559ee12892dcacf30fec12883872cf21ee44588e3b2bea1c043579612acf30e1c1f985c31f0a07e407881692cef2e341dc8e32acbf0fecb2f4a8395061eaab3ac3ed25c34b843ff967386e2101295fc3d3257d59c61898e32acdf0e1c05d566d86c259ae12082e88edf04ec0a0876eacd30fac203566786260f12b32c6af108d598e316823cacc34ff444c92d0acbf4a8494e93fd07724c72b2ec2b5114e22ac3da931cacb71ec445292eeacb34b44b2bd2e52b59595631486770bfa1bfab29c62d059d59460c3964f8b964f32b22d64525a14afe3d4889b257e0c8495b48a787a616a43d4889b114d4c761f9931cac9b17c437f48a78ec6229c39e564b8f52079aa52c04f29490c963d587f10649592631486feac8f0abc3f9564591461ddc775564385a20b34b20c047299558862408540ac3b10b4213850a954316c45505617808e011419b5537aa6e1ff2b04c5cf258d5806269844b09b91a2634484d295430f845508748abdf004c00480e8abdb170c1f981f89f0b0fcc7c2553387be54caaa3d54700820cdaaeed3fd0ff954ce0aa95332be557463ac9156ab9b0f549c255c58eb656d635491908a4f15e429355a58c5a18a419e55a387a64afc0508762ab371abc07882f2ab2750543a85589842e085417855878eea1b3aac1c4a5273d55feafa83f30b86561aaa3c3372a8e08eaabcc6330d494f9e39993e6aac31afc360860c831f063c0c48024aa9f1394289850f0aca50fa41dc83b0a45519e2e792c728cd553637e9218aa971edc541c7a5035d29fe53f8a83004954ceaa39533066d4ff62e183f325424a749fe5547866e18dc19d55458e021522aa1c3fd06c13cae1878f2aaa8304dcb054aa1867218cc550553f91621ee46f95537a53a38eaa98c63325d954be1f68406aa4f16fc293551da57a101aa8dd2bd256d545e1fc92a68dab199c36a55158b9e4acaa80d29d296d4b362c985850a1909d613a9007224209dc8a651c186fa24ea8d2d2cd080946760be9442a03b40748d291c1207d407680e82770506467290bc1832bb940ae90b8cf306fe2f1a7b3c72f07ba3d9c166858706621d22194c3dd0652540280ed01d04d640aaa89c65b0d8550463808169282154362c580dd0199542e1e992be8ed30acc3b455078eaa02ea9ffc3f30b864ffcafa54b987e652e29eac3d327a95416187835ea93f0f4ca4f5503833e3fdaa80c2c1078953de1018071254d53be88f909b05ce44faa76d4e31bfa0a1c70654e39bf23cb41458f3ca9c30ee416554dd8eb245faa6ac03d0165528ea51903684cf099c13f82732211099e8018267200109d6a6a827504e6403aa6ad1290516400aa69c3f12b59533618794bf82fe52fc44e468d8b9e080c34692a6a97f))))) (q (q (q (ReplayFast.packedGroup 6 0xef472e853d06c139c61db83bd06c139763098e711cb93a0e7418ecc9e4f3b1c792c45b1d993c26784845b08be3db2784cf8708ca3da2741c45f1da539c6766845708b64c9c7634e5d85423b5a309c2a10c2639c472e8f8a9ce3184c1508e830526225478d4e5d8c260a841318e83255e0a4c78d8f3d1cba39a4123c2dd00be091a72ec2a10526184c79e82631d064abc78d84d11f6a191c16f82488c270a7414983b7077a0d7c14986131ce25e4a309c2631d064abc309824d0c260a4c74193571cba111c78a4e5d85260a747868e5d1e4d39c61de83b705260a741b08e5d890214f2309c26305260a747418f090c2621ac98292af0e66165c1e1858d0b0a084c0008f311e8a10a432e86e51eb618dc72e8f11279e3c9272ece8104920b7c7ea8e5d279e39c27eac4c71db93d161498ecd00ce3ae2798c3bd076e0a4c14e83609e5b1c6438b8f529e134abc7848f2d0e323d1c3918f3928824f8479a4e83853a0a844058fd51e7a3cb438f8f450e463ce427f8f310c2a10dc28180391d053f56434829d05260a8413186131dad3d6e39987310426109c31c860c8c271ccc2cb83c30b1a161410986130852219431c86e52f1d219639983c1076e21947a694271eb6196498f86c290cb10a439985970e620f0c2c6858504262194372860d0cb23f5438c8f7e9fab509c38c8fce9cb33f0ca138f7490cb18cc31b88650c821c7c792486590ca1c7c7e3461387820edc3098e59098e0bba72cd7931faa3d4478684c726c23962bc9c63f0c823c527eac7331faa195c3614fd58e3e219438c918f1faa1c8c7d5811b1fb13c9e38c8f26af1f5e3cbc8c7230e2e3d82bc7d78f1ea63d8427f87111ebd5e3e38f8fd39fa61c647d54fd389fe1c647ea46138c263d447c994270e3e1c8c7b48f9709fe3e1a309c63f0c263d6c432871f1f863f2c3918fa702363f4a309c63f0d92509c33786132f1e4a34788578fa51a3c34792872309fe3c5a730d78f1cc2395473a8e6eaf1f4d5c9578e811e424fdc78a578d8c2a184c7bd578b8c9a09947539789a5621662baec3db2eb95e1e0368041052602d2295c5e30a555e1631a92a4af071a5c3e4578187b207b2bbfc89109724e7abaac3ed0b425d52bbec6b926815dee1f585bd268d5de62e483f904055dde017861b086d089e01b8621044d5dd624b93688287067409380390285590619896408a2b01ac01f8514aee71efca795771a55e4f82bb6c0292ed95dbe02c976d84de022a9c0c64d270121ce256803510e6217abb5c03b29e54436886912104d2401abb4d377251d5cdeb9b95d6aecf16ac28557658b7a176499e8e3a83e70f640f957638b8a567abb0c11309a5331e2dd8cc6aebf15742ed4fc187f23f02baec7530e894a962d5856325490b4e1ee822905a55d6e2d485d326024adaa12d63b0d461ccca12575987b65d5e3a98416aeab0f347158cd3109e216444d880729161c542025597861e0e14acb5753911e522aba8c3d729115d36418974cae9f5d2c202574d8ab2176aba5d6f310095d262ed87672d155d1e1f995acace70f24b3957278b72153c2eb56ff879e079ab7bc3f119a5414e829846908c6479a79bc5b31e6d0eee02d83ba90ef00b443b567187965c9ab1bc38b2ce13ece2d08fb29c9f16ac7274097806e025a724c6291c911afe1e79636857b1afc15e5589877e000c34783ad05a137961f98de490c3562443055bd879a56f2b0fc5c32c3d56a61f195a8a92b05a4a4a47c98b421f22afcc0792bf146961e591a4a67f2d842a88c028f3b18a43ce4e3d87d238f28e9c5bb267e175a860c55d2ded42be8e990af21820b7c85951d3a3a65bfc8df405184620142a26c215289946968d281e8a9830524a605745a53a534aba1c5a30b3e3002ba0c4ff06755cfe1f58df2ae7b1ea43b180cf07ba0b441dc8e36a6b70fac9ad56f585c63e128fac5cb0a8116262c496f4a3d701e422a505f8cc21832829d1eb08ba47d2824d22f2092414c82f503fa07e40e422d903aae7717c422a573987c21d22b9bd7011161331e66385d8ae6b16ecaeb573387620e9c19c57318bb61d9c204572384265c8ab97c5b50e9153b61f69340a9c753b4a71572d8b42167c681572b8e463b5ab94c5a10b463112b93c3d31a653d661ef8f58ae4b1564b92415189d20542b92c55d156d447e2d1859f15a14016802913b04ee447a795c1db1e5553b6a76828505123d5a925c5bb0bb148e61e581e8a45f48bc91c845d24955c8e10b82cca0a7116c829522f88c611a4917552f879a54bab90c68f00055c7e2ac895cae3b061ca824e458b6a4bcc0618e44ae374c0439d4cd38b76334ab8cc3f30d755c5eb868fc4ae2b567c1ae853eae1f0fbc3d954c189d25302188c2132e1d05461888150a9830c44a6057138b42168c2cf8c4c89f716842cf8b5089df13ec277571187960f342a78c52ae1f085415253f985f64fe27dbc03f1f6e02da028c15900a15c361e583cd18353d76037804101691ece2de87b303f10cae1958f5c8a6f14dc2654181830215b42a0570b80e201cca8257098b42167c65c57078b42522ab82c4e5273e12e42a0562bac562c22b81c5a10b3e36ba7c8d2db1f220f12895c2e305ba44aab80c8310bb1474e17182dd23a55bfe17391fcaa3b0f34a8e948a9d5f08a475756fd8b7a0fac37356fb9eaa07eab7cc3ef0d75) (ReplayFast.packedGroup 6 0x388624b824f0171221e7108f2904ee21c23f0c613088208e404787310b1a164c7b68fab2f363ea43f08e911d2e17c49c8870e8fc3110439885930b1a221c3f08f169cef21cc71f4e658a8e3b5a70bc7110a623a2a309ce651cee184c70b44899fae3e0c2448e9c9d2f012ca7c4e8baf363ea273bc7111ce337e47d44e658a8e3e842988fbe8c275e6c04dc7010136184a70bc5470a623efc3888fd68a8f151c24a85930b0a142c6fcc08f2a3e4b326f3ce972a3e3f1a2a3c08f0cf9093e1e083af0a8d08e622b8239049e4c9c7988de70a623f626f3c24f08ae4c9c11c8f311adb3e74298c5e7071d0ef63278678871f1cbc3aa424f8472115c04783c1075e0104127838f2cc608dca52823d0c6614c47c58f09077a02e42a3c12105a10ef6036806b076e0ef40e38de71ea114c6047838f294a0104b31824f00d601b422b8547024202e4763845b08b23e840e39440871f08e422b808f07820ebc1c780b902423b34298845b1d8e39ac66582d08c6f023c9e18e6a8a6308e412780690032163439985970e62084c2988ed6871f093c034858d003208e439985970e62084c1c786371f1614c631685310c1918de127806b047201b41db83bd1bce3d440e38636871f093c1db806b00da0ef41c7845b1ada379e1b5835e9adb0ebc1de8637038e070cba08f4c8c6f08e42c285931d161064939438f849e01a42c682390b2e0e3c76b85318c9e134a1c7c3b70782093c034806d05de024c00c808f0e661cc4109860d0c5a08cc79e838f2c55093e020823908ae023c1e083af049e109c2fb85ff047608f49b482d10a623c2433c8fa11f1611647b8453188ae02dc2ff83af077a14c408d93c51f7e3c942138ec6849f115c0478041016a0f042cb824f26d2047c066424f811e010422b80b7077a164c109802526d2151c7db8179026908e622b8239049e023c020806f016e3d7421483c10b2e0edc1de85930426096c260811f05ea033446980250a8e3edca60813506ce06ec7384547811e0f041d78237047a18cc1684239847207f42a38d6d1ee1151e11c846b011e151c73586370e321c44796979b27863ea231bc58d0852084c2c287330b2e0f0c31c86e5011e39ac9e18faa8a8f1cc47b6845327d23dfa229c7190e223d34bcd8f7a85f31c447e5424f847235b4700423988521ccc3988213049e183422982130e621ccc214824f0c1a19642c685850b2e0f0c372853d024a11942348457011e0f041db82391bea387470a844f09860be46f382e71bf209c43838cd88473084c39887330852183432c853d011e0f041de859300823d7411d8239278e506409a80252b8603f211ccfa7023e399479c8f170d9209c402f82388a6350640e3833a849f0494232846908ae18dc3198615083e130c298805300f601bc6fa8e091c2238646f386410982385434082e7049e151c70e424f841a1b642f787d3049d14c631b842f0b0a164c70b85f108aa130c31b86331cd2382470c85310e223872734c429011e0f042cb83af0426096c05b80cd05a20094a608236824b07f476b40a1841a0c5c05b8199083e0f042cb811f024239a471f80cd00be00947db812501423a520fec2130c5a5a02047c08f03fa0a4414a82130a7a18dc76b95251dbd207e7af871d1ea5023e0478ecc8a7b1ccc398842920bd023e047853d03fa0a447ea8e20811f023c0fe82951dad111e1d783b70bce10449cd4335a81e0232047c1fd011e3d6c32f83350e3e1c8c7e9433583fa023c7ad865f05223cb47b0408f83fa0a44bc7953503fa0a4404783351faa3f5a19ac05b03fa098c2238335103e543c3be8e5da60a5e7240fc1a7034239dc1ae87191d35111e398872f2db5023ea9a8f7b011e06b40d38e5d1ed9023e231863f00b6098c223881f0f06023aa9ac1fd0522549638f978e8a8f1cc49f441fd83fa3ae2244c45b28bd07f629e81fd0912151c71053e98cba14c438745478e5e0e1c3ab4489aa4a54f4244846300b2151a244d53d0f964c14a9281fd091254d4bcd978d27d23dec38e8f6caf3b18549f455358e621cbca9a8d6d1f2e1c747c34489af3a1224993579f9f2e1c447cd579d83fa5e6ca9e87cb260a5494bc6979d27d311a49f4579d8e5e3e0c2f383870eb14f0e02783c1075e4f0abcdc7310e5e54d2a9ed52504c654f2a9ac3312db554960fe829f1dad4f0ea9a8cc905a13d16363823890e31cc43878517278507f6bcd8ed7076e0ef4bcf82130c5a5a04bce8ec128821ccc3988f5b0c1a3d14a928f151e6a05a43988e710e021c3c29a8193030e3e1c0d68871122238ec2e181fc9e8b0edc1de8f4506c15e8638393c29e8b5e8422e82630e620ebc1db872f0e1e145c9e18f451e514f0e9e19380af433f547c1579daf3614f41098e0d0c5a5e741db83bd2f3f19441b0579dad0238146fa82632a4a4f6ab40c7330e6210a4b40579b8a7a198c15557998e66165c1e1858d0b0a3dfc7b4979788521b92bcac1ad034e3a42bc9c6571c293cb63888f2d09fe3d7abc7cfd51ec9026e397809b1e5910d62568434aa1f11a4a875441877a0edc1af4fd99f0611747104fd5875e0edc3978f4588221d5a798cf311c123e1c22e8f6c9e633cc470084611ed13cc622c84671c0914f61db83bd05260a7429e835e9d173d4c22f8f509cbb140c74546139eca1c647ec453d8c26115c14e8293076e)) (q (ReplayFast.packedGroup 6 0x542a45bc30f07ba5722443c20f04221fa23cbc2ff265d04a62d488271ed5020604087970ade04a23cbc81f0f2d216e18783811c6d207e42d881f110e213c3d4889b0ec612b47b548878b52492a42dc08109ae23a240fc08109ae1fac3cb88e911fe0f4c2d497831e3e1a5c2bd88268fd7216c21385e10bca3b1c76292c68f2f020426b88f68db717fc304870e89c30f5420b424587da1012040c24514de02042d4881f109e492a255d2e71ed509160408129884e10b42d581290a1a06fe3748137022104a6213842d2ecd02064728129010215c42d5892d037e22aca9f94d3132255b450941bf884e10b43d4889b2a164adc09b86e90a2504a604085170a96299444388b70b520754214841d00460064008801f14de175c42787a91136542c3b192b71ed604dc01880cf095603444f586e90d1e1fb4270857503321bc4518814505a65cf4a628797289a071c0df8ffb0ec102062a58a65110e22dc2d481d5083a008c00c8011084e007c534856314de175c42787a91136542c3b192b71ed604dc01880cf095603444f586e90d1e12b434c86930fda1b6c09487eb106a001c2b3892d1dd628c416994c51372513405b8081048a40b2443c5bf14d2158c44348738bce3b9443948878b7629ba439c5e70bbe178c77392c690cb4f7c7b5485b884e459a40fc89b0f52109c95b8f3b2a150d261a4943a90371a1c34582f48fc317c42fd86a68dcb01b4a0b465980ae196236bc6170cdd196601681a104fe023221ac0592eda4dbc21a463787b255ca309d053207d165e1ec8e42886b186c21a45478a8e43cc28e91708a8f146c28c90fc8a7b515c286432f8e3e45ba11cc0bb08220f6c3aa41fd8d0e5a4c35140a1814234243338cfa814319a43368dc6811f16b4bae4001811e0004a5280a12a3e0cc411c932708ea122c2468f5b2e563a1c7ab8dfd1ea25e4432f8f0d1d9609dc0fe4239811e0284a8f853d1d220004a5283311ea63d6c31d8239264e123424584751c123e847c3979500560a2c02d94e88143023c000853d014218e474b85850b26143a050c53d00020284245832f103e3d5a197c0010142122c29e832f0a7a151a197c71f065e3ea22a3cfb90e423e8229ec6370001123e1e992cf1ed5111e7c98fcf0a323e9a1decf351e8e146479c424f8ba21d5211dc48f264d07f6bb8877a824b01641378f4481434c9c000409b8aba5d52032c1c7016d00060328239011e026c3478001024a02847c58f711c1a186c75e825b1cee111a050c08f0c5a07f470284991cbe0ef412780a11f250496000809b00ca08e404781251ed23e2c20f861b0c5a08eca7d979b1d1e3e5ca2f880b0cee18ec32786510caa3e4c7cd8f150d021b64106885a847701947a88d6d1f0e08ec328871b1f3508ee0328f510c5a026c04787330e621cbc109860d047627444e68697137d08ee03282851e6904960928001800208ea229c06b103508ee11d844789823b72000c0011d7908ee0328ecc81430104357808f0b2e1634bb0400181361a3c04780a10002010403784811eba047c1278e692e7608ea000c0a10c7a026c36286110472023c1e083b700023804144866f10d24abc1e186131e210f0e16f82ec8003026c3088239011e21cc1e184471bc6590470c8001260a21aca1382f90e220d4470e400184724f3c38880011c3a219c1a88df4888f08e4144942710d64c14bbb43c3813608e430888730142198c04794e3284e21a429c83c3088e0b5c16f88d31c5d111e31e809b0d8a39ca1e1c2390cc6538ca1388690a72028431e809b0d8a1a0404783c30d7a0b5c16f88d31be90f0e047823901361b14a13802f0d5e0284436878116020f041db811d2ede022c17a805511a63952050c09b0d5e184403282391ed221cc71c80a1284e21ac434930507865ddc70243c380ca3da404d86110472023c1e197751f0e111c404951f1d1d0f0e034806d1cc10286032828704e20a247a88f150142381204dc0650136151c7c740a186a21064bcf409b8472023c3998731042610a40fe809b1ee23ec436b86331c7e14f43068f3d006a3c6c31d86591f6a0b7c1e18e0d008201bc2408f5d014208f21e1c26f00b2537cbb7409b8982023c1e083b70136184c75e82f984e23ae204dc09b00ca084c7ba863308a65e6204dc42904721ccc2cb83c30b1a161410987e101363964a1386330a7a1b944328fcf2f360be204dc4290e66165c1e1858d0b0a084c7a086330dca3d1c04d8f490e2e385a3f0c7e10a8e3d023f0c869255e084c3f08fc30c6614f47908e81098639ba3f0c86b260a08e404786c919fa11f42a3808f1f46202438e8de68c274c7c46945478e661cbcb5c4435806a10d2197c71d065d0196032854b1bf201942a584478b0a164c285432f8e463d7a032c065065e3994223871f1ea5111e732832f00ca151c03284468a8f1c7c7b2448980b600ac0d3808c865f39c42988ee680cb1f84bcd80650a623f5a032c6131dc61f842a382390e6214c419788870c7e388438785170a6a0d442448f111cfe3a8ca2f806527ad38863f085310cbe3ca43f082390a8e14c4197888709131f84bcd853100ce08e4a188819260a1222443cf711d2a517c4059357110e197c1408f1a910f1cc4387851706a24e0478d432f8a8e08e40478e97065e0714aaa85f10c660d4471088871c1a3c6c438826f1e79) (q (ReplayFast.packedGroup 6 0x29049a083f311953a4647280230c3e26441f993409d1f16ccb0e4e8b87b21042743c3cd1e3d17562d185d49cff5cfc9518fc49cef167452081d9258d39ce2d183cb2ef539c62d083cd2ef5273621389cd22cd39be281917e9cd30dc437887012ea5144e0b185129cc31d9c2024a4f8b3e293a552d581109d2a2e2d0859f151517562ea93030d7d295e09f81ae9483168c2cf8960926b15742a7893492db17dc3048e8d0dfd24ee1fe817f29d523deace8e68901f1cbc0f5c5b1258d008e47b893b004625b40f58a5714824702011c93b12da203c0f58a5707960044011801f003229fc2d389fb83ce1ea43ff8244927724ec4fd4a4193f64a445204a9d8f521ffcb454a4192da07ac52b83cb101e0044011801f003229fc2d381e70f521ffc54e968b14812a764fd8a1f82ba38824fdc9fb154a00d473049ff86e21bc41e689fe93f72a944fd8a57079a203c01180190022007c378837114fe16944ffd2ef2b4e22941ce8f4293f717fc30286090bee27ec0f5896d2dce23da4e4c3f5082124eeace89fe847b1bc48c641eb927607ac50f929903c208f41c386090bee17fc3028a9d101e272433b82fd0cd2438a11ec6090bee17fc3028a9d143e008c00c801102ce07041c989c9047a098433b82fd203924ee30485f70bfe181454e8035154a0f6c0f58a1f253229040f0880f0046004436186b9291224ec0b3837721cd07ae2fb8011253239bc11e8a41079e07844078e71154a16a496888a30eee07ac4ff80cf26c939c64e485f7002208f430285ff0c121cbc1ed8a9d0cee39c4a2889fe9ce319a4407802300220e240b389ff21be3a4c87182b504ca0d248704e6f87ee0e1c11c4e65a57a3f12537c3e70dfd203e537893b026e203c09b842d084e16cc28985f70c123a347324e698d4e5782706c3ed1c193996b0586fe9cc325b47468a409cbf109c21696d8901f25b409f880f148139661f381f49cab0e04a434e3f8b66144a71cc0e31eb1203e710880e9c5f0f8419d4e21884e10b437e85b10a2538361e496892d152a3e38392e31c7529be30485f70bfe181454e8e0d0ae6159c5378675151e1c3c3338707230d385e1e692ca9c1b38847068e169c4304dc2864e0d8c3e29bc09b85ff0bee10a430484270a221bfc47b83911c1906062e681809c2f187c53781371c2e23da70cc5110a1a1bfa70bc0ab03a53836055867709391436213842d0b621432704c72f03b216d4963486f90de3ba2700c30f07020fd41af4dfd806a282a4e6c42922e6273422d91889bf34c0c2ed4de78cd25b726f1c3f123a535b68bd914b063e444a67dc1690e021512133c2672219284e99e85d29407299453986050bee10ac2168a770d461a5c76c8fc90b35027600c80110139239630f84d509b223924f8ca030d2e27c24e8c54721e926e61fc952a91730f5cabe481187ee4d9a30fc61f1172117c40884570bfe17dc213867522b922e6213881108524562408c61f08b2119421489cd22d5203e01a8aa48fd716bc2f4461d8c3a4d4a36dc2630b31187e4e6861f22e915fe2bf840a8c3f187c22d842722b5187e21491688a5f48bc230846b08ce48c2277c45908be412a20ec427085a5b4a1dac429085a526a197c46520a902068ad916908ba403201ac429084e020401a87eb083a0cbc43983b4883b10a4766845b139a3b5a197c32f085610b42f085e50b350cbe3f5842922e61164439917e806b020422b8429084e273401a915922ba118c22f900922b60cbc27785db109e1ea444d950b256e3dac374841d038e1c7c8a3441d8d1e00c409b80cf084e10a48ac841d0032004405980b7023e44d484e8061017e1b6c297876d027604e449282d3123514be106820b0c3d13be1978035084e10a48ac8081139a457422f915b08c6402422b841d0032004445c88f7023e44d484e8061017e14bc05b893b0db613bc86980311e7d13be00880190102115c2138035085245644e6915d08c6402422f915b09de23dc89a852f016e290419780cf0a0626e236dc7d10f8a3a04370861fa2460a4c887452f884e071c0549147050e2722277c035084e10a48ac8081139a457422f915b08c640240f08735062e14bc869813f09de24ec0e391468a5f008c00881c302cd13be18b85f70c12109c19086ff22c50cbe01a84270852456404089cd22ba117c23190090ec641ec3d4812109dd00d604089cd065e117422c845b201e00d406781210ec61ea4277c84f0bb623da01ac081065e116c4e6845708b245d422e900f09de453439a80230032004400f9081006a14bc407940d26a202cc86b90f70332049c36d92bf1022187a407c081065e116c4e6845d201e047c8518735210214bc01a845900460064008801f10c61e24407861f0db7213c2ed8a7e8c3f226c95b861f087114be30285f7095a1a8c8c044ef803200440e380b3016e047c14e82972276428c88a978b22510cbe04089cd08ae10a400c801122d611a430a8465201645a41979149038e02cc05b8121023e098c14e8297226e41f484f9111224a3a049588222865f020421489cd22d611948b48ecd084e4f8c215832f09de1c648b8852f0db50cbe0408429139a0cbc8b549cd88ae17fc2fb8674937f0dc47e249b98c0a17fc2fb86091372228c3bb950b026e27ec1ee8229291e4b224dcc6050bfe17dc3048f6b0d1e511c4fd44ab8956) (ReplayFast.packedGroup 6 0x4428e8f3712ce1c6c122401190e6205c0088018902f15cc26945f7806a1c1c4cc45138a4245a220ed31d142d06061e495ca806b134c748809d083a00d41e5818109a6176c4268859253a201c289892d2e6a5a2c1fe817f06d61c04a758a46883b06042fb81db013a134cbaa89770e5e16c496385cd12ce383450f8952830310742fb84d3085210b42a7971f0302259a20ec54b0c3e076c04e81e1079600d42a788170e5e16c420e850d258e1bf409b85cd14722a74947481789a610a42168a990302207a289c1db0e5e16c4b04409d8a26135c289809d09b2008a04ec01109a6292c30f856714a61c1c2fb89590b46152c2898cd307e602744c64609820a58b22fbce8d09a617dc30481f114de2882289c01111c1134e40b88bf09a6144c2ae890a8a27134c2a58e8f09a6152c28981631cbd144e26985d10bee182449a86ff119638242db85cd1d3a144a2ffc7fd1f89144e28984d30a9610a4492891107923f1447f87fc8a2724a4269c0110bfe22fc4ac84d312da00442ff88bf12b2134c52f85a10bb6213c44d92ef145e109c21685b30a25134e00885ff0b76134c52785d689a722fc00885ff12b2134c70445ff917e17fc4629755120a382446d85cb11dd236ebaa89051c1a246c46d44d3909a4a842e585cf09a524a6008855d125122fe00885ff11c222fc4aec55d06fa24b62d18e2b0ece0912490d473109d246e0b18e2088570f2421548ffa5424a742ee8cfb2bad134e0088929131a3c5c529409d8b9e0272215c36f0809027604e84290856041c26948e9879a4eba46cd623275e0b8c8e945ff8bfe205e43980228bff17442ff80110eba27322ffc01109ae292c2dd892d0aba17fc46c895d0b4639342eb8817146117fe5398011149617442ff85f70cea02743af8a77232a46241e686c50f912366ace89ea848b0f2c1224817909e1ea440b928e9197232c008837d06ee28ba465c01112520dc449240198eba45fa008c01107ae522400c401f81e2246a00cc8d910e6008c00f85bb0bb2213494e88cb0032004404e88e91de6563c4c048e991b221cc01185bb0bb2213494e88cb11fe3bcc47448ff91b221cc0118de5002123a69508429085624841f9961f1be6172c50b48d98032004443980230b3a168c2cf8e9912c1232e4658019002221cc011859d0b463a644b848cb803e26841f98873004616f4008809d085217649a0884d25424a740fd81f91c7603c40b48701272e289c17194371526148489b4119909a5c9a00fccd7003321cc01188e90b3e006447f8011013a16ec2ec884d253a3bccb5388d8803321cc01188e90b3e232c0088019003e3c946f281189e4b21cc01188e90b3e23fc008809d272e23641f7977c9e4321342ed46ab87ea1aaa78dc5bb1de53a4e2ae8a0a9bfb1cbc1a44a6587e25df24bfd0b52d96481a4a5c3f725d5246e89594ee91cb038c1654817826e38820f5c8312ebd004643980231d2600446fe85a3102e213c3d4891b0d7e07aa40bc8732496008a008c01112951aae1c094ea8c0b172c2a440118b662994213842d002225b4285401183b223942d992c714ca3c6c74692fd1e42115c4bf80110bee08fc09086050d56125404e8429230240448c5911722da44f413e863d102d3c864398e930b9627ac2ba861e9e3716cc1ec801f1ef13c5e1f98df294cb16cc1ec801f1ef2076447285b3258e0f6430285f70d4e1d2426b887300461374b058cd70b96140c30f8a65132229a42cf8f158e0e5d92788d4a304d20a0c8ec4e198bee18242138e189e1b5aa498d4f098de25d6a749ce932ddd3b2e08482f29d273a4c763c3db29113a8e187838124313a762ae80229d3703c4b8c4e958aba175a749c8730ea9239639788730c0a17dc352897f0e5e1d547e443bf87820efa439c87311c93a46011857111c939560828e0a9c7f0e24a284df987aa3952545d57b2d1d2886213842d02ae38fa505cdf90d7d280e078957e93e35b7cafa49e193c227c49418715244127c6388871f24592786915928b0e324a024bfc9f1141524c673185032c15207e4ae881f14ed131600184c51d75203e17e92d4898b1b2c76a43bf80020b321d6c3f323a507ae30285f70d4e506c4f0409d926213140f583ad09aa178c1df872f013a4b1a1dfc5e30bce280c04e92c70bfe17dc33a8429084e3c9c76b43ad875a17fc30286c3040a008c0f584c51262152c35785db1d263824b51897e875b008c498854b0bfe181436182050bb6213426286af151628820f5c4c50d5e136401184d715160eb40f5875b139a0efa0f5ca8b0e5e0efc40781ea944310a421593412c3e0fb44c6480f8bfe17dc21484270cea4f8a1dfd4ed14950eb630285ff0d86136400c801107ee203c2c383ad077e000c0028a21270a39dc34793711ece1d2416682912c85203e2ff86050d861abc49884c5040a136440780230a9639dc1eb897f0bb539de3aa9572951739dc3978a8a92ff213494e95f512fd265600083c1075e0b32498c6af0c0a17fc3618e911d2a081447280230b763a6c45887b91062394447280230b7610a4213842d132a0fcc0fc816923ea29ec6f98f3712613a6e4728023085a16ec3a595f50e024ee442389989d2b081447280230c3e26442dd95f5116220c47288a649d2318142ff86c3040a239401186af14823a4426b8e938c0a17fc36182050d5e)))) (q (q (ReplayFast.packedGroup 6 0x3c00e8017042e08641ed83c501da00121e0c3c1140e28044f7c69713dd3cc630085f90ced041608282ee8783000c96d83d5078217e430586ff1d823cb610a8213225a45041329118878326a41ea8f2d078259b2796c3d907aa003c010840f270e27742fc860b0dfe084c8cc43c18c0e0f043058213229e445cb2489dd063e4632794c6f112e53c9e10b821907ae5c8cb9083c491b7085400b80210432550c0cb408191b60202792c6070bf23c061f18efd8d465c8a778c21504324dea773c0a9062111d62fc800f08ea10fa76fc3cf2d313b760ec872f07ce4b6a76bc601042a182c38783649da7007c8554ecd8eae4512760c9dd0de2281a491c9230de224fa75cc9dd122e04fc4a44eb58ffe54ba747c1d91d1d3a7e70689509d3b1804305870e9d2324fc521836f14b53a3e1fa83d925b53a0e0bf870f06d10bd61fd82b505ea07641f183c506260c5420e80dd01ca009272fc0a504560a92721c6fd298538ce12893309c5338a490a8713244538a638a871b24d938865868b130d2e2c5270ec4ef208d0efe187850d0e6200041df848506713866009800901cd38561fc97589c133d540fc433b861e0e1419d4e058dfa3e54a0d4df5820e510a67dc3ff002133762a8816f07e61eca54ec84d1d292a662a885d694d30f642d78ffd14d2102a549c5cf14f74a9ca7b895294ef15447114a7387da0df4537d5ad25260912534d77913a639f252fc3cd2b6e101a529c44b23e9293e1f6842a883b0ad420e4a4b856a4c3c20ec2ef25b2107416549fb879627ea523c1370f52542a520d2a10bb928e61f68a3187925aaa298c0011d7a0efc75a853104fa3b5a008c5c9269200441014a2f86d60912513c37d079a39fa510c7a91136542c962873a943f0fb46694a178de20dc4ba9424d805a09a402c93d3049927de16082c5078927ae13793d093a7030c0228010939b4a9c1d3938e934f1bf4aa7941a934316b42e483e708163ff4b1a93490406030c00847db9d024dd4aa4402980aa00a4043412b82561f6c3cf817493330f341809668931b22ac45887a90f7226324c8c89911464a843bb898dab4607ea4c3c5c5289519e6313867880230044954498180223f024bbc01127c925c60088f90829b00440a6418f8022063a4b6c0112339259e008936292c30044ab0468d80221a32087c011021d0436008810c82170044085495980223df24a9c0111c8521860088860890b00442424935802238a20c8c0110321056e008815a8df7004437d492980224c4a492c0112b85246e0088f0092230044a2d490b80224e22482c01126951836008860c804b004401248ff80ae06840434113823e044a477c04b295123869fa952291b7236c80584592011236e233846122b1232e2d085bb19a6175c1cb971a8b2f00442cb48c5a8fe0d8a438d32901dd195e95b92e51c751846760831f1dbd0be677382f91fa914c6399872f11950f0631386a4877b01b414d941885f323141de8ee700021cbc75e88ef05f20f0403f82a90a621d5426c8af88a6314c42358ed2878318441de8ebd11de130432b83c1076e0bc417c80011bea0aa470a86c905be337232bcee7075e236ca448ee70e5e0e1c47080b88c23184477385311d05184675e88ef0c223b3475c8ebd11de0be4bd0461185f200043088df51be23874702861710e239d4bc9461185f200047718eb90cae185c30a86111de2332c77e46579d9a21c473a86571db923be77383510a623b8c38b8ed291c313643aa48db8e5e1d5a462c3bd1dad164e14b80648b1b16a48d245858c7e1b5a223c0011d690ef61de82990cf90ef677385850b260ef43298531276653d428543bd9dce14c439983c1076e0ef432789d2877b00041e08ee7118a3b3433e83af0e5e163439988cb059a0a8c13185930a7e1cc42238757071a592446d8f311d7234dc94683bc91b716142c9862b245210fa223c00107820ebc16685930b1a14fc70a8fa7088e118469b48cb8c4e1a8a462c58d0b2623141a985310a81231639886510e1d21ce09094d490ab00fc03581b50165207e2f8870e902f0dbc73f461f89ca158c2854605809256ca112c2b5171a0fec1e28e33000601c434782250599143600883fb056a0c3ca1e92c103be5624b0b80252e162152269c3b907560cda216c27d1f4910a600880df26d9109e2138b8b06e22e22213c37706fa337a20ec0110c663a7a112c011044a0012006c00d277d02760e98345039500d68028035201e09bc8944035851209c4801402382aa5722008c873004600d404e84d30852109c2dd8011083a10b42a5861f132223fc3d38eed0a1a5c7c70c8137251d10b621688168a1b107400888730046134c2138eed0ace057430f850d103d10b6380841d09a610a421681870c0922fe1e497488bef0e14a64441d802221cc0118035013a134c20e8991133215647069755130e287c4d3441d883a17dc40b88730a9e008a40bc873004602742dd95d72de622c22fbc8730046027400883ed14d215642fb8cd2883b1c1c54980110e0e29a443980230ab216ec2fb85d7109a4a74779841d13ed17de43980230b3e29ea1dac36b2cbd00662a78cd280230044439802309a6109c2168f37148100464398023013a16ec2ec884d253a5cd43808817076a027443980230b761764426929d2e6a216440392a109a6109c21685f70bba) (q (ReplayFast.packedGroup 6 0x1a3c00183118cee0f120cbc2150796065c4bd8949020a25e410b89f2832f04140cb891313ba0de4486419786d6084c10b88e5020a17e410a800f002e008410c966d062202b417c8a0702ce089477893a507ca4ea40cb8535141f396c2884a0786d608641ee822492270df4489499f933e085410b8a0387f6574a4f4c00f002e008400e91a51402168c53f49d593960e2c4ea499f933e27a41c588cc93d318042fc821504265b5c46649d58c0217e410a82132dae272a4cfc30111f625ee082830113ba267a472c3e311c9245e1e089e3122e26a417d88d113aa04144bd494992923f124bdc97b13bb085410b83fb05e20bbc3578a02923f18042fc891e922f245c2fc8215042e2774b36912113d2115c9a7915105be27541fd82f093bb085c46889dd13e70fecb7049dd870627741e089e31e6e245c4ea83e9080a1ff4950929d1c1a27ccb17897b13df3e1417195f4922f0dac4f789171dce23424f7c37d0782278a4dbc5bb2f05253630385f91df9247e26d8674920f007c4a646b792aa28b400780210d6e249a33bc677134625bc26c875c849b188412648f780c64f449de91828cef27bc4b788f7136e451433b8f4d07f6085489886070c02003c01086c3232a0e0c48382df02ce283c48f813f21b928062d391a4936f27bc4b781990c0217e410a8213226244748a2867701520aa480c867500b200b404384571bd61dec8ca8895098245ca33bc6010bf2272c33b91890cce135c4db49ef842608541318f3126a9268e39783f513233c9c1e048f792de181c2fc88f692df24fc3978e8f11ba23ec4b788c71dba0f9c4c881f1117526461be83fb11aa260e17f92ad2bed25be1fe8edc92c70fdc793494da132429c16f909a92870f2cbb445698ad23c1a49fc00f003a039c10b821311a20f941654923ac1616b473185030bd1241e4a686b912dd22d61e585a703cd227635c93fe865b4c54afa4209945a15040db8a3d1486082410a8219113a0ff445a892302fe0da43808e9d065a1ff494e9734916b06dc51e809b148522762a081b7147a290c10485a3113a06dc51e8541148608244f783eb1c65227638a8721143d08262d188b504120444b838899114622949508831100e5c9c51a832d13060fac2de8f3f03f6177402e8475824e2642196c21504320ff40c98a2f06bd06de44e85630a820cb423a81b71d8210041098943074e0fb44b48962836f06dc44e85f9001e0084305890708ea0cb4523854088eb06dc2a0893f07da0df423a8a07079610143ff87a9140111d644e81b7150e0f74503432d836e22742fc800f0042182c483889d065a1c042d584e5130e11d49a6861e865b150444e832d07da0dac1e584051e8a1ffc3748a6e865b0cb444e854107da0dac2e283cb080a1ff4272854303262a5246dc6e91e710cb61b5889d0b8a15041a98ec11e520cb4272959f11b6085c12287fd1ca6268c74f8f2a9e530dac44e8541254a04dc1f6824513f61ff42bb95849d8306dc44e8a878bf2003c010860b120f1bfc0b392a4836f227448383850bf2182c37f856b0b8a16ac30f92a5036e11d4acf49078bf2182c48386ff113a15045438ec11e720442760c541113a241c54385f90c161bfc0078213003a16ac30f92a5026e542c3d888a51ed61a3c76082cf087e136c0734e338796084c2028f450ffe4e0c7604a878bf2182c37f8a4306e20fb41e584050ffe1ea495281372dfe169c5434a959ca6268a537c7a91e75241e44e8215120e0e9cb8e49638b520f2c20389632a39291e1ee894294032a1c2d383cb042e084c0f480cf059525ce1c18e3292d3085410b8a012ba623424b1c6e90ffe291c19e49438432084c0dfc339037e0cda46dc3ed0796086410985a91e8a3e044fd489d8a820fb430586010e1e085410c889d06d60dc41b2836102d2236c1d383fd120e260c51a95ad253e57b2483c21904264de244ec3ed113a29bc54a489d87da0f2c10c82130b5222747a289fb0dd21bc409b8a35067e0f744f9489d87da29ba2a0c973079a2274483837d07da15044b194152b5915061f6896912e62274483837d079a17142b185ab09ca10143fe8e531286076c0c98e0b0a82132c74fc44b05f125a64b9889d120e026c4b449518e024ee24a4c7fd25424a747a1489d92e617e4305889d12c6061c4a4894307d63a7c37f895106e23ca473489691ea20e2c4a38f531c2e0c044b74f538ad617142ce959f08ea187a7a8c89d12c6061c74f89511e520dc42fc860b0dfe10043ab922a9d3f085410c8213070a54141d393789cd31684732c3cd06e239949774949913a58bc4b1489d92e6085410c894912862274ac6817f07fa0e144b4836912a216842a78e68929325241c28e9e9e9f1684b838ed7a6025c9a4a4c5171dae05a42e083eb12e60f344a4895106e238224a4c2190426057419b83dd12913b361c1821904260ce41f08ecc9e9b0c44056966d0c0217e433a4ecd87823b327a3d6e30ff93d16a8d84049e873e14acd95f49e83419c883819b21d53cfe2de855d1e7b16842eb4f3baa163ce609b92a4820b085410b83ff02093cde1e489dc9e6b247c35f894c93d30c447a789e89cb316d472c4a0193aa278c17f8a0087830fd41e0497f8d5e25fc17182df216127be378898287834a642fc860b07821cbc37f8607140e3b043528a0113de3f1a1e0c3c11dba) (ReplayFast.packedGroup 6 0x4c9427f94d7232d2256326806704ca22548b297891361288e992859893634f447539193098e42a244ace5b006519be263919285c311044d84033a30e00cc33794b10dc100ce8c3864d04ca086c120845708c6116c22f901722ca45f4019866f00860b8437080690f7a42a49578ea68cdf461c10d8241210619bc22b846308b6117c80b916522fa00cc01e82e11c3257bc2d983e30a02102a337c06704ca19bc80b8895143700b43bd808a8cdf185c3268265112a202c434866f0d96463c665949122c9281e74090a893ef14248cb40338c9a0994090811f210642a40198ea72f161f2c8b293251cb621248c349dd8f8a204ca4849b1936245c24dfc5450a8e33e24d8c26527b526be26182f2932b0d3c87e498d8e3e4552447c72322a915062d086f1111e4bba242c3e72e5d0cc619894ca88eb049c0ce8174888f0104a6843bf8bce12542ba42c383ba2494ac4420787f658e415a82ef04ba111c17a930f077e26f435789bb171a081cac483c507ae0b0cab68e0b2c5a150423a8b9519ee29cc6834475890a2e2c5c48475172115065fe8c0507da5cb499f91d2890b16a42428cdf19ce33941f6855123a512162d48a391dd633cc678930314ed11d61f685bb2d2d0b0e1fd9639056a0bbc12e89bd088e081cac483c5078e0bd498783bf13762e34161847518da2f94b3a8c5e88eb0fecb1c82b505de09744de8447040e56241e283c705ea4c3c1df86af13762e341f58475090a26bc4d88bfb0b861d449ff93fd0b5222c43d387fd03ce1ee412281271f0a067402e898c890b0dc42a08fc488eb33acaee96a085870fecb1c82b505de09744de8447040e56241e283d705ea4c3c1df89bb171a318467b8cdf2cc22ff2103c3fb2c720ad4177825d137a111c49281dd078a0f5c16183c701c2036c06782f5261e0efc35789bb171a265423a84852ada063c1b182070e0216dc4df8d031812342c2d394ec937f26fc6008c072f0630124dfd38311561d2a242cc6b18da2f942428c6488eb265423a8d0319d630241f5891186e2280223ac99507d609744df89110d2e11d46718c0119fe16a476f8b8f029615c40bc81cc922334046038ce90b4a3b7c5c9814b09d205e448849bf932a26fc4328c06937f21946008bfb1e3e229440389be932b33d467b8cef17fa121634b8864888f0ebc29883af07f61cc452580cf132a4c3c15a82ef090a1a3c00088e52c720efc4dd8b8d088e33ac4328bfa937b0fec1d48313062a249452549bb87f60ad4177825d0e5e0f944dd892503ba599a4ddc3e50e5e0fec15a95892666292a1dfc3dd077d23561e593448ef30dc4164447591aa2e3c4dd89bd13ba0fac2de89f71a0639a43bc8ce3199a07ec2ee8afb02ba389c1ee805d06763004374948b08ea04424fbc8d5171e286c4fb83c9140d286e1b88a079c6a338a4fbc9dd0b7a3f144f4d701100923564ee83eb080216f44f4855d0bae1ecc42788590f52201c2158ce3061e27dc16483cb11aa30024fbc36b033a48649478c0093d70f2c3fe87ff25421ea42ee819f03cd27a674a86e9109e216444d8807291610ac68186fd19c527762cf972d2e864a445c783eb2c16058c671842b03d620124eace272b51269e29a8f24934300044fb499f8ace390a4c4c5b1134d205e1e488168c2316ecaec44478c22111a477c00111dd261e01c843889df1184277497b8002529a4b1c00129f9255600094a8927f01644f54453807e114a49ec563130d249e76e89a08c3f16ac30f43bd89360ef2372c2970dc9089e1918226922f0004a5d43a1800237c21a1c3fb06850e761ce83a09227076ca33490d84825252194c001065123ee0198f028d3b09fc34e479d8c4e1e72195c0010655235667783eb08563a3467146ff89ca15945294541acbe1ff2188d58b109a0b6694e9746859339842eb4197922e085c10c819707ae5c8c3478003059219dc2fc42c987ae25320cbc197122e085c10982c92e460b3c94b83c707ca0f8c067820905b2296c188895485b308240678541036e1bfc1f482fb11aa27a41b582d9139e3b9c74842d983aa033c10a82130ec61e9c3d888a5256e0c6418f87f305b2442246ac541120216a41b891a48dff150451483118b52596c3b142c9832e245c34782c90dfe19dc18846ff8d1e000c10b82190bf20c4618888d505fe23ea2fcc72f2d790c46109821711ca25342a083c707ba082418883e905fe0bec55385a92d32275449e43118426085c47281b70a82288c5148a1b06023dac4d688a30eee181c79a42c98d1e245c2fc80cf0dfe0b243478003042e086439783108dff296c432895501c623722fcc917042e084c165891707c6255434783e514b60f745168f6b11461ddc2d48eeb124e17e430586ff0de23cb445dc8dd1366181e1c58ee6832f065c48b8215042e084c30388bb07ae204408e82ca9177084c10b88e5020a25544c485351176296a29ac217043214d245dc21504264e0c45587b51e85181e4b789171176258c4ca86070bf21a8a45dc8dd032f245c4cf8197121a078449f890d03c2065c2008217042624042d489130d1e3dac45187770ec6033c16583dd04123bac45d4913842e078420081b7001e008410982cf252e033c0b382090ec61ec445292b70dd21d6c8cc490d832e181c2fc896f1e0215020cbc2170432084c47281970a8214d639783e52e46))) (q (ReplayFast.packedGroup 6 0xefc8cd40538662405c01491650056145c448917108ba195433c918f042a3b842a3834f00ee45544778303049606b488d90a908f2014a198c02b0a2e0ef424c945322fa14542a3402b805653ec88d8305202e12643724305812220543b88291805245948a1827b0b310246014916529b639248be8ea1232d00ae14890a9012200ac80b8303a2aa00a48b28ee11dc6092c170917100f6512447784b922360c0c23384f122f90c0e02a8029265a4592170c02922ca117401795090efa1dec99293570b324fdc88d953b23250a46015901722aa00a48b28ee100e6454c47791930496446c261917108ba016c322859926b21122048c09108fe45c2048d1550056405c12584570121092e14291428123405c02d802922ca00bca07808a80570854036803f1c1e0b5c0158515025e114c22b8487004a03ec8b880bd21520184048402b80da383c1fd8363093200aa048c80d088900ae01f821500da0c4c0128e0f077a45f4014916528ba02dc07d89bd005645c4b2894528057110422c85451a6d00a604890170056461c01493f3225d00a68a180290056461c04890170926092c28a90fd0066446ca7d890d22a9092e01591870122405c11dc2a101ab450c019911a812300a401591870a02024488d94fb22fa45542848721232d0246014804d0056461c04884cf22e1024606a80290a0245f4230805b088200b404890fd0a8e068c19a4091945e44bc014850122fa0d3c8aa809113ed087e517912e81ab09ec8a140918c4200b443b831f04fe54b2038d0fd13a642a2029c9d3210500ae0148509232e00ac027c71d22f900ae2808029a28600ac048911b009e014c8548029230e01c424884ff232e044c14e898c80cb098c1438064814745f4051888e80e300a48c3802b22fa024488d807101471064051407180e2461a051c71d232d00ae02990a90052461c86d8ee11dc6405c01580a301aa45c410f846b22fa13e4170421fa02e44bc02c91870512022c3bd92af078628b206ad017014644bc014918721b600ac2318f04814700a48c390db0056028c8c780d5068245c206ac0531361028e01491870122446c0278cc922fa1c74391919722aa0a44198409180a642a4014918721b600dc13e809101aa028c43540d5a02e461c13e84c322e20354364866e81ab118c2c24091806644bc8c3827d00860244992886b1996463c36584c322e218fc10f86d722aa115c14b8112812309f442440538122014c246901680a7024422b8053223600a48c3827d21b600dca84877d01474c94424409180a6446c019912f0052461c13e90db006e024416b82e3232603548c786cb0c3a4c94435823b0146405a11dc029230e4dcc8aa821f22e221fc182421f8c7e1b5c22f8616814700a48c38053223609f486d80370c3a1f143c086cb006644bca8480a31d5a11ac87e91711d1245f206ac053223600cc8978029230e436c01b809105c6464c32d82d704fa18c4a1f90830dc21f143c0843f0012010c1309017055a028c4ca409181aa405c02a8091231e50fc841842d1dee1b242319193098245c2048c27d01210356021821f01aa420a10fc42d0d964e4c8c740d584fa50fc8c780918d96021e7cc861c80a7436c31c8053006200ac8419017091a500a029c053202e123499340538c72013c014918721b6014c0d3819b22aa43f41a7912f1d021f443c0976f08ae10fa029c2891dc21f6c897932700a645c44bd8477052201c6447917c80a74c9c22b82892a921dec9ab8055286100a686d80532152450c0389171005244bc0198a3d223500a61259017005601542678a3d0092446c841827b017e00a407b82d711a60a648aa869b1d6e1efcaa44029817e00ac3c787910f0e4c943bf80d5043e04fc0144071a286436c2458071225e396c993901722361f9c043917c80e3122c01993272235014e86d823b00e201a403a807321fa405c8b8912f145e446c8a1802b024e066c029800904de02448be830322aa0a7ca7296630c9e0c5c8c981450f9e4f42181c02b0d3637ac1819192847728d488d8963047645f2032c06522a9258e51a911b147a45c44b19142947b013c2674963946a446c72d90171dc2258c897826f21b606a4015805908c24f7251ad0db145e44bc8a184c3091645c43f3917d010e405c14d80430225021e01b827b0352016c77f8087232e1df49928eb71c9245523f3c03727e6405c13d805b0fce0a648aa869b1e4528be01991429453049c9f8469b835a069c8be850121b5185e8be84ff060b1c7c8cb42ed836a436a170c4ed099500ce1709017006645c417691650496461c30b82650982332c8c9918f05be1b243408a2921523a043e587cd10ea4c943f294010d36187411083050b4a00dc4ff4a2d89a2464a176c2ed215228a60198a1b898645c2176c05f006645c413284c123265e249e842e185c24594016803322e20bb44d8c4c321510cce433889485c30164019917104ca0b848c3833327a23a048c984d121510cce01687cb255e4c9450d86e10c3a115c841943f231d0bb616e803322e209944d8861d231e0bb4199918685db0164132846905da4abc50d433380660ccc8b849b180b21ef495793d111290b860199171098642a413294ff21060b8444ac4c123250b8632394ce80670994033803305c2225480b845d08c245948be94ff21060c0c8c993d10f96) (q (ReplayFast.packedGroup 6 0x80a027c02b230e013c8be805308fa45c431f802922ca00cc80b802f00b24daa027c0590056461c0149165284e464c01580290066014c2a584c1093900ce029802b230e450c027912f0066446c24b80a2809f014c0159187009e18fc2409170809f450c029802b230e013c36486cb2326463c8cd8687092e45f438e82d5232d013e014916500b200ac8c38efb0056461c0149165007200ec86d911b0526547c8cb804f13190166015918722860a2413e8287202e446c8aa804f8832465c015918700a6125c027405380a6405c01491650056461c72e805880b700ac8c3863d112901668a1886b10321df4014916500a6405c017802b230e0a24a139509232642a426891710776016c31f917d0892543c28b81990aea179c8cd40538052459401591870c2a107c02c912f00da01dc8b8863f00ca450c0398053136a506486d8039011a2064435942723264da432d91532336420c13090a90bce018405f84490a2e15d4b0c81c7037a10dc5ff94c9102a1dbc670408d805245940398059225e01b4029941921b600e401585ed230d014e0398059225e00ac8c3829322360a5c8aa871f232e014c28190da80e700ac8c38059225e45f40398297111d01ce8a1917d00e60194015918700ee26fca5e888e80cb00ac8c38065223609f48a1406580b244bc036802b230e00a40209143050e01948aa84190dca144203bc059225e01b40159187228601dc046809184fa0194020911a811b0164897889100ee14cc036809111a6023488d80412f0e111c2c98109040e17dc11b408d80ee0164897806d0122506486d88d3112214cc8a1808d210600f42c99155299253c2048d14300b244bc149911b011a420c14b915500ee01b4015918700524594260812123265034a13887121b5023601591871d66225203bd17d00ee0164897829722aa00ac391918680ef450c8be807300b244bc448806d2ca202da039c02b230e00a48b280411dea446a038c31309d50166015918700b209c48a14059a28601648b8807126c242a2038c02b230e00a48b28615228601648b88e750cdd01668a1807100b242a2038c02922ca00ac8c3861500be0cca02cc06f145e446c8a180410056461c01491650c2a13448c98867284e018c43590fd260a047c45482ed0165014e0159187005245944ee80ee8057014c80b802b093219f2015c053202e00ac11d912e80a700ac897802922ca01c48aa805308ba119c8b8917d228600cc88d862d0905014e015912f00ee01c48aa802922ca00ac89780730122436c06a911b053e014c02c88e10c36023206ac0590c4609a4470409180e24554015912f29f60352046d479231d014e015912f00a601de137914280a7464c039807122aa00ac897805900a6446ca7d90db285e1dec957807680e700ac89780d500e643f40389155005644bc02c802922ca00bca7d829f21b6066c8a1826f011a1df43bd9305255e517c49f919723265904a3c9083086a463a039c07122aa00ac897807300a6446c316829f228624fc9af919280e745f49e091710056501c8974071805644bc02c802922ca00bc139809100e61f443c0881d135602348be81a121fa4f04038409180524594017802b225e1174233917122fa4f0426190fd22863be48544073805644bc0149165005e0244854807321fa3be48a14073805644bc02c827300524594017809100e645c4045877b0f1a42a4029911b278201e48be812f21b623842f58857228504be109802b225e012c0978025017a450c16e80f6812301cc8b8802b225e13448c98077927e450a039c02b225e09cc9f04071850245c2029c21f005700a48b2802b04c60a6c14a8299202e446c8aa802f00a61174233917122fa4f0426190fd21520684039954880a701dc86d802922ca00ac14a911b0c460a6c80b829922aa450c131821500a645c402d88fb210601c4511877c80e300a48b2802f2a12196403840538052459401582952236014c014916500560a6c80b802f04c654244d8407780524594015829b202e00bc14c9155052a446c13181a700ee1f143c095492152286c22e848880ef09fc324402b835a01dc80b802922ca00ac86d8039228606e48548055012220543c19549011209ec22e8467223645c4983917c8123450c0dc81ad00ee405c01590db0caa00a48b28227231e19e40488457092a45540e9869d050a2ab488d87e30245089e03b9017037242a402a81ad0056436c32a802922ca3b8430d952322fa12549e29197130e517c77f84ad08ba446c8419171008e01ec4aa41b9835a01dc80b802922ca00ac86d8039098645c422e805b01121df4982945f232e18a472341ad80ee405c01590db034e066c4ca915480ef00ac86d86551dc2245c88d8077210606b485484990cf2463c0149165095a00e4431878b0f8a4f141139196835b01dc841802922ca3b8448b911b0c46195401590db22a6450c8c984990cf2463c256885f10f2204c4c3407780da12649b44053a96a1df2015c02b005245947708331202e00bc0298457092a11fc8be91710a8e016c1a7807722aa23bc12581ad22360234039c77d264a0a42029c331202e00ac28b865500524594770889122e211749e2919700a643f40dc911b29f623bc8aa914300e60a1417090a8837300a48b2802f03720c148aa41b98cb209fcbb9405380a645f401585170372) (ReplayFast.packedGroup 6 0x12dc333855f099f456c8ba93ed22d112de26c88bc892f152c2b8856308fa24ca1dfc42508460efa246c4d91205122e021806f0165106e34786e909090d062e0834108365cfa229c48d09161354229895b040a253c17f86b90cce1b4c441929d296e58bc4b2445388a6123424ac3fd124d12460a381c288a7114c246848b12ea28242d7801187c61ebc06e840b01ca0ff40084453883e108c229448d9192122c4a295ab12f9122e24584d91191122e1e584d509b2238c1f68667040a235c17f86b91f1a101a094c41f084604a2222c489088a136446144458b86169c1e583eb03ae109421187f50fee22c4402882b080e1114afa448989b2239a243c89b1d0d120e2a5847c88a70f342d2845288ff10ecb18447d87da11e621284210e0e56b42df883a88a71a5c4138f1e8893228441784b6888f109421087070a51111620f84230d8e12c221ec37d048910de0eb8425084615f43dd81f8886b058c952442d879a3f12214c5a507871a5c52f43c1a5421ee43fe88b11f8a1c6caeb43bf8b4a1a5cade43bd8156073a1ddc44b12c90d6e2d485a512bd0d6634b8f6a82531a5c0944355879a522c38a8fc485270a4c97f88ad2e8d0d06212842102de149219ac5cd2b3d0cce1ea937c86630df40d795530e510c762ae9730860b506c37e8f8886070c0420442f587f60944178894907720daca0842eda5424a744f742e185fe39ca16ac30f1c5d0b0e21184250fd90aa61078768852b0fecb0a42938af215dc383852285230f4c3e4405b836e016a144c6d3110a57d2143c5ad0e910a1610b947101990a0e2e4818f04050a061f683cd2eaa1684202871b0e4255dcb9a427f82fe58b40e480f901fe056a13ed37703d109ee1f38e4484e33aa42eb426f86024792090c805106216ec2d085d8820b1a1c344403d824200f4034938d020a21ca134c293088d00160028a9284c300144dd424b800a0b0a11dc00513a508de0028cfa802300140084227800a0bd2111c00514f5087e0028a68843300142864217800a10a210ac0050b2d084e002898084130014b40414d800a05320f0c0052f2d063e002818e838700144b641b9800a259a0dbc00512c106b6002868c834f0014489410f800a043a086c0050219042e002810a832f00144a94191800a06420adc00502b5050e00286fa823f00144944115800a2492082c005126903b6002890480c700143064025800a009201bc0630c9500861ad8744800b008400282631e610086002821504264d5200ec0371451005e2e893c8801f1d7c9024005800a003c00b87570285005e33b8edc801f269c1e04005800a0f041eb8535129900160828115000a065c29a800f0042047c0cb91450a6a506c39f8ecc800b0454002875902850016002801713c625341ee81970d6d005e29a89e2800b003c00e81b70a6a03b40db8017000a14d4397800f004219dc96d896907c2047e0b38eb9219d04560828115117606dc4b78215042602a448f82a8822b041408f8115020a0e2c773896f1182240447988c71cd2082452388d08287065c8a2411f8c0e2372082c8cd042e084c0a181ad1366047c08289ad07d2069c4e785351351069e0d689b30b52069a0d6c11f07f226440cb8ebc823f047c0d689a3136506b60cb89790b8623340d683eb042a101c3fe92a1253a3d0c3a889ad0d72272a0d6c21704260f2c0a1c9a911ca251a08fc9cf12f2085c1098143138a5cb40d6811f136506b61f581a793520f34109819714be101c34787ff2e464e0c1f189468287050c4d981b7134e26a20a1c9cf042e084c08fc3c1023e0f5c4d382cd019e251c3478864825f0f5cb22411f842e084ca0483c08237468408d91d704d241a208dc28304d640ca08ac601042a182c10c83fd2c523a0a073cf1f01ce2262077c697091d039e94e95f681ab049c018802a817b3c44a5191a304ee46e2046d29d2542170c04681f8816f55dcba340a382d25512048c5a114bd0236add8e3a80ef13942b1854280e70ffc2fc406d845a3c2a032c4f5087a2762030d145203209bc898405b84a6045202cc7072b5a155cb68404f846225da019c35906aa0f12015c05d017e5162014d143009e00ac8c3802922ca00cc234901708b645c4037846522fa115c048404f8056461c0149165006611a480b845b22e213048c9845700b601bc232917d00b24554027911b22861b2403087cb0f9a21d443e871f2336465c08d918f0d02217c841936905264fbc89740618056461c0149165006611a480b845b22e2013c88d914300820164260806f08ca45f422b80610a6643f447b912f2f0e0a4c26188d3016e17dc103949c80c300ac8c3802922ca00cc22d917108ae224489784c3140d013e02c9155006600a48b2802b230e116c8b8846522fa11a480b841f041600ec03081bd038643f486d812701de0c743de87c30f36050c0f084c3228642a4027805d21061d8401e8121017a039a030c03308ae00a48b2802b230e116c8b88469202e01bc43990832286013e015918700524594019845b22e213048c986150d92013a02cc02b230e00a48b2803308d2405c22d91710982464c037846522fa115c30a81c710e6450c84186c92ace446c027c2230f821f947d789b08067450c01491650066405c01780590056461c027886910da4d5c3c095092152131c261919322e218f477740538afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1734272814f02c2084c0658191004a113419a42138b9a13942d981d904024a9c4e68191076e50a20d7c9192dce22f203ac9510e9d012603a835b08a606bc10985a10b76107c21284210846111c1d194850bae0e6c427889b0e763b0c7678ec908ee3a349938eb10a02012473c83231309106e2d984e50bd90e8ebaa89e52dce237a109c5a10b76084a11dcaa50bad085698b89f48427175c427889b25de162a0d7c45300ea06bc1098997042a29e2109c075035e552c47641af88de114c2dd835b035e106c11d8213121e18044c283771326582c09b83a2842708542da83d911ce518c979963527320364109802488370d6c0d78445134a2a2422982158b3e111a0d7c46f08a616ec0d78a5d12822a242cf8214835f11bc229835b0c1a106c1f681370b6a1cbc0ec847d125e13943008a3306de10ac3fe8801253a1e94b9a81af0e0205a42e5939f0a92129c228811e88fb16ec2cf847d096222f4305890e896316ec10ac37d0429106e229835b149a167c223898b0b9a165c46f43a38b3e107c21284230ba6213442787f70fde20b41cd83a30962106c193460dac160d6a237c61508a60d6c03a860d02ae16ec21284232c16297472b9463134a1674237461588020d6c03a860d02ae582c094856729b918369488a9688a7114c1ad460b8b9a165a109c195083e10842e584512b3e14048ac40498b9a107c21089b907f25e040618203042601248ad853322b1181e2b3917e8c0b39642da954f090918060b189891cb108ee2e689b907f24bccb05823b040517b62b2850e8b2f16d40838201139a58d406c81908b173a3451b450d8326061c4874447884a108c0eb85bd290911162e6844686b704a44b58597025225ac2dd842508460d6c222846f128911160fb850c86b704a44b585bb08fa251403a8965042a0d6c1be890886b717349594075888a0d6c4a2951500e90d6e222858b03ee0d6a2c5c4450252165c4b5444580ea111494889030b1617ac2dc847d2a2a23222f5c12911e9164e1b88a3e8893107c21184492d8d111603a812925224c5cb0c84450b162a242cf8aa28b1704a42d085a51501111609489fd0b7211f4222452582f2060c10b444581be0364071897d037237d2142d62d01fe03e401241ff87fe042c0ff407580ea04a449c84450b3e24ba0c4c0ff07fa16cc0ff92a70312162c10b82850a6903fe07f962688fb1094211846f83ae521203ac46f02de01d44a283fd295d085621284230bae0854426839b0fed01d6237816f0afe01d423e816913160ff4a4b439f8b423b5c9774215884a108c164839f290901d61ec939502de01d44c9859f088901d60b49461042a01d420f842122b214048b4446f8afe17ac2c98421084a16e429292ff10a2175c2d085ed08de269423c8a5c88df108421285b90a4a4bfc42885d70b3e264c2dc8421084a149497f88510bae167c2378a4c8a871c1c2a1446f87ce11ba2f6c57f0b721084212852525fe21444eb85d68bd7108421285b90a4a4bfc42885d70b2f167c4af4593884210942dc8525107a1eecaf6457f8252114c4b54535823e4eb2291c3e7000b0ff4002447987b211be1fc800488a704a447a81292dce27f2223c3d907f2088a222c4b7073e11e21adc94503ae12da149c4b909e104a609484d5083e0d6c2c9829314ce57f4746893308a628dc1bb8445152e1bc41fa8447138211b61c38e8a888f107c21080850cda11bc29a872c888b44043a98e67126250fc91f429386b6164c2238293088a1354afe8e8d0afe165c2a9842508421c1c236852307e620dc487898511160ddcafd4597931e54fc495457fa202135420f857f0ea6399ca1f91668aff29d42bf89a48b27111c149812909aa256c4b289450aff0fcc236444785260d6c22281292ef2087c0b48965088e4bfc456820529a6253a2a1c3770e51111609485bf0b86259410f89968683171c28a429386821114526857f0a8611140ea84210b26154c25b82931325164e26a844514c5161633387248aff150c2df81d52ef205a426784470b524bfc4568e15120655b4a698a2a8a8711140948a788a5351bc355444583aa169c29484d9088914a629484d5084a108c2df84b7099e1fb42a9816911565de4ba3898e8a5304a41a084d5149229442a984b6899f109421185bf1072111a25bc4250842108c2df87071089111647681298ac604a41adc34109b2237a094c4d9088a12dcafe84d906b6171428a88fd118604a4481435baad62a142a1875309aa298c544895f06b6199c26784d514c6157c29484eb0b860fcc21b88ab02d238ec2bcc70100ed133e20f8421099d150e88084d514c6107c2bc86670abe150a2bcd5fd125d150e8ad94ff22e914d63fd88928a53264c72b892e8a2b16b43a985e88a1b230c4ab8cd712890d6e1a0835b0ea6255c2d38a4c86b70d6c4ba85a7151113e69c58eed0c0a5862275c89b0f52542c46d92b680ef171403b44978a3a38ea244c2f90b350d061a08488891b10fc30f434189b20d0447e446d8aa611e2229c5530abe24ca11bc3e30f5e037420580e5046d111626c88fc877f170c3fb434189aa114c1df854b0ac6125c20f84210682299c1be866708da208441492a1253a201c7c295ed2bea38ecafb830301e205a43578701142a59ec4e043bf89b2114c22281d70b860efc2469291096f135420f842111c6) (ReplayFast.packedGroup 6 0x4621285bb16a603540088ae8888b109406a8ae9088e3854222444781aa2ba422384b101aa2ba42238b57043e2b4cb468476888f1094222c5bb16a5109606a8ae9088e2d4c2128445092a2b4a222c0d515d2111c5a984251c2a2ce41e58b55088a133e1f682ff252a3bca212c0d515d2111c5a9842515a600462d78011161d12de35783ff262112c6ac68aba884b2d5c06a8ae916aa081458f84252de10c761be831c84f70fe42e7827b254d120e1be82c8824304843cb447d85fe0fa49a3444796aa03545748447169511de94c8b2c888f3944223884c88df1b1ca7644538ece0a02226c5d90893216440396a0888f4a747798445840a2c7a212c3d31136111a211c05d01e61ea444d842287471ff44268899080a090679e87212e0d03561f985c301aa2c7c1d18b552bee22c44598831100e09045ab8425169639445a984451672101c1e48b2d2c1e386c55d44458ea64512212c0d5163e2d54afb88b3100e0e8c1f98ad3084a5a7c59c442584822d5c06a8b1f16aa57dc4588831115e1dd41d185c3169639445a98e6709aa1a3c222424181aa2c7c5aa95f71156226c1208b2d07a2111a120cb5501aa2c7c35c93ff2bee22ac44d88b3100e1e5c59c8169115e1f7c1d183f316963c7c1cc82e904823802211c04907a616a4a8581e91e3e049c018878487770e041ea830f1c6e0d6a1d1cb0f07462cb406a8b1f05da1ff41dd96a116710eee06a8b1f05da21342e183bb16ae2d5417e8afd07ae1bcc3a98b531ca22d2a1ddc3a3165a035458f82ed113210921d1c0d5163e2d5417f92991671035606a83bb161e2d541d183f708465d645a943bb87762c3a21bc30f070650421ddcb5701aa0eec59683d116aa10dc15a83f72d522264223cf1f169510de59c82b507e60fecb5a96a915fa1ff41b6840487770edc1dd43a387462ce21ddcb392d6a2bf41808b5482a309447a14111a54257b40888f8481ab054406a83bb167210dc5ab85c307e62cb41e484070ffa4a743a886af25423e1407895ed02d21d3c397870125ba09741138b0e888b1b545a14437965a2ce41f983c9080e1ffc44d8425ad862d2a211c3f70b860ad4b548b4b078f213472843bb81aa0f640ec8b0f07ee0ad4a5c94511d7a0d2206ac04902a22cb416b83f311d62b4c1e780d51672101c3fe87ff25421ea4af68f851696169c45a92390276050401540d581aa2d4c56983bb16ae2c3c1dfc7532b4103560a88b2d15a60f3c16b83f311d6168c1df8b39080e1ff43ff92a10f5257b47c280d524710efe5698b0f0b4637921ddd65d161d05461dd81d9077e2d4c0a88b570e5e0f1a0a8c5c307e6108459c952f0ffa4a8494e83fb2bda1d440b486af1eb2054458782b51c822182210c1632add0efe1df83ba883f1744a1043bf877e2d5c39781d9078f50f458743bf876e2ce41dec1212a5d0eee569804905ae0fcc47583b716720f2c20387fd0ffe4a843d495ed1f0a0eec5a588b501a6049c01540d58092035494743bba472169c5a543b7870257321d1c30115fa5ad4587411180921bc402e968d25a20444451812702821ddc0ba876328aa1e7a1adc7b5115638ecaf682158e0205a435540758ae60ef2024c0750b7601242d18425084658cc42785d882530f54acb407582522a04094807506b624e452a83ed0092169c54f8edf147e0854a108aa2842b04a41ad893900ea29541f680490b4e3b7c51f86970892297c067821487371394b64435b82520d6c2e185bf133a2a34aff88f486b704a403a8a5500920fb41ad836b048a1ff494e95d72b5a1c04b288a8c86b704a403a8a5500920d6c4e3837b07360e8c3fe8244874704a44ce807514aa06641f6929d2bae56b43808a8d0a1a5a1a1cdc12900ea29541ad89c706f601241e583ed1c1209140b487fd253a575cad687012c9e2a321adc12900920e6c50e88f501520e8c4ce835b009204a403a8a5507960fb40ea842508461fdc3fa857d0ffa22c43dd84072dea1d421d1c12900ea29540bf83fd2c5207442418a8c873704a447a8129073618244ce439b84a204a403a8a5500920f2ca088949061e164a03ac12900920d6c02481d508461094094839b12720e8c72b899d0b861fd445885eb00ea22642b383891d7e057451f92d115460f6c9c28a1d1de62a7a1d1c5eb074604a4546839b127201240ea84b7099e152c2a9816914da02ac1c481d0874704a402485a915460f6c1cd948912710e6e024812906b6012409485eb19ae26741f985c303aa109421180750fea10dc3d388b102d23bac2948a3e86b7169c5404075825201d466b899c858713240f0421582520bfc18089fd143a4bdc4e342138d2e06be17f8a5e809301242bf407583ae109421183be809301d40d780490a9615642a7895b12ca0eec272818723e906be03a80490aba24220c8c6290c4e1212065c45123e901d60c880490a9616ec0d780750aba2504544859f2bfa29749c58eed09ca10942118e8d262e29149d393b106e24edc4d281d72c223f1203ad291009215742ac8191035e152c4958075121e032cb054075809215642ae892b09ca16ec2a581d707e624bc2cf82c3115601d20d7c1af0aba153c9488932835f153c54b4191809206442a7855d042a24ca0c8c1910b761684212842303e24c5c9c583a7078e1ba4b14873b11321fdc0eb897c832301242ae81ae8197)) (q (ReplayFast.packedGroup 6 0x31f46358c9904da157421e822917ea2394100830f07060ecc26986e9026e0cc200bc6dd0b76005c2cf855d0bb6213494e8ef31b59005e2dd85d9109a211440e82ed002d207642283ef0b76176442692a103f205a436e85d10eba29946638b3d0e02207441088270b0707642da8582903b17443ae83e501d62074749882703b216d410080e303ea1f8c2819624908b58bc5328ca4908301c410b46dd908a0fa4b1788570dba168c2cf878516d618045dd88412ce51b76b17884510ae145c36e885d14ca2f8a376c5bd0bb2216440386ec90bb2114b1788570b7a176442c880707d217443ae967301d629945e0485796fe167c5328b84908b2f0c3fcc59f14ca2f2236ec3eb0b7a176442692a103f22164403884f11365bf407a81d71ce20f3439d842d05b61fe436e8319025521062de87fd100a4a8441881f90bb605a42ac86ff179920ce093802a8f3720cc66240918d2e0242003c79b000d20f65f68eeb192120ee17194ec90735d2c20348358b6a1d742c1d5e11cc618bc2c148218b462082419c3cd105f15741be974e90572d945da8359176520a617d8f18904f299461d482194ca34c240eca651b0520664038dec90235b9c63945838e661a9a155d2a70766160c4e6423f847e012c0238e58854f0f9c2da9635271e4d0c3f140b3854e0aac02080b2869b0764b6240b184da02c4ad0826d0162093c397880d0b960d32406c0032796562234dd72527761a6a400cb252c0a2c5a3d0c6530a7d15968e995f507e22b7a1a7ce6d24c902c605882678fce1bca058c4e5016209b41eb86f30aca1bfc9dc8353290d02c63d0826d0ba202c446985cb07ea0d3c11c40b18f4217443aa84e50b622004058880d0dfe15941a993b8816313942e588110aca4ee4133806b0161099e13a82670ca254e2408c67d017209d2406c67d017200d2058c165016120065808af315f61fee2cf8a648fef1ae46f147338e66560a3fac3d72b9d1b869938e4b05991b0e370863d05be37a2135d12704d6444a306c6870c9e1b0a19fc62f067d14361fa860c89a30f5c5454227902209741134457856a0f5c22b434da8a20ad41eb834d0a1a0d0c1a493d909a2252a3f3c1870dfd1f960ad81d286570cac16547e38e5e16c49cf47db8c4e594a1a7c34f0fa30d449ec47cfa73203923d0c26d07ae1e844e447c789a64b223e1c4e502ca01ac05947c1a72614243a4406b80d601bcacf47bf991e581464047bb98524bbc60e47af85a218cc3514071831a01c238ac2ab0e2a0a923d0c38704d9115e97c845705991e7e115887a8f2f43447f59007035640323c8c5f128f51e360ee87c68f0f557416747858b42167c5ec477f92fe4d02319c2d10c660b2a3bec5a10b3e35d2019c18d121600ca398c73123111dbe2d8899e8edb0574a15476989ca14fc03c93348ecf194c2a247658ab23112226c5bb08991d862d085a318791cc622d91728e4716ecb9b47158c5a19d2039c2b500e51c2e2b284e50326294a22bc047271909b6a46826c86bb010c9c9426d89ca1bcc2b2844b22e6115c9dc8a5306a60d748ab913127b609b48a246fb8b62129425380ed02b6143a379c5d109b91bb61f496728dcf0f341e58ad88dcb010c02681ca8daf0facb3946d585a20b3c025890a8d6f16f4373469d832a0634012469b8aba2aaa2c0c581298d106eb1893a708351a3627291f48d130fcc50f8ae28cf3287cb7b8b18860f1c3438583068b07160c066422d830e17da02dc2b5059608b402d467790b2201cb39417b830a05ea072c0dd01c917e618985f88cdf17642e6c39b10990ffe03796ac84031d74731418b81664d440348200821717341ff92a70406062c085417b82f60092098c2cb059e189caad402387c6008a00dc01b026254422c7d61b0b1e12120d3c5cf29ce069a32dc73f0a2111ce25684728af715ec3e8427d879609f232cc95d188d039607280248653582c0a9832925e505d60ba864b8f42001a324d60b0eba15747378e628c7f168c2cf8c468c731a8434f80628c471dc42cc41ff87f65792029c3ff056a0f8c0e1805303fe042c0dc950d254d014e0bb814700a5186e33e93548b2f0f3c0f4433b82ba0f7419d41c387c65a1209ac0dd0b02070c0dc81348b2715ec2c942b38566165a30bc3d70de518569c187fe8c1b1cc499942a9826a009211bc5af046d012602482a880570124015460b8092568a2f7c0490dd917b6024876e800f012400345eb80921d822cbc0491065164e02488408b17012442e457f809217ba2bec049106915ee024876c8a8301243b245298cce1caa286c3f707ae0ad49fd945089634c746b04495a2ce11de2f3915a88db16a47754453af0636a2223c3770a8111161e89782884b366435f8c50883b114c2ec4417a63a2132141c755082d030e96c82cb083a0c544d040458b5e3ff420580450185057e1ef8ffd0b5e3c4c0af80c387fa0a0c06193488653037424840d587ea11b2064c5770af61bf4a0d85110d1e558a008c42501aa2ba42dd8b53096210942dd8b5300222d5c06a8ae9092a2b4c397844516720fb42bb85b703b63b7c1be8b2d13f60f8409b941b0dfa08141fe830f2b7e3cac953833f06520322008c4250b762d4c06a8ae900222b4c2588b4b088a2ce41f68447091e1a5c5aa444786d6111459c8b0f14720de45968afd037f0f74114830f037d) (q (ReplayFast.packedGroup 6 0x139439783db03b23a649c794631d1a58d4023855d0e664e6406c81371b26028c062802506ee1e8c08181950366152403f835700f9120e1f8801719ae00d434d8cb709062dfa34dc0350d3629945eb469b806a005c34d83f109060fc42dd8dd70aba050c3978cd32df25c3c35782e30e0203c40b486ab286e364c7268c4b03b216d429691388d37005c01a83f109060fc42ae8f3f19a65c3c427870102d2226c35596051b25159664a8e4d17dd093e2d087350aba175c426884f25424a7444d86df2bda38ecb0281690e021aac6a94035806a02c4582962f006a1a6c127453f958e282c583424f806a176c426929d002e02c42cf8add0aca028c357884d25423e14127801f91a6007a127c3f5070e093a271c53f09c63c7c64c8e9317e900d626b80348897112c05146df913658bc94c87be8827167c2de85d9109e226c0fb886d0dbe104c61446df86b2111460e46058ab215745be44e387a6181224fc8d30145104e5da8a0b1ab5093e3858410806b005c2cf824f093e176c427889b07ea1b7c66b80351bf24c2437984e307de5c3c35b816901e2172c209877f11a61f42209c5db109a0fd4209870b87524ff236fc24f0dbd1bce2cf88688dbf59bc00b424f806a093a302c3d117d514fe64d8a0b17ed140e34b8ba489c7167c41587bb1416356c1ac8d58896b011c05143ad97d2282c64040358e161cbc2cf8017006a152c2d884e509660fc466385cb075a1c0429f81db0996545a259c55d0ab22eaa24fccd7075b152c2dd85d9109a0e6c4338a65195e156c5c240358e1600d437940478e5e0d3425385b103b21ccc227845101da181201ac59f0b76175c427882d0b961c2c00b83db0e5e16c427283ad03b23a64a31834d0c021ccc3e0814f25e6127c10b80cf008e114425984b50d1e121428186f901da1da4035911322d25c5431d92e9201a020401a803b26d50eb62cf801719ae138c43686df07b62e1463e8bf514160eb464c46df8b6216ec2eb884d0e5e0bb4051839b1d7614b2271c59f19ae0f6c532812d094b0f6c4318be916ee282c64083ad87ea506c37e8381061e0ce43478003134104b62cf8a650b76175c42692a10a2e075c1d697650b2257b47c2844f00ba138c24f84a5025a5212271c7e300061b1c75d44a58b62167c2eb884f105a127c252948501da1b7c3a484e30d1e1e54a2284b490db21b45d94235822a18e416882cf0572242c11a806290db176c426929d2542309c6468a0b2bda38ec10a8d5890d70ddc52b470b8896167c2dd85d9109a028c26b80b10e16218a051d29d2542172cb0f95ed014638ea2c8c5bb0bb2213495085cb2c3e5d94af680a38b22028a434c86916ee2fa47498df9190121a65328b8517ea3a4c6fc8c9890cf15745bb48638b3e31f45328c6e90c30fc45bb447f8b6211fa42fc3cd1a8921760ce89208137026c62647c1809a1f0201ec03d273912460a98490860b0f8418247cf8b4627aa2c7c3e30f9d011e023858e80470e44011427b99ae09ea199c3f506650c0e1bd8302891702c4008447b88f6122a42bc2b5171921161fd89728657514415a83f72b120f5c19548298b965c12413c3cb1e8920761f58e0884330f7410c479b8b460f2c46c46dd92ba2fba241c6b902850c762d0831c88eb02c4586444d8b420cc61e682c8863b0f34140c55d090509b62d183cb0591050e2ae91d281070f840a18744802f005c041831d0a2e58bc3be844d066211d41f585bd0bb22164403842b04da0a046ad426d8b7a176442c880704da0a0468c426d9c7209b2349c6972d8d11d63be8c8f07da16ec1e685d9109e2164637889b100e09b407196c7085610143478c8106f2511c62e444d976a2ddc2dd87230bb2213c42c889b100e0d52198c77d089a11d42de83eb0bb2213442788590e464a843d4889b100e07e41988355185111d604d8c8e889b11d45bb443d86023c6218ec6930106005c226831d0b3e18042ae88bf1aa50c762268693010610f41f585bd002e17442ec94ed10a221643b9880708561b7418e855d06fa0804374872d0d92356236ec6010d2511363498083002e2eb42cf844d0c022e9a349c0170d261a662d1859f18411a4e28b8017010610f41f584750b7a1764426884f10b24a843d4880703f210ac198841f183911d61f585bd175a24745b2859f0bb25bf4426884f10b24a843d4880703f24a3c91c8245024e017423a803101a2192a21ec083002e58bc6438b770b3e0fb42dd85d910b2201c2158c81087a18045f44083802e58bc2dd8d5f1752320c1f9859f2682331c2ec8643109a213c95087a9113607e40b6816b0106343c1368d6714221c0cb028d510d2638e460f46938ec63dac06980d10d261a642c94083802e58bc0418d5e8c0b047c30240839752320c2dd859f0bb2213c3d48853104a21443b983f3109a4a840fc816b02d20fcc2cf8cc70e024d0435786b701e250dc220844b1aba156c6b28a110ba21d74333847103360684041872d00561ba40f28e63183d0cc61e5928f033a3f1200bc6dd2c5e005c198881d0f365c2240ec79b0b3e168c5f7855d0c0222fc64a479b863a15741768f208663005c36e962f0b7629942ec884d10b2201c19883e9103a1e6a198c0170dba58bc198482181622b72198c3e90b76176442c8807085620a442887730f4a21345328331103b0bb470d43318ba2) (ReplayFast.packedGroup 6 0x213204dc5bb06ae0eb42ae809a875b167c65e8a6519121a6c63c409b8b3e175c42787a9109a4a7495083db2bda38ec0b487010d56109453283ad270a4c7404d8c14875b35542ea8c2286af15742dd859f0bae213442787a911360d5c65e8bf106b232fa1abd29d25420fd42e895ed1c7605a438086ab084a3c6c20996a9075639da153d299075906962a8859f19ba167c2e9884f11364a64271409b8b3e3bac1c08d20806b1c1cb7b4017806a026c55c809b006a005c08481a504c22e720d2c03501362f643c281a5083a2f0a04dc56506ae02c404d81d9006a0a9c30246338792347a302c55d2eaa2d42241c4b50ff90d5e04d81a5002e17443028565013600d41ab885f0c6615921abc1a50ba21d7c00b83fb03b20ad41f180e3025a058424182d100024ed4343943d0dc64bacb5883570692391c4f0463387da20ba2b2c1a5006a34ac0d28035002e145c24585651caa327a2b2c09b0aba145c24581a5002e567406197031d35026e04d803515a200d404d8565002e05441028ae68acb069404d8035166d05461e585a30b7a0fac0a885d7059221743d9455b9dd635fa215c3cb1825026e04d8e55002d026e0d2803508ea026c0d285d10eba005c01a94830aca18cc3fe884d0ab6168c61a80eb085518ce00b81a50ba21d7404d83f30b764a8494e81fb03f238ec3a880f102d21c04357967b01d601f22b2c3fb056a5ad4319409b87e606942e8875d0b76005c01a97130ab6213442c92a1253a201c98e81fb03f238ec3a880f102d21c04357967b00fa53241b58d2b048a026a2adc5bd1d2911d636e8c9e834b069401a8ab9034a00d400b85d10ab62dac23a8b9c8ab700d40d280171caa2dfc2d18de51739069600b8205034a00d457381a50aba17443bf85da834b15742ed85d1002e0fdc2ad93090eaa582c09b80350aba3a2c1b5884d10a21e940d984d7034a32a404280d518c9156e00b80350b76156c94c85648ab715742ed884d2cbe156c1c08d1f1d26304a088d2d1022222623d1cad11dd62caa379cbef1dd63252062c0c5182507ae37481ea8ab716ec1db931d0ac90d561e48b06806b005c1028034850316ec1f68280806b00d41aa8aab06aa00d400b855b0de61e56084826116e91bce5c3859f16f610762dd841c8ab70d5401a8aab002e156c34d803506aa2dd22adc355006a2dd400b85d12d450d5601a855b109a1bcc2e8875d06aa3b9405184b90fc50d562cf83548de7174401a86f30b3e16f42ec877f8f2a2132379c55b109a005c42787a907ee5aa415a929d25423e14af681a50b3e0b5c71d870102d224545b186ab1732165cb7f8141027600aa1aac3f30b7a005c2ec8cc7109a213c42c889b100e4c745cd8355174900d637980350efd1e5622584dc806b213401a929d25421744af68f852bea38ec0b480f10d5e1c04b0084b9286d1dfe01a88208efb0fec9be46339dca50cc03e453fa53214fa241c3e301c64b64351816187c60ad40718632825b0ad4472403582c2120c0968035002e1744302874b0b760fb418e8c7e8e970fec0ec83e3056a038c47292d90186268407d8101062639040124161890604b401a8810829f05840a7870b81f6040401240c387f607641f182b501c6030c987460583b204241308834810716d4af087e10105120e00b812d0b7a167c0d28a9c83eb097408f41a587f616cc950929d2d523d0c1d582bb04ba047c42081f482a30f2c0a887cf1f8a1e9c0d28a4083571ea46538bed27aa20f20a8d28f07961f3c0d58fc4825b120c01a815118e60df4096442b87d610ac6064151802e0fec24180350ba21d74302884d25424a740a8830f01d62134385836b27f91c2e42c88070e16306c2168c0e8e172164403884f113659c47e28d3106b234ca0a8c15100f91bce2dd8e508c0b16f42cf8e948907005c01a85d129061d74772943d00fa109e15a89f2872b0c4c11a412d8aba31cc4968be680fb0e548ab842706e62eda01ac12d00fa005c1fb81f304ba065408082f305de1abc1dc83690e021bfc302859f006911d61fb807fa61256743aa407d802e04b42cf85bd07ee3a2c1b584e50b6607cca31825d032a040409b80cb08a2152c03e85d700fe4cea0f9c3d903e64e6410b412d88ea005c096848317ee1646084826117cd120e2dd859f090631fc2ae85d7109a213c428929d0f521dcc63e84b30702164412888450e021d2c36fc6af1d951646187855d18b60dfc334872d0dd22a82241c3b70d36393464d412d8b2211d400b83f709060ad460d83ab0aba04b415a8c188b2311d42c880168d370424130459187ee167c2ad884d109e4a8494e96a90f5257b471d83ab056a3bac0b487010d563494693855d0259156e2de8e5089673bac63844838b7a5aa41e342918d2e0a4223ac735002e17443aa95a12ae60f5439a86a923221a5c257968d1831093eab292ee806b16ec509874a802f00d400b847483d758147518c94818b3bac68f4017806a005c66b80c5190e07ac34c877d2776011c25980a31e4107ae01a801719ae03146438bad07e64eec6b4855b198e176c2c887b30e02213c0b487a90d5607ac6a98d750d7e011c61041eb99ae321c2de824e818b005c66b8035018a32dc0f58b7e818b00d40628bd71e364eec458974d179903162418035002e03140f5cf1b03d622c2062c5a10b4616742e58dd71896)))) (q (q (ReplayFast.packedGroup 6 0x1ff44cc8b8e832f0f341f685a50d2e3c7c52f88991146229417f83010eee201c202836b2a96065c5af8b6316ca5ad45b041978b4a21940f380d32542065cb2f8b75084e2dca0cbcb77123a063eaf688331f0906265ef814f89b22afa0a1c16f02430624775410f842a3baa062c10f024203142e886488243048408780c500fe005c2e8875d01d6050c2d183431869050e18281a526060cc2090c10f00fe005c32c8da8821f050c09083f9018a043c66b911f00fe335c1fc81db07b61cbc0a78381061e3caca0d86fd0d160ce44d09318829f0c1442787a90f45050e00b807f1b9e04840a1801101fe07ca0a1cc470c7e16ec2ae8e4d0bae363c426929d1e360edc6b84121818a04840a1807f029e01fca9f8ae6829f063c2da80d528c64bcc06c811f029e22b445887730f723c5c632837f0759053e78d8197029e0974b3282f2832f54fc643418faa7e32da0a1c121018a01fc00b80112b3a34fa090c07f0242050c0cb8cdd060a2134427929d0f523c6c37983b7190d050e65b8c4b0b463372090c07f0b76005c31f8cb3031e311a062c143018a5c4c06f84fa818b050c03f8017024203140f5807f060a2164403884d253a154413d8f1b034e36bc6ba8a1f087a293c3808d03108a36520d3c07f060a1544427889b04f60d140d38d2a84f736b420e8dd683d7031423c8142818b005c03f814302420c14426929d109e154406281eb189a25746d741eb91361ea40ed81eb1e360d1461a83311abe34ac187943d07ba000413d41eb9b5a257462540c580fe005c0a18121060a213c3d4884d253a17443aa969103d63c6c68895eb018907ae2dd8c4b1c9a4a646c94121802237446e78cd71b5204841028d70828701fc00b81430b425c246e88f170aa24a84790414380fe0a040a1855119ba0c1465b8cb9109e226c0f58c9f068b0fb41de96c70d8e474a0f5ccdd00fe0c14427889b0aa207aa0a1c01700fe0a0465983f31b9e17441a287551b52050c31b86b91ae10a06b89807f050233741828cb7109a213c94e87a91e361bcc64383b708e90a06b8985bb00fe005c6238cb302a2063c6d441a5850206946c74345883a37420f5ccb90e0e07ac46543439c1a30aa198c55b1869085609f83771505065e2d1953f17dd063e1f9855d1c9a334c3d982151b1d062609f8a8281bf03fc0c480f9032e14d408f83a901be085c0c794ac863b0bfc5ae43058b722a6216ac2ff18310aee1ee8f2a854f0c3c0b18f592a9a0e0c182427b91361ea4a4f414d86ee2c9a04dc3451341025615d877c8107038c1c182292592134c15b814d012a095cae0407f80fe167c140827b00fe005c153809b00fe005c2ae830f07be0b5468983fb03b24f9c20085d1063a1d74041431d8b3e287c3808d13108a0fb42dd8ccf1a960de419842d58b3e29946a442a792ba305213dc27b00fe167c00b828100225674153859f0aba0fb471591d3109a1abc94e831d06860b54b58895d18450d0e21e8379125a314218ecf1b12ba314216ac95d18050a9e2dd88051062394213dc07f002e09ec2cf828084f700441f685bb12ba0c74b738c52813701fc2cf801701360a0413d801112ba30b4ace8d20813701fc2cf801701360a062a88707143d026e1f685bb013609ee2cf81a587920a0204dc31d1b3501fe0d2807f01362c220d3c3e3000906960d2859f002e01fc04d8011034e089e7468b26834f1c1c66e8ae30aa2111c2918b3e834b005c03f809b0022167c2dd85510ba2175c42787a9290606940ed8551159a3bac1fe8707164e4b0c33c41a58b3e004466e8ae2821f1cbc2da9635034e582a04dc07f0136005c00885510b3e33740d2810f04f6005c2cf80110aa233740d28add021f16d439796352c16043c1fc81a6821f0f642dd859f15da174c426929d1e362b7c1fa82b5044e1e3408741a5802e00442cf85bb0aa2175c66e81a515ba0814426929d29a62c120d2c0110aa200442cf85bb0bae213c44d884d253a0fd474592990e0e211ca6980290d5e20041a8894a813701fc0d585510a7e026c0d582a70b3e06942dd85510b3e174c426929d096e211a0d2c5bb0aa2174c426929d109e1ea41cb85d50686299458b8381034a079c09b86fd05a90d0ea698b22854f06ac2dd85510b3e174c42783d7054e0edc1ab8ad715b2111456542a78b7615442cf85d3109a4a74427839711360d0c42d82a6872f2b5c5328ac886af17544538b328687534c59242a7a9a620020d5c0170021026e2cf80170022337456e801700220f5c2cf855119ba026c3978aed14ca1294a2882b5101a14341a1834908ae252c3608638834b0e5cad6409b8b3e17445768a652d462b7a03fc07f0136005caa585bb0b3e06940d5855119ba174c426929d1e36320c08480c318e506ae2dd859f06ad06966528cdd1b6501fe04d8cd707b216ec00b85d100fe0694728884d10a24a8494e877301aa0a9c9c2836b035631e462d83ad8e0e379a153c59f14ca174403f82a719ba31ba153c59f14ca344a0d2c5d100fe06920d5cf4304ba07ca0d2c0170b3e352466e8c7c80ff0fd403f409baa96005c2dd859f0136154466e81a5194a175c532884f18e6320c0848261035506962cf85510bae213c3d48cdd075a29940d282a702124a6413084b30b210eb65fa8eeb2532326204dc5bb0b3e026c6d98357994239445328d2d0962) (q (ReplayFast.packedGroup 6 0xcde1fe94cc8137026c19b96cc89a70dec634433781360b5c94884d328460b5c60b811783ae0cda046c021011a115c08b44b78c12330208bc1170c1231ea08bc1d705ae4a4460b833706e210dc691408d8042023408b4413991609f66fa810702ee05f408a812284af169c13e41178eba451408b95871981045e17f95871915026e25b92911a2a51a46a684cf0b6e4aca046c1f7004202a425b959d09c60f2c0468a9b1af608dc04d8117116a36740678137082502360eb80a907320cdc1b583711aae02340a4c25704b20522271cc550732309225bd291096d136e1e58d091a9a0dec140433787960fb412287ff110e0cda269ccd113f2134a262c5c3098a0f2c2678a1919b6134e1bd8336898b508c4c18c24866f170c1e585a707da09148d2881d13f61ff40698127254200ac0fd42358d720bfc903414987160f94114830f1dd20cdc37b8149046902361f6808d2b821ff4b508d568733170c1f686b905fe133cafb898307320f2c1e488af06d630bc3ef966b2b8112de68a8d4d096751a426785c318f512c62b981d288af0944b1b88570716115a252c09300491286187953288eb5afcae24457820203ec72f8024888f02a409141598292056401244278b620f3c1f296ff03d204dc067850f0e7e4b62212c38b2ced104e11483910f8d0f6618082ff19b50eb615b80fc85631284359869105621a12108c0070289083e10782110fe50e5e0ed85ab09aa12f417c939e86af0f444f8435187e621821a2c6f107a202da1a1c23100490cfeba387070aa622b43b985848663199c3664305abee0f241b8830486173a345b84305903222ca181c70717b90af65b0836d16cd0a0698e85fe84f70f4c5104253ac5e004211bc3ed0f4e1ea417693ea8447169c1f68a0101a6034412289fb0ffa4a8494e80eda9a603b20a7d4152bad026e2d383e906e23834b508a0113f61ff406980d1254203b2010c021157a053c66b80210136053c1ed8bd517be2e0c1118b6d174208dc1fb9451056a52e46fe85870496131412980b31c8d08de5ef8ba107e6170c0eb83db176257dc45588af11621dd43dc8f8501ea03cc11b82fd2b9e2e4211bcbdf176208dc94c8bbe846f1ea435c85a7126e0f3cb7f85970bda033c368868f0d2a1a441688665055e15fc18587e88447008404d959d1741053e0108abd0042026c0a78ba117be2f1c34d8bb105fe45120a7c75d0043026c01083f52eb103762e389228043008406e41178b4e48e2076d5ed1f0a049c07a817480b744fc9d1913a808b1ae43674021829e045c04d8021008a016cad58ab480b7011402d84db156901161f280ed2b56088c0228aaa844703b4ad58ab113060dac1b88e051565045e1118117157d07d60b48578822f045c11181f5156a08dc1f68aab155a0c0c3fe92a1253a57b4ad68e3b04d305a42bc8010822f088c55f822303ea08dc08b4223ab5655b4213826917922dbc5c28b9306f6088c1224269ab5607d2111d31d0ff907d604d80ed0041045eb5a8aaa81db135402d40b387ca1a84314874880b7016c2f380ed09b2045c89c86670aa644ec00880b30ca6194449e40ed89b22ada059c3e50cea53d435082868103170c267405b8d362adc2f3805a80db0f94036405b87ca0ad437080ed00b63864a6a808107f64c8202dc3e5056a0b2c2fe86e103ea020405c826900b60a8414e80b281db0f9415a86e10b5a03b2036c6a100d903b61f2821f0e920af4076421f8e7e3d2c31c41f58d8219844d741a7856a0fec2fc4021804213640d34021813613542d68021228a1b048ca86c923125ac433e4021856a3b941f287470e5e18e41fd802083e741242978e1c834f451408bcab105fe2ad204dc11701361d5208bc09b17aa2f845ef86972b6a026c5ea8be117be1a5c08b81a70c6e2ec435c81f2834f026c08b969117062f845ea8bdf16da5974111409b822e026c06ec4d9155d026e26c8ab909b22afc26c80dd0136087c555409b834e136406e809b15622aa455583d32ef25ba42df8193002107ce8c881fd2329037604d81a709b203742e18ab12dd20f447468ab281bb088c554409b89b2037404d81f3046e2aaa0f9c20516bd026e0d384d901ba514440682b507ee1a5c1eb88651556033cbbc92f901360b2a06ec3f7034e52e40f991012ade03740fa42238b861a5c1e9835910ca5ba444c88a301a6247495087772bda3e1410ac8332a1507ce15a83f72d52597444c969b076e2d9a0d3c4d9158106963c383b9067d065e093860a83130f8c11141178312065c08b8be115822f64ad586a90a06069a08bc1a5156a069408b819683d7390408f95b1004906960cb8189034a2f1c5e195ab0d2e1aa40d341a5832e06240d28bd52b562e720d3c757232106961e683ed0b4a1a5c78f8a5f1132229417f8807080a0dac0d2954b2cbe2e0cad58b74834b2ec4ad58b96832f06245ef8abf2b562e8a0c4c189032e2f2c5b88be107962b045d281a5170e55b4b178bb5034e2f720d2c3ed0b86133c5da931d2d6a1ff45ca8301080d065e0cb8ab5022f2ae41f685a50d2e297c55782ff06022ac455696b510ae045c5554197832e2f1c5e18b6906b222645cd929d034a2decab6962f175252dc5e241a5a53a4c74afb8ba8832f0f340cb8bd5173a06945bf956d2c5e2eb45e981a78b7e133a0d2c3cd0b86133c5d6931d2d6a) (ReplayFast.packedGroup 6 0x135c6c4855f0cce0cc44078ce7070e01ec380872b033a068423981e480f7172c1f293d906c60d94227807b062a0e52019c17706ee020403e959d2daa05dc397827d079e04fc0198dd31ae632d406f95f70d72030445588ad27fe16743d4877302d2172c0f186ff019e36f4ac4855f0cce1cac38093350a5a4f62019c08100fa567413e83f502ee0f942d38eeb0f4e4a7413f8cc11916266c1f886b9108e1d3465d87010e0a1d0c0458033070e31a4334805b85fa016a019c3090b62330464586b902ee3bac3d387dd027e066404083e50e5e0bdc399839d06c60d8417e8169032a0634a89803318d2048408a90e7009a09642a5821f0da9022e2d38eeb0f4e0ac43d587f10f4a1eb43ba813f079e0c94193823f0e261c442f7868f024206cc3c186cf0662015c01682fd011509fe040807d2b3a09f40bb85a72daa09fc060ceeb0f4e4a7495083f52bda57d41f98f851c7605a438080c106124ff41b48387093d03063218eeb0f561fc43bb813f079e0c9419383a50416188436c80c10d060b9415942f783ba092c74282818012059a13fc5a71dd61e9c94e92a10b863c5c6bb8ef31bb109f60bb808107ca31546128bf30b861ae477988ad115e1dcc3ba84d704fa310206fcd73196a54a46e6407d81be02040bb819907ca098407d81010eba092c03e81a7022a1e7c01241b7821206dc179423f827e0f3c0ea832503ce086c3d39647059907de35086f90909037e11f80df2a96328a06fc23f02ee0664b3f83ed04fe07dc06f82811ae5037e17f84090ffa4a7477994b70aee037cb4e8c9681bf0f247bb8bf32c5e037a11fc177047e36dc6b18d811b5657dc45587a904fe5b9461c423f833259fc11f83f303ee260c6b98117184907de6e98d9d03ee315211fc1992cfe0bdc4c18d57047e120cb5042f79b3a5a8470687fd096a3762140cc2503ee355a0c1c18302f204520bbc08107ca05dca44802084ff5674040425d839202a4aa3414b8626052ca564235aa6e0912040c0811a99023605584b0810302040468cd71a5d047e3348058811b047c76381990119047e63d811f01024a64697411f974209fc6a080811a5e59e46688669174254fc6a38d23023e305c2d38eeb0f4e1eb4950929d104a3e14af695f51c7603c40b486af0e02135ca1b8d390882157c0428470823f020469792f301b2582c11a967919a2047c12e84d70c3509fe6918d150d72020469783db06ee57dc45688af0ee61dd426b8d3904fb199c2af872d0dd216c43a4868f066108fea9f8d76810302046a042378aa614a206fc0df0b7e313a06fc4cf18490206200875d0102023463d83ed01be305c2d38edf046d0206200875d010208de0758d2281030fac200808d03ee02041fd83c9080202341b783eb0e5e1d7420287ff0fde305c0ec83e72bc2398c37a87e10dd218bc4ac83092a8108d61f385b52bc608fa040c3eb0802023404081f78b4e3b7a040c401011a205c2008081184a08d46bb4081879207dc2008081046a12cc62a42358eba160a040c0811bb1088e17b82b702b10856380965081f303e40548159039105f61fe94be825702a41c5827e820f075c94e87f31c761c0c095408d804202340bb81071ba637540be8d4083730ad410a89d482fb170c6d583cd02fa364471383dd061e0e146248e37099e1ffc6b9899908ae33fa0becdab079a05f46b9845719fe0db4140417d8b8636ac1e684ce82ef02340108177020f32d46a080fd81fa041c070809f024505de0468dab1ba6170c6a0959d18920f2c267869b1ae50236010808d02fa36dc6dc81b90446328c0bb96e90c12358a111c08d02fa36e46db802103721a5c2d285c313e25ba43578d630212088c1fd930e83730f441e98d811872389c697417d811a1d6c010817d037212dc1f696cd0c12330c1e685a50d2e1a4c452880708ae31a418081812b723d2464b836b043106e60be81b902fa0fb4046875b0042088c11a83d9046e0f342d286972b72561c2694237aa96330a11ac0a9046e1a5c20982ff046a07f49024237815209f46614223811a11d20bec08d004205f41118475056a115c4ea84db18a9088e3ad847508ae088c2d28693263a2262111cd0b0602451210ac3e30386038c0f68447028e1c2a0bec08d0eb600840be8ddf1af60f342d28d4d2dce315411b8e3d03d21cf4067868f095a0b3c8b384d7264d05f62e184750732085411180a902f90e6607183e303da051c0e1891b02460eb40818024866f14940e4422387da0f6410a85a70796133c1e18d7c842b315c61283cd2dd105f62d385c307da0e646be8a190d2e1a4c43288991146034c95087772bda08540fd409b861e4de2046c021011a026c697869b02fa561c651417d99e6358c69783e51b6e0bf435c875d0cd25a9419641778b7e57fc6d8409b811a00846978457011a008469780a9013609f4651409b811a36dc6b18d2f0eba57dc45787750d720f9426b8da32d4a0cc2046c021011a026c0bb8d0904460dec0be4223813656740bb8c55040a136c660417dab3a31546bd817d0373552c660417d9536088a0bbc09b0d360cda07ecde11bea0ecc0bb817d0372045407e433781365674271836b06e213141bd8c69066e339a271c09b2b3a138c1ec85032b0e0f641f68c8b17e61ae41e5840310061dd4407450398d23014b1783cb25563412271d59d0989))) (q (ReplayFast.packedGroup 6 0xb6c0e485bb2bf2459c0b4917308ba5ca42eb884d2542087c139828b2262462412f95a50cf50b6e27f82da843f318c2ee8cec818b031418b821f054e174404083b70eb20edca418f6e854f0c5c10f80c50ba20edca41880d2879031600b90c1054e3a3406283090b76175c062884d253a2dd4ba38017173d0c262d1859f16d50b6e735850106790956b25884e83e741240f9852f09de0cba0dbc255036d0ac6338867300c50a9e18b8205043f4a640bf8091018a0c9407f83270a2e087c153830b05610a9e16d85a30b3e0a9c5b542db87d2006210fc3cd0b42075c1f485b90a9e3d3cb93844d043e588c3d986e9109e0dac1bd82db01ea05c43d488870fd2182c184921916c63ba45b0430b8b460c2a193c3e90032168c7468b5e864b05fc06280ff16f602441f7828d17850c763fe843c862b065c0fc4091a5320242181c09f09490b860628bd285531564619429187a616f435d87b30bae4c0c0cb42778ab2135c63a424182ba50b20f2c5a10b462fda0a8c42b099d032635c832c812305fc74680c90b7a0fbc048827703ca314454885a302a20f2c14882411bb90a460a88e3517b507960bf8e8d0192024413b83ef0b7a0bfc20f81e52e22101c3fe87ff100a4a843d4883103f6177472880f3188e168c0a889432472049c01881450f321e2406b41e58b7a079410f8c5284ef16f46d98c37083e36d41e98452816303145e2409182fe03240588e8d05520a4404882e10a960bdc2ac83ef0b7a005c26b8dbf04ee0f1c17d92a119fa177405481692c790bde2ac84d718850b861f7879b047f08fc62c409185ee0b8417f83ef0ab2135c3b28091187d0bdeb8987f6852305fc1488dbb18760bdc2ac84d71b490bde1e985a114b20fbc2de87b30d76175c42787a9032e0ba60cc80c4852316f417482f70ab2135c6d382911b410bde2ac93bb18650ba62e8875f0c0e005a064c0ff02fe3a341748bf1197a32841e582ff07d2250c09b80c9197e024465940c987d20bfc203880510621ffc41682f70a9632cc0648e5085ef0fa417f883885d303fc0bf80b11d1a0aa417482f717ea33142d1841c85ef0fa417f82f70ab20c0c04884d719510c0e26b8cb085ef0bfc1f482f7079620e217bcbef01222fda174cbed05d2156426b8c9c85d332942d187f685531dbc00b40e998e60bfc63e40b1835600440588dff0ba21dbc9e440c781d2031c1a6417f85520c0cba8817e855301246a882a90092354407f8c8107d60c0c1748a0d2b3a30742d183cb062a153cb9396230f66213c0b887a903d20bdc0f34315809235546a9817f0ace03fc0248c810b7a1734728430380923432174c049162d0b6605495c084bb0c3c1ef81552be601d6292825c80934a6402485a1083a05fc16c854f0ab20c746ae815d1a1e122c1c2818700e90b6607f817f00920b642de85a10bae213c44d8df7183e4adc374833b1a1d09061d192a10bba07ec0cb87a90f621ffc42788a5048210b20cbc05d032e079a16cc5a1083a320a024c17f2a320122083c229013501260bf80ff0092041c71a854f0ab235e49dd8d6e820f323c2a7876f191101260bf80ff0092041c16c8d671af20fac00c859d0b464aec61442118062084216cc17f05b2583434c42d985b20fac1f085bd02fe175c42787a92c1a0ba400c831485d30fac00c8d1285b3358416c884d2e4e167c6af4107990632241f680190b3e321a024c17f033203fc28b82e90b7a0c0c6b383eb1bee30a42d183cb0bae588c3d9884d109e01743d4928f2472049c01880bf23a60124083431d8a9e358218acc23062a4a3c1c88229026e520218acc2319b20dec13643038ede05fa024c68300910ba63b78c8e82ff0ba40bf42f7806200aa174c0ff018a0d447468b650b46006400b8bae851b167c00c421f8b4223a207fd515043e335c07f421f843e0a3207fc21f01fe03145d4407f978201fc6c942e58bfa5932159c0191779087ea8a821e80331c1c00c421faa9603142dd801700222ae4ba283c682ff03145d340358a9e00d207fd54b043d03e61fe830f2c5a0e140bf94bf01fe03e2158c41d17ba0c0c2a796f684ef0f2c2d19346843f087c13b8b16855308fc6ad4277843e09dc146960d223e1dbc12c8010851b03145584277843e08fc592421faa2a087c0628ab284b30a34b93421f84b209dc10f80b1002216e4b06911f04fe175c146c84d253a184210fd60d223e0fa420082a92c560e44146821f143d0aa6b06828d0b760794563428d8ede09fe2a7801084ef3a3413b427d818a2aa213bd11f07d209dc058848b28d61c1c6694277818a2aba12cce8d04b2447c20e425987d22b6458a848b0b72153c18e81e4848714848b9423f8b42107210fc701127507962d188d483c7159c3f241b38de21ca4445888d106e226c29341a1ac32055c19b41958ace3afa0c6c09f03820aa20bbc7550e8504861f5932f0ffa1ffc95081fb084607e208ac24305d218f41464101a2ee40440d490d881bf435486581a31fd50306830926304ee4742045c0e11ee501f6462835e806700cc94c807c81031cbc130943d0202092a03dc07b07b235ec17d8d0880fb1d74075803280f7358c6db82fd19e500ce019869b010100ce03e8cd700fa0fd4040959d02ee00cc6c88d571b3a30bc64b953f0d72169c6cb93ff2bea05a445588ad115e1ea441187730eea) (q (ReplayFast.packedGroup 6 0x1ca8a95fd05aa06840638b1515ba16f40ca8b0726164b420cac0072bfa2b1c063c4d7000e5454afe81a104820b5401a8199018e065468e89e718220d1408841958b7a1764427889b25de00d413f8c0c818f001ca8a95fd0342090416a8035183634f469383cf0ab23c5406381951a95090663a803518e22f9c63f85bb04810b562d1859f182509fe2d1855907e609fa148d51515dd065609b838903290956a8a8ac2845f0fd411c41a19d8e001a0c6ce29231d051665487fb190903666c2817f0ff6362a063c5bd04aa175a003c0c71612031c00381450a9e156469680d91a51051606380351a36001c9488d332c0a228c418951518e616f4695859f0bad031e01a80c7028a06341174145818e16f42cf833d028a00d4583418d828a031c2de8007006a18cc68f8371103a05a470680110ace139402391f4828b031c0038035028a08bc2cf85bd13d21b5c01a93b107d616f469383a32542055c9d685dd02d20634690854f089a052c1b5821701260682117cd1f1cd23512063d51518ee167c148951518ee08bc2cf80070e5e0c2c00882d50ab2055c63a8e5908fe031a16ac03505aa31c2185c0351c1a31c2117d51518ee167c01a8c71061631e40a28c7f045e27fc63a8137015615b496b40d982ae3bb40c693ad087603640bd422faa2a00d46388c7f2c0a228c4188c770b3e08ba185d51518ee167c01a8c71000e153c9488c7f0e0e285a0f8c187257106360ab856709ca07c49d681cd03960ea406c8093031905e62dd8178842b167cb93417987da0b220a2d291000f051400380f1042a168c1f986b6828b05e40a242a98ace4b5a10ac179159a05e40038109055105e6185800702f216f407883eb03f6168cb1183cb0b7a0f020bcd51502f25454b5087fd1c1a4a7463c82152e6905e601a8c70829705e40a5432599323c6c0bf430b800e03c418585bd07d607ec95087fd006a59cc60642f5abea1abc17a42db815258fa003c00716120c942d18007064e00d4583833705b50cf619b85d8864f54540038adc864b001c56342a9828a16ec60f8c3507de167c00c8c370ace135c1cd82a91c4909deb7e883b2ef508be2dd822e848315647844151ae2610746264007800e34c40a880071a561fec687415184ee09040a880070a96168c2de8d2b1ca25d9442692a1073657b428e8d2c84ef001c0a882410b4616f42eb884f0f52213416b80351a360f3c2cb96ff028204ec136d2a103ae0fcc10783268483001c6074181830a032a0a8c007028b545463940e98fee320a003c0e9028a001c60c85a30b7a152c0a8866f1a9105462a684d71a75049e1e484ce800f05140748199024e168c00383eb0b7a156426b8d350cee3942003c5bd006a347c72896fd109a213c95087a9000e1772093c5bd006a304c60681271ca10516074951504ed03a60a280e902a206042d181e58b3e312a0c0c3eb0b7a09041368371064905462de81810b3e054434c40e9aa2a03a401a951518e20f2463783e91071051601a814503ca168c2cf8c4b1856049c2ed4325806a3492120c241064907960a281818b7a175c42c8807109e1ea41f587b32c460664b398006828b54540c0814518f906062d1859f17dd051601a951518e20c2c2ed8859100e0fb48e98cd3125a0604357870106d60a5462d412787920fac42688592542201c2ee818103ca101a003c05d006a30344ed928f247200c40938145017e001a19dd2a1253a125caf6433787d619da192c035181907960b481e481d303a4637430baa2a2f9a16ac3c90b760fb43bc424187d616f41e493af0f660b240b4836d03cb07942128bf8843f13942b386fb0fc508467068b0883d32b2c7068acc83cb0b54605408d82ba02320dbc6750bfa06da01ac211062e087c07f833703d207940488035009107a618b821f0122153c0f442119bee03120f4c0c51bee07a419b832483d303146fb8317043e02442dc85d7109e1ea402483ef0f6605c442686bb01ea03cc120833707de0c5c062819903d2306cbaa8c0e83d359c419781e703d228141084241aa32031210fc21f018a08141208df706760cdc185433b866e09042d1821f040a0a4219bce3501890c2e0f2841d17ed0a4620e8c7e8483087c06282052be231ca117c5590bad087e0628df7043e0a4471a8325083a306a10fc2410522031410f8df71c6a0e14117830a86631ea4197430b864a5c341f585bd062e03140ae8199066e175c2a592fb0dd20cec39d830b0662226219dd7271a950cde192970d109a213c42c92a10f52201c2ee83372e2e0dec66a433787d616f419783a2852309040628df72be238d43b08290848309040624331865e2902185c0c502ba1ea43d887ff114a5c5cb83836b06150cbe95081d703f6083c0cb422f87220c3c1289637242e08bc01280fb1e39087e21b821e85b716f42ec425d870a0972148cf151a5909fe2de85d7109e075c1e988870521087e062821f04fe1cbc1f082da864f57b40158f8485b70c3c1c282da864b16842d18c1a84ff09fc58495f101890b6e139954684ff3a3406282db0a961db413f430b8dd24bea16dd11f06160b6c1bd8af08617081456e421f818a0e1410f42db8b7a0facb5b82c884e70c3c90b809502b1087e06292b52b9a031471a821e812b077c04a421f818a128418783fb0a9608142e887592032455c0ae85670ae6) (ReplayFast.packedGroup 6 0x3834015839f01da00640158e23109a4a7406997472672329a076c0190056383400b839f187900662dd80ed01fe168c1e785d7109e1ea435f85972dfe00c409d85bb0bae213406982d704da006455540ff81da005c13e4053802e0ba40ee805316d103b6069800701d238fc00380d30056388c42682b507ca0fec2d885d10eba1d143a386f50c72097cb418e0d01a64ce457140e981a6001c71f802b002e07a2029c3ed0792005c0698a1f02f2474c380836b06de0af43578294802f0ba400b4019840a034a00bc07f002e006406280e90289006600b95fd0056034c003805309f6153c38386890031005e03f801701ca57f439781d901a61744003802b00a603b44269421042a2caa076c0d3253a50f4ba38ae0802f01fc00b801101a603b410295fd06222aaa076c017002203b40a88e0d06222b8a076cab507da04d2015c0070056122a069c2e901da048408c954b01a6052407f41218232335c0699515156103b603f80d301da2ac2069c2e901a604841f8807f028d04861f8802b0242001a069c0d308f20462069c11902a6168403f80d3083a2ad20a9c07f028a0fc408c954b02a6054409a4153aa2a2b020a8c329000d046603f81188243048424541499c1a2c620a3c135028b005c008413585d20a3455c411982322bb456f87fb15cd049e1a680108243447c00c4119802e0c44008409587ba0e1404a8273061e520490b834281a7034c003401784ce005a086d2d3005103b6245800681d32acc1cf8ac081cb0a9c55940d98caa0d92069c0d9028e1244069801301c903660e181ad07620f8c0f681350815034e2e78153028e124408682aa81631cbc2d8882880ff00ac07485bd016201fc00b82e9018a2ef45ee832725de228c41884d704e101fe03f80d301d200ac00b82e901b20b842cf8de5173d036601582e901da167c0ee959d1739034e01580d301630c44074407f805603a417483f3016200ac062801705d201fc5dd8e0d17a501fe07483f300fe00ac062801705d2167c15980e90b7a00ac00b82e901b23944426931d173d03661e4859f01d203642cf811881b30cec1da817880ff03a41f9802b018a16f417480d900fe2eb45dd812717ad01fe01580c501d2167c09087fb0dda01fa090c59f0056034c07485bd05d205fc48e8bb30792394435b93472682331c426884f10a61b1c35886b50d924a8419d85dd02a205e2058cbc3051a02c2076cf1501d300ac174954b16fe005c5c085b9170a03145bc8445170e1e54015954b05d22dfc2cf801717020d4400c40d997861fe45d440d3802e0ba45d78bdb0ff60b82068c1cd03a2024c0ad4091879e213cb4a885881030c8c147402b89ae00aa036c2ff0241012619887fe8057001cba8802b0102001c024860901220ad41fd806c8123168c34d80d28103001cba8802b25e201242d1808100320b5404892f10b46006416a80d914ca35746b48371022d02466d28d8b01a236fa040c02b0102552c0a24081aa9632ba015c1e5005501b62dd85a31e1900ae2dd80070056182402485a30ab2020433385d3109a213c42c929d1136201c0368149263a168c0eb800680db17443ae8007231219f403681b6810315642dd80070c1201242d185d7109a020498e8ca5083a3312040c0490b4616ec00386090bae2164403884d263a3294b508081193100ae0f285bb0092168c0cc8559032a175c426884f253a1ea404883f30f661aecba382d5005605fc07687f71b0500ae94e92a10b4607541e785972dfe083c05f8031027600aa048c5bb0bae2164403884d253a03a4b50861101220c92074c0e91949034e64e841d196103462d18019079616ec0ea83712d4246944fd881d2df605e43fe80d101a604ec02e941f041e192a0f2d751000d03b60bf85a3079609da015c0ed0055075e0eb8ca727aa32420ebc6110e46107465f8701045a326a0a4c04925a2001c30496a1263a329a063c385043101260039751000e4c5c024814917da30ec0eb80c7183d075e00385bd186a105c72841498092182460f8c3b018f1fec61a4049818e552c5fa804903ca0fac2de83c906e20bdc16440c78092031c0a497130092075c063414983ae16f41e48207099e05246144207800e16f41e496fd2ef61764078830110b2201c7e2836b040d075e2de83c903ae08742248e50843b133c61041d78d36001a0a8c05d03ae147c0b887090fda128c07b878f0ed6162c2a087e90866087418c8624818f031c2cf8150818f012406383c90b76001c23e80fd17d10546aa58bee818f001c30483c90d362fdc304833c8093031c02483eb047e30c4625859f066e006416a40c78092031c2cf815114ca05fa0a8c5bd1ca2213498e800682930f342d085bd077a11bc3e440c782a2031c0a487fb02fd052602480c70b3e5bf40788261000d031e71a8c2a8093031c5fa8beb06c20b542dc804917ee0f34bc18bee80930d8402482d50b72001c5f78e5110b2201c9fc8be502920b621b0c33717ee0f3419ec9b717dd0cde040800684e70e1413940b1802e02c2184c3fb2c250b8600b82e085b30e4416c41898b92062212ece2704b90776174830881f3182407c41a783ba069a039c1db00e50c9e3c28020861705fc6ab42d5862e0242024c317009109fe06d83ac848316cc20d401b83ba006a0d0c3af0a61065607e8006818f182407f4007806a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43fe92a10b5223e410980110b825cfc18a81b284270f4c20387ff09d610720fdc3eb25c104a62d483d3035a04a43d4889b0ec6542c95b873d019e04dc374868f162653141698b2305f62c02094c7b50ffe084c20e81290b8207ea094d35b06d6084c20e812903f755ac008412987d607e40fd85a907a623e4b9f819702521e9a109c735016d04a6176965f164502de5ae85a907a610743ab81b7002202dc1a2953f0dd206b40948abe83c70b84180832283bb0c8c17f843c83930e6c17f842a83731d54270406d83aa1a5c03641b387d64cac79941af865200cc198418580661aa43ad844d2321060e2df87070aae06ca086c5ab09ca04320bdcac709b20af20acc843231105560c396ce828f00cc3aa41078ea655aa081c5570a8503f67108e67066101d618795f302aa389c1ef807481cb034401040e181a209c4072802b06f609cc1b5833107ba041a069ce8d01d903461be802b2a960df41d1803302ae0ddc1a6819908920da40688437033a0904afb88ab0f52542c1598083064503461be837707460da41a6843727fe1ae4120409b80661d7a027c3dd078a25c402780e108a5023620982a704c208ec7d98212811708b41d1843b075a3ecc34b8007035d01b61e983590956219444c80312542083c0fc883303f50146ba880d101fa0e6402881b9028d0146069808b011a01447878eaf0f3a571a028c08d0116014417c821880a302341cc80fd01a60344ba8808b006601ec03680510246033c0c1809b02f6074408194db04e9040e46986130f3a536204dc3dd264e026a036c06d043901461ee827f0206130c08e815900a207240e9802529264c9ca6d8612811b022c046406d84460aac1d8821507860db403681dc82f70b5416c827704fa0fac12b40d384fe052c18140d1811609fc068808b04fe06140bd809f03c5022e04580fd070a034c0dcc03303721d5401a83bd82420e8c15983bd02ae2a3c1a64457856a280a069c03301a65b9c0a344518066034a118c2590d2e099a045c18708a101461ee808b0462557c02840a18cfa02848c4445188ae09fc2b381cb08e211440ad44718ace1a32237c4b90b35115e13f80ab012602a4181941700e103462b380d088a70ea4a70444f879a56e21e3c465101220fc1e34007800e3f3203dc00700f500ce00380328043001c01040a1800e0282226c0072d7d1126003902a888f001c5c14445800e23c2220c007164110f60038d148877001c6454433800e2ec2215c0071af910960038a18883f001c54d441d800e2d6220dc0071bbd105e0038dd48827001c62b43e1800e29f21ecc00716990f1e00385608787001c6e143c1800e313a1dec0071b610ede0038dd8876b001c6ed43b1800e32b21d7c00717e50eb60038cb4874b001c64b43a3800e328a1cfc00719810e760038aea8737001c6dc4395800e36aa1b6c0071b450da60038db686c3001c6914351800e36421a7c007177d0d360038d808687001c6cf433d800e2f7a19dc00716d90cde0038be08663001c5884329800e353a193c00718f50c960038d408647001c6974319800e3532188c00713850c260038b9085ef001c67342e9800e336a170c00719a10b660038c6885ab001c67942c9800e342a15ec007182d0ace0038c388557001c62042a7800e3122147c007185d0a360038ad484fb001c6024277800e33fa139c00715fd09c60038abc84db001c5ad4267800e35ca130c0071849097e0038d7684b3001c6bd4241800e358a11fc0071ba508ee0038c54845b001c6614223800e372210ec0071b8d08560038a6a840f001c6de41f5800e2d120f2c0071b1107760038d6a83af001c69c41c3897e24f20dbc3f30b8613ac45587b51c7607d40fc41ad9662001c26c8d9c83571c7c38c8656821b12f424440e9821a03a20d3c857098e5ac20cad019033643720bfc3ed0b1905e615a96bb25b105de0ab8b3e80cb16bc95d80ec8027004c253806482af001c26c8db882a70bf417d8b3c82a31c5433e414984520f7496482232901051e0038121187236040198db12a96328c6b183ef000e59646dc41458c9e0c22036c5c100d904d62a38513005101261f585a907964d6c40e80490ff9048608c84d90242001c1f68e0d189e4b846ed4121800e0fb40cc8d971476367c6918c2f0e0e16fcad688ab11621ea43dc812101fa325a090c3d30b520fb418a8e128233001c26c803281ff03fc1a78e6d243a1c6c93f40ff8dd2212c73692670e42487a074d17b01d24612076c0ed00a613e400840eda522014c008856d02ae139412093b881d31c5c01440e5800e2cbc1b88b3a81a7001c0bb40c58e0e0fccaf34091a53a576a029c0912c1e014c98b8b068123014c746807f800e2cba029ce0d2bfa4c5c5844035800e1d0a015c007167500662a1888b111a4a743f795df0e9d001e0038035018a034caf885d12906031a00bc72f034e0252003c07f0032001cba880e90b4600ac00b8259164d006600b82e901c9005e03f8019002e153c0d54019802e153c015401780fe006402980170b4602442d185bb0bae213c3d486bf1581005e00b85a1012316ec11d4017802e014c00c82e916e1014e0f280d3003216ec07680530b46175c42787a90d7e03fc1f6892d143e02448e9836b06da1c043578295172903fe2d185bb0bae213c3d486bf1569014e02980ed8056) (ReplayFast.packedGroup 6 0x16e146801b0102110494c807f011200441ce80730eaa59e413980f504e2016c19840f580fe1d541c4965f0f4e13942b3833104ea109a044c39d0a2e0fd403987552cf25d1c383953f07b616c413988ad1162384c13883750cd21dcc3dc80f107121cac39395ed0a361ba43a4868f1036000c044939706610226a3c921f241e0ed426682c281030a3400d839d022201fc03983ef088a170c77986b9115622b4458957f27fe1ea43ea87730f7203d40798169027e37cc383817104e20e2409d8137028217ac3bd814f03ea02242b981cf015e09cc1ba866905fa02041cc414f8e0e0cfc19082368277170c77988ab0f520f3c09d413f851a0f3c2228129027709d40f34129828204ec09f8174822302dc00d839d061e0e0416b83f50eaa1ae49ff816906be0d8c32f941b02524eac76d40a1830e554200dc28d003600ac1e580e10142053c3838252814f0c0489d404ba9a6094a00dc111056e0a3494c807f06ee04fc1e78199014201cc1fc81db03aa0b5c1f886b91de622ac456889b0ee64b44136872f07b616c4b1780110e0e040c11b811f00b21ba40fa82730cc61d241c381930036012c05382ac8037059c35683130f1a0d8c157868b1d4a1fa400d831b1342469a0c9d0e70a0e43a20c1d299006904a61c083d5061e1cbca0d86fd06660ce4160833082235454138404f8496013a07cc3d30c2a100a064c3cd064502862df825280eb017c957830280e702dc0398193047501ce0948183073e01d41b483eb00e64b840d6407580e6114405b4073816e01cc050823b00ea07ea050c0b725320da4094830f00e603e41cf83eb01420444064833d0b8657b47c28e3b0ea205a438085f729d609641d382e31c6e3ad207cc0b701f207ee050833c819302dc09480c91155028605b80330141044605b81290f6a032671b83dd063101ce0c1807306d2107c1cf80b70252032419e8385035a064c090823b0a2e0442064c07306d202dc0948033073e0284064407387120cf405b803300e503260d68e650b4a07ea050c41b00e60da41e6875f01a2455c1c180a103060e7c73f8fc5076e112c3fe407380e606b43aa8df880e7106c3aa83f526125a3411d405b87b6016ca3286690ea6066419a803300e644cca2882fd088101ce3a980330d1e09e435083db081a01cc1ce80c905fa11041a494b881931a3c89d80c928f2391c4a58440868f0f6ca32405b8ea600cc1ed873f016e09cc3349643056a110435c805a80e700cc1f295cf04e60fd4208807f06ee02dcb1780110e0e047c01483f1068e01cc22043c3854619f21dac5f5103d0e6633483750e4d0d3e94c8450866b0cd41bb837506110cd617b837f069d08e626c8033066a08e41c382c906520f5c15a831d0496115c1a4c2b503420d221a2c5ad00650996898826522390cd611c833525320e241a2836180425a341b043458e6a5a8a19ac4d906690b9617293c4866b0cd431b95a102f50cd639a8754847313641fd8238863b0fecad74185873606141da841b066a08b41f5831c866b552c136431d9be64a8418e4185ac5e08b41cd837908360cd41cd962f045a106c180837904da10243fe931d03090cd64c1842a862b0bb424643038c8e50d2176c61f009a4a92169c5ab273d0af61f683f1048109fe09f836f04fd0ade102844084ff27ec13ac5a707b1003e019800e834b01ec8a2419f87ba0b3c0d282ca81cf0e0c45b406d87a6039c03641179306045a0cdc6b92bee4ffcabf8423115501b62e1806c816716b405940dfa1f240440cd90d881b7037c06d819b035243d206dd00d033e3fe2066c2b701b6033425487ae847f2a3c0884219847e084e26c80b683f7136411f4193adce0c620c1d54b016d04a6019841a816f107405b8aed02522d740c181fb167a0ff4ac68927157e2b5c0c98212829f0fb40a74193883a02dc576812916ba060c2d6872f03b6382c0c983350a6e01da0fdc5c90a29060e20e8571157e02dc576812916ba158c70a8b3d00220ff44938a7315ad04a60fd841d2ad6004405b8aed1c9e2afc10c81ad02522cf41b885c907fa080c0b48182843307ec0948b3d083a02dc5768e8d1c9e55ac56b8abf042729cc00841fb82521cd43ab4129a53206b43788129157e0ddc05b8aed08f22b5cb1780110aae57a2094c41d016e563457640b784262afc10c80b72bfa2b5a05bc213157e107410c8129016e0044547841516b902de1098abf083a08640fd80b72ad508661098abf0252107459e83c90b86086456b83711c1a207411a801102d21c042e293cc8433084c55f8129062e03b2109c219002205bc094821316ba08761bb81828433084c5ae841d09ca158c20e85c50252394c44c92ef0b4a2d3a109c1290432084c59e836f07d60874b758010843b10742b1841d0b8a084c59e81291e8e5a82109c213002204a41bb83f32dd6086609b813f2c162b5a109c107083907ee2e2856b0a2904a60d68129167a084c5ae83bb03f5084e20e81b38ea603aa094c5c3083a06cc56b83cb02522c041bd8235103a1c04383816900ee0042094cb13035a06cc56b830f02522d741c186fd1dd106ce20e81ad2c1e2afc1098b5d0dfa06ca109c41d2a7e00442e2837d085a1ff427285631ca506ce20e81ad2c1e2afca9f81b283f73a3456b41b3886a0042094c12907762cf2094c3eb07a607ec09484070ffe)) (q (ReplayFast.packedGroup 6 0x1fc378801b1c820174015948b11324a7402583ed2b5a11040858010818b0174015807f073a0254732404780360cc402e802b00fe03b4138872f018a0e7440b8046818b0174015807f003603b4138836f2c5e00441f682010dd216fc38385572bcd02562d283d880bb017403940898b82031202ec035071e01fc00d95fd04e20ddc3aa833100ba011e0fb8e410b660764008812709ca011c39985cb094e1a742a4830703d5017600d8479073a0fcc08f80d504e500661bb85570e0e16fc00c40238046017459a805d0046552c64e836d012a368202ec0dd00ba39f41cb80dd00ba3854044954b16910226094802101e20224079846d0ec6033c0978b0b002202dc5948b4106560d6458d9501113104be66b805d81ba04bc26c805d168104be0948b7d01e20224079812f196211b464983f507024b7c63a412f81ba1d4c09780eb192504be0948b7d01e202240798eeb0b4e32a2078c0dd01e204bc0b38e1502b2324a0b3c0dd01e21e9c94e92a1025205645dc95ed1c763c5c0b4870100ee361a0acc0dd036604be3d888a502b2059c097808901e60f4c0b6412f825e03c43d392a10f52037404480f31e2e06dc1ad8d8682cf056407887a91b1a0d6c658415981ba1e9c097977902d239f42e481db106e13640ac85e505f212f42cd962f09be00442ab87072a4d056606e84d901e237e4594412f82520082078c0dd0f561e94078815902ce023c37487730f4e4a740948e1502de04bcba38bce825f03c406e87ab0f4a05640b381290ee6023c3748e1502de1364097416f96fa040c655416781ba04a404480f317a237142ab886b02d205bcbbc8cb081e31ec445287a7253a4a8406e808901e6059c3a992d11b9658bc6588f852bea57dc07886af1ade4e5c69e416d995e32a478f8cb082cf55ac06e41598f62229404492d101e504a6b7781290ea656340ac81672ea234f20b3c1672ea231d20b3c08901e60eec0b18a71047e06b20b1c3f300d9056604480f314c23704654823f07763612094d75103ad02260948089168d04a604481292b5634ea094c1f52dce075a044c08900460db406ec34f03e902260ac81631d1a02240b3969b165256ac68e40899132037423c8089253a4a84ba395ed1c7605a4380812882c7058c5a495ab1a79059e74687391b09037606e81630ead05660ac816381ba1d4c0118d292b562cd20acc1632b562d2434b8b4081bb13640118b350b5e059c1d3840b07660374ac883f7017605648c88163059a53ec0b5d1450d9646220acc79103fa46548a286c902b1059e98484d900462cd20b1cd3d0d2e34d20a7c571004104fe1c181be8047008c0b18b468047008c18082630cfa5072011c16315f2008c0b183ed16922d0421492f5034e2c2a011c14f0046058c09f83fb02ce03cc4938ae482cf008c0b18ae502c6053cac6802114e638b4008413f8046058c97a813f004238c4008962f15c904fe0b1814f2b1a2b92011c1630b8604fc58d8983099e0c14594837d07960c3c01080f300462c2a09fd6b50b860fb41fd843704a204fc3fe92a1253a5a0c0fc8e3b077252aa0b1c4d9029f07d40eb80512a9600cc11183cd07620fb410a840101ca044420280f30ffe3a3444d81e525de16941034141829e4a040a0928a829f053c388871d24ed053e941871324d1050638b9274827f5a8468e413b9c6a008204ac4d900bb04fc04a81f500ba008409785c509ca158c72987a7027504fe04a81f51692169402e8021025e17142728563036e394c079889925de3a34594413b8ea603ac3f580f30b4e3bac594412faa7e004202ec3f32bfa15c420a838901e6169c09780112b5a22ac45887a90f7257b40b481cd026e0574b7f805c825f06dc5a4409583ea04ac3fe8095025e04ac3fe87a716162ca459a93f915f2039c09b8163116a03ca04acb1b02760fcc5858b29166a5ad404a8af8827707d409587fd025f5a8459a412b8b860fcc950929d2bda1d3cba38268825301dc26c8010812b0dec17c943d03b203cc04a935b0ffa4c7404ac2f9287a076407983cb04f21a3c1fd92c1012a0ad415d83dd16fa0de420287ff2836229c6584111879a0fb420287fd253a57d42e192a11e5e20743ff889b0f52542c2d48f6b256e4b843b186190dd600c411a832f02da05ac05f87050d02164a086d1e9215e17cc8fd40db81b6008207ac0f506f20dcc1a640f585aa0dbc17b40f3959e136415540a19cfa076c2e2810c811313645724081af0a10fa02ed50b1b19016e02d826125a2228c3bb805d08da10ca02ec05d0882016c13092d111324a741fa838929120ea4040843b151e38ec050825e810352241d48389025605f202ec05b04c2090415e92e080b71104b73843c809308c4215401b8662006c02d812e8037006c1ce828d00920044070802b0e0e08d2024c28d00560f2c00d839d07d6038422285c3048a08d4ac9881d0ffa1ffc381870525421ea47c2805d010209b4970848f104e05fc024950b0d021bbc05f816b027a164a040c01b073a0384015828d0796170c40e8169046a1c0402d80eb00fe172c9e6827f04e1016e02d875900b60204a10807e81030a3402d80e100360e7401583eb079610143ff87a90ffa4a74950844501021104ba395ed1f0a01740798129116a0f62040c3fb051a016c070801b073a00ac1f583cb080a1ff4b5482b50661) (q (ReplayFast.packedGroup 6 0x2c08641278b56130c14c84c10ce601740f3862d0c56189c314860f04c6049c0c4826d021b0bcc31586270fb637fc08a810d21190626261829909820bcc33982f90b8e01741518627278206246ff800b029e07bc75d829283df037c2569078831320343ed852d1c322222093c4b90982130c17c85c703b2019401081270a5a222427881ef08160f8caf7412785e60be41b582731bfe0f8c16683b303d642bc5928b190312049c1e68e7f15bd09ce8858115216647fc8df91fd027247ea136ce190c3e222202ec38300ba046426c84c305321304179890700b5017608c826d04e61a5c26c844d0fb6038c1c3805d02ed09ce151862b0c4e19cc122424f83d6093a138c1eb0b4a093e378824e84db1364039426ba36206fc813426987e60162130d733253506c62f3820680970dfc02581b0805700ac9c981ce84bf3b447628023014507c62b581f084b748f491a81d3209d096638395ad2aea1c92125c73f2ab1073e1258259039e075c8304259a0ae0614926424ba0d2498c0e99254848b40448af81bf22d908fe80c9167047706fc8b94237a0e2496c0df9244845307ec830904d03e641a20fdc1fb2476061492041fb83ea008c93141a18342415c8308197209906860d0923b03a648ca0d0c023037e49320a6c3cb02f5044680681cf2015028e80781fb201902368b3917f00464062045cdf9003e45140e4813f03b9011e023807280db0ca402ec235011601741f6806d00b6069c00d8051004201cc07a8135003e16a476f814c80db007c1f6808d00da069c09f842a80db09dc164806d00e5023600f801b00a200841318379011a1094088842a80bb022c1f6843b034e0b64046805d02b1023615a83fb0036042418e96ed05de0684125952081170b5c046808b00e5023600f83cb0b86133c0394047889a1aa40ee9204803f007c11482b3046a0ebc1f5801b006605ec0d3808c803f05ec00d8051045208d41d7833b056600cc20983cd04fa0de42e1842d1cfe011c3fe83c10d5e4a8498e80a31f0a007c1304235aa96006a118c6a9089a4812114c0c502f6088e1eb83f50505067e06781370452067a098c0e30261086e8f891f7037e410a10bd03d037e47a210ac1d3032e40e2106c3a72809029e053839484175b04b104203838e10b2100c20302d208720fed06b03e641420fdc1f320110576833906b039e41720a8d00b032e40220a3c38b04a258fc0a886510c9e0a5202dc05b061504f617992051da6012208ac1150cf904e6105864700be1a043e587d30bde526208ac1eb0716008207cc3870eb9039e0a384dc81af057407340a783f606ec10081fd054e029c9708350814f06ec0fd81fd054e08340dd81fb03fa0a9c0538267042a0f7418b81d51f6608041e683e106f64d7470b844f0ffa1ffc40186e90dde1bac34787dd0f521f5cacb802101f24694a85821b019e04f409c82d1055e1fcc08a830d0fb21e2c2be80d70d0202fc17540a783fa0a9c1f08205034e0eb40538276842b0bec106c13f04ed08061f583e9075a081413341fdadce006a0fdc0c5082d06ee0dd8b0c838f04ac3fe41bb89b20c920bfc21d162d05ceab8817a82e357f401041678b5e014cacc8010814f0dec088409f893a081a01bc389006d01c60be80b6806f059c0fe809f006e01c40dd81c705f205fc76a91750226076c65e8c67014e3282089c5ab105100de0fe8215006e05c402180710376071c0e0843f03f617d426c80110226047ca1c858882e3010c038806f09b202d201bc1fd038e027c103825b006d027e0fe867c806f08540fe80710376071c26c820706ce00a40088201098600dc28e81f321e100de03780b5004e0d9c014889121ea4284893809f20fe05c40b980bf041a15ec01b4207840e45ac8ba819722b908560fe867d00e2071c0e08215042e070403881fd042a19f417c81990382071c28b822300e206ec2f28828844739ec7628ed5078e3b4210bd17f22ce07cc8c4421580860202103c207039e07cc8ac4207a2d206cc8ad4201a2ea147487b41fd89aa01c20fdc5ab0a7905fe0bf817d18d5054e57b81531631059eac6807180e202ac00d407180e2006a04fc8911eba09aa038c3890376071c0e0836b012607f404f803305920b54038962f05b2059c0fd827c83fb00cc1c48385038e07043ac817f006646241728a0e82cf08d49ad87010ffe13940b3409f870a00cc049809f071207040a58285077a07ee10b93ac82cf16040b3402388ce008a0fbc66b004507d6234802283e7119401141eb8abe008a0f3c431004507962aa802283b7154c01141d788c6008a0e9c4610045073e22f8022837f117401141b388b6008a0cbc4590045064e2218022830b11ac011417f8cda008a0bec667004505d6062875e81fb1a3c07e414987220522076c5b101d9017e02f830282df0254b9c416d87a6065a0b3c5a904f5005600a828082b30e94116844714620eba0a6c35101de0a3a09ac337030a0b22097c1ad10de34c2094c4990785047e09a89d082170df40a640f386fa2cda078c1d30f2e008206dc1cb01b5037624980dc81db1bd47a540dd854219f2062c033003502561a285ad0035021603784b905a6115203fc0230e62459a02ec0510035016e02d842a809702140114047ab260aca015c1f30045006e0158e8d003500ae023826d012a0cc4023826d018a) (ReplayFast.packedGroup 6 0x6b20a8c15102de191c124416fa40e091c86441518f961f34992887d0232166409c91bc8233442cbb59208822b472c8f890b9248e04e4440805e81fb49740df9074816719cc17c8015005e18b43158627241a48948f28f632352098c2cc87bd0a7202cc14d9045037e008c908921b098212e444892270a561b1c03940b3a38a04e491384c1098e0542033c4bf23d5005608a80fd01aa03f431380671db219cc17c802f0c5a18a40c880fd07ea03f4017841109b2179c314862700ce19cc017862b07520054059802f0c4e18a42f885f50e1e063200ac511002a187ca058889034103f6033802f0c56189c314875d0bce08340c640b383e2061c14d835e80cf19cc03386270c5203f408a811902de0a1c059875303ce1364583420d8c3e0ed20f3c6290c5a00bc26c862b0ce617c40f38715041a09446ff420da2160c7c8ff9041004647ba0f3c6290c5a00bc0f383a7075219cc14d885506bd07be1d583a703dd079e1d583a701e20a6c0f38dff03df083417841e7a1ca442a08cc757022a136407e8673005e18b431586270c5217c42fa861f0a22004438781ef042635b401485190a3a079c18f811910aa43ea0f3c1e72222514c80041ef805e18b4314826083233eec19941158c4e18a408a40fd8c4e18a407e81158eaa0d1c3ae40fd837a00bc3168627022a1d5c45c84d901f9045626c802f0c56189c314867303220a1c1a080b3001607bc08a41bb895a06ea0f7c3ab074e136414d81bb03de478c3638dff24160836263820c83df12b40f7908b05de37fa109c757117212ba0f7c4c3007a42440cb909283cf35b4011910e837b084c039418985f202120a8d211238a46a4bc590b6827b00b428294f2821b043483b4125824a403424a81bf22d104960a8802303a6456208cd163202a008c8bd4115a296401c0119146821b49240df925e81f306f4006935080bb01740e98023246d017682e819720a100e60df9252805f00bc08c8039022a0a6431384c100ba0b8c16e91da80bb00e4261829909820bcc07c836b0c5219cc331812500ba043426e8393071a023c0108b1704e22c92092c26709b22c72017c11901f2045414c82a30c5a098c01790012006039e2cc92b1048d00be092862d0ce600bc88e80678bce039a017c0f9005e049413185990f7a1f149578813023203e408a829904c6091c0339130824b03e401c8115053219cc09e8023224e04942609178827b00e408c80f905320a8c31682632002400c2cc87bd255e017c2609012823b130493841198072047408c84c3022a0a6484c8125266d047626186272149046607c80390986045414c82a30c5a189c1318fdf1fba3f8c2cc87bd0a72130409c8fe481f303e401c8115053218ac313915f22460494260916081f30a8c3159008807303e4315803922b103e631580f900720a8c80440f98ce6074c07c862b007211dc339813d0eaa03e601c82a30c56414491b86270c5600e492280390c5a18ac8d586730c56045401c80f904c600b430e87bd255e24fc51290b9098e491a07cc29923960a648e382a3205a074c07c91c880730a64316867304c600e40df802f023204748cf85990f8a204c8e780678bce019a08ec1190ce600e40df81150c5a098c0c4811d0bce497449f87cb264a071208ec039005e19cc0df81150c5a189c131807303de1f2c49f9259023a079a0f7c039005e4c1403341e78b321b1c8d74189823206243e59305264a079c2f38039005e019a0f3c0390ce606fc3168263038b16648d94189898e19cc01c81bf022a098c0c482472179062608c80f98bce03e208ec7c51026019a08cc673007206fc0118115053218b413191cd235a16643de92af127e493c2638247217500e608a8299054618b431382630072407c817905703121662033c6730c1e046201cc299054618b4339860f04c6065c01c80672062406c01d85990f8a204c08c82a30532179c81b403980720454151862d0c4e19cc3de86db204640840e2811d1bde0e8403985750d8e13f49cf84bb2049046626e805d0871019e13197708073045414c82a30c5a189c314867304c6019c01c811904d6416c81a906f0c3a5e2c9bf87bd1fce4abc9e884c720e5019e7f88fef1fda3fcc033803b0c3a5e2c3de8fdb255e4f442638ff48233046408a8299054618b43138263203e40bc82b809703131ef495785390272416426382471fc104e6363868105be191c35e41198072045414c82a30c5a183c13181190872202c40a92af0ee2025c80d80670c9a3a9c9e88fdd098e409208cc673032e0a64151826300ba137409c80970f7a4abc08c93e1206104e6151862d204204762f3902882330a6415182630bce4f8481b40878d8e021a08ac62d221618ac31386730232045409e84dd023a1f6c0c4844d23d90456339862b0546046426181150bce086a08ac115024f085c8f941198c5a442c14c82a30c56189c31486730c1e098c09c8119024e13642f384d101fa44f208cc299054618ac313867301ce04620c4c60f04c600ec02e84390c46205209ec03309b904e614c82a30c56189c33981390eba046610d801b0982046409e41398272179c8a241398c5a442c14c82a30c56189c31486730c1e098c093c11523fe46fc8fd903d23d200bc0df91f3216604e426091fc821b19cc26e805d053219cc26184c1024e06442d680b30312)))) (q (q (ReplayFast.packedGroup 6 0x3141a18033046a08b42e1801b02ae133c02d8109018606ba041c0c50036055c046813500da020c0d7408d818a006c0ab825d00d901f60da820a804b1f9c03e856b030e052c27296512ec616ac06584b905f214ec0ef802502b60594154407d811a03cc062807d01c20144054875b005a08c203ec08d01e6061c1fa807d0035038607095d0811b159c083818705f2139406585cb0396056c0ef84a709ea0232083c18709ca5944065870d03a20e243ac821f0396077c0ad40fd830a008c921409383fa419a03ec093015208e403e948881b3035406c867481e70e2c01b40d58cfa005497440b3816e01161e980a10b4e1a5c78f889911424a743ba80b313e20354b17804515be03cc56d86690d9903ce12881ef2cf9011605085a707a61a5c05989f11e3e226494e80d52c5e22843ba8019008a1fd456d40458cd20bf402240d5908e0042059c0b30d7202841e98f1f113e1dcc2d3801b01aa58bc56f929909aa2b840be80e7004238fc00c40e786ee093a06ac01100364a6406a802101ce5de4102816902fd039e57086f10205035600d958d07122b7ca288adc8167058c050c0a1165603f420080a1165602cc5a880d501e604ea06ac0d515a2039c57383cb0036071c7e240b381aa2b440508b2b01660dec57d813f161903560508b2b0036583c01081d901ce2b9c1be80b316a21cbc586943d016e260c58e40b381ce2b9c101801a8143006c0738ae70142034459b40a18166008406a8ad107ea5a340508b5081ab02cc010837701ce2b9c00d91012ade04dc1f996eb00220fd42e284e501422d4437880b70ac6394c4458b0d01aa163c57d87690e025652059c0e715ce006c2b895fd15a202cc0088a8f06822d42059c0b30035039eb178011021a2cac08380210036039c59b977902d2385410e8b50821b039c07ed299166d039e00d80fd07fa039c5a8962f0022006c4938a7315a1039eb17801101ce2cac00d85c9020e00841fe8200820f563400d40e78036039c07ed58d0041039e0738e8d15a1039e539825280cb441428e9260803300640088089161203f4557801b00ca1dbc58396a10ffa04ac07340658032004407e8aaf003601940bd8b15036e039a07ec08916120df400d80fd15ba041c1018b14820f03f456e808916120df400c8011003604ac3fe8fc506aa18040a640fd8032094a073d62f15b903460e396a08113006c00c80110112041c58a40a187b65d5c00d408980360064008808915ba13540504089803602cc55784d50036158c0f58ed1016e0be400d83f30b8616ac06880890e02070a044c0890e9d034600d8563022502ce2b185c5030e0e24bb19335039a0744037865d02b612040ef8188811322ac44d8b0d2d360d645838e8d02f500660448b0900324a64583408981122c1c06880b315b90346aed88b10f7222ac3d480d1162a0fb438385bf0112233c00d8a27155e01940bd85a903f205b470940d181122c1caed88b10f7202cc56e973f1c6a2aba059c01b2b1a057c5578a7302f50226108801980360064557805302f6022458a8a8f2b1a2b72044c019155e105400d401986ee155c059801b00322c5470a808915b90066059801b07a20ddc2ab80192bd205ca059c01b0dd21bc40478b14810f038c1f1812d02c23a5c0f6407d875201f202ac67d002a4d3a01dc421003500ce1e483d1073500be0a98301016d00b60f18072802b005401780bb016619cc17c80150c5a18ac313862904c600b49229287237600eca7987bd0f8a4abc3c08033218e130c263823724b64a1414d920529664772019d24504c64814019823724b60a6c8ee864d1d4d00ce76c8263098212e4942805f23ba0a6c448907100465524068926e805b02cc00a802f0c5a18ac31386290ce617c4131802d010e00cc08c91f704361ef414d92af27c2470a019c087002a02cc31386290be219cc315862d005e00b4019823b203100ce0198087002a18b4131829b2262039c88e4033810e005405980330be219cc31486270c5618b4017802d04c604f40978219095a05bc3de92af0a7204542638055053600f48448139212d015633980150be218a4313862b0c5a00bc059802d0066021c09e812f043212b4131816f0f7a4abc08a8151098e14e408680fd063e01548b94151a366421c0df815082df07142cc81bf215a421c0a8c03d205104be33980150be218a4313862b0c5a00bc059802d0066021c09e82630d8e04bc3e593250b3242b426391bc827b18ac85a821b007a1f6c0dd908e825f021c00a80b3006617c433986290c4e18ac316802f005a1b1c08a84c701fa00f43ed81bb212d045600a867304c642f40df8fe905364f848584087802a02cc01985f10ce618a4313862b0c5a00bc016860f04c649248f891ab063e088404387bd0d8e4abc9238115098e42e2019c01b01ca00cc028844c822b48dc8f8826309b2187c00881931d4e472c14d805d0929021e05980150c5618a492480730e42125202ac02f0c4e18a434086c70c8a01cc0d6812f0d7a13643ce8dfa805b098c26184c1022a0a6c448805520a247c48d590b9248e00b4171808680ab12e426082f9037a05443639289237a41d48648fd100460154938813d01a314ac0684151a2160464821803b0f8a008c3c09201264623fc881411584c60bcc769811502a2468c8e191e123be0c7c3638d1710de) (q (ReplayFast.packedGroup 6 0x1a840f080e880cf1d5c033810daea2006204ec067006e013c34782f9264e18c4001810d0d521a9c3a0868b01390436aab80f1021a103c3a08756821b50fcaab80db01e218c433e87870e7e0d4c074409daaae036c078809d069501c626184bf112d019e01080370cfa013c033900f22ea06a4011955721ad019e00f8070806f007c1ae8049009e0be40868855006e165408880670cb61e42088c35d0cfa03d201bc10d10aa013c05c8037274201240b2410d817200dc1ae867d009e0734b01806f040d03fe2c484e509ce13dca1c80fe82130bfc57940e1830a07d40614023a2ea008c8ae402b8d1e00ac0708011016a45d428c916a816b04440c281d722d102be04680730f85029e0df9062814b493c12d802320b1020603d807300a101ae17f8ade8027020c03580af014a020428481b50025021684e90a103e6428a041c06b014e02bc04c8083011a139407281b502b60be499a81df0cba0212053c08309ca03940da868c80d7029c035407d8ca60182035c08d0106007c03984e500d60594072807d0169029e0468083003e01aca504013814e02a42728083011a0604529815b05f2004c06e4107811a018406a87a0806300c40c740d180c203543b3400181a2000207dc125000103d60d8800081cf059c00040e5a8da0002071c14f00010216042800081c30bb400040818102000206ec3150001033616980008197385400040c9877e0002062c4950001030e23b8000807b00f400040bb8a2a000203bc077000102b62b48000815724f400040a98c3e0002053d2a50001023e047800081375644000408d8b8a0002045c5df0001021e2b88000810715ac000407b8b8e0002039c5ab000101b63a9800080b7135400040518bd20002027c5e7000101262f28000806b178c00040338bc20002016c56f0001007e26c800080373d0400d95031ffd006e0d481a32199003e2b18001801e000401a400f806600b411a801b001e0e8c024874b001e00cc11a83a300020d341e885c300e60904b748394801f00cc0008073046a03141f683cd001e016c17f84cf0852170c1d6400f87da0004016800f033208d4062801b003e1d2c0ac401f80660f340078001005a5ad498e80f50bfd0006016801b1c724a6400d809b253201cc00f804f005a0004062914502d6072403d8865033e12aa027c02d07ba006c062804f01f60332027c051005a006c15a83fb063a520c027405187ee03140dc404782fa039a016c00100e6006c062844d0d52460426b817c801f008400d8051018a1aa422680470036003c023800100e6006c01682db03b9011e0b88021008e0e24117404780360144023802500d9011e1c280330036026c00f8001046a011c016808323ca480c0d583a2808f000400d80c505b6011a041c00100e6006c170802d04de480c0fb828b0156410a036c01b02420c8a024c01f0b520f4c000807302ea46240b591450d9227c2000c0010caa0124030c67d002a19d2024c4d70035001e09380cb042a479a000c001000e0124030867d045e037424d841929f61442024c061000e18b40ba804926be5abc0d2400780c201240368083018a1d6c8a28265000d020e02480c5044500d6043803480db006c06283e30261018600082a1003602b405482a3002a012403980c50cea0354327875500da513c472808b00b6043405d80e4809303143aa804900c201b6000801b002a0a8c056867501aa0512030c183010501260c1804900e5001e019801f046a0b8400396b305b1001e039823505b20c440cd82e880030184000800700da0e1c03980c5059209dc06186971d1a031416482f72caa08f2036c00700c200040369751003e023405383092d1a4a6417b40a7800e0e1c000408d818a0232036c06d003d02361c382c880db03141708329071a0e4c1b0400780da01cc0ba8007009307748a2400782ea01b403980c5000e07248a24007800201b41b58073046a0124347808d003e3dac44c929d000e0904afb83a2800f08d4003848e811b189c00d83e301c60384a7d81ec809305d404680732322451417f8048811b01cc15f839480db0004030801b00da023414f80a71c065752053c1af00020dac00d8239046a0c9c06489490645023611a806105b20314164800106d6198c03981072bea22ac44d8087014e0cb47b5801f0c6e0232043c0c50ea901b61b5866300e608d400d80c50d1e189c03682c905b2041c19695f51156226c7b5801f010e1a8c04692ed0d16581a083c6df003501b631380c500da4bb408986a480db0ad44f9801a8003006c0368107054a00040848115058e0b1411581230e160c4c1124115818a54c4abc81138d1607fa084c22f00da1834062875b0036041c08495c100b6043402880e4821b489c8f282df23890426117807303ba51f2083c0c300d90386062801b0d460ae447240a7818a0b24039869704ed01b60629507014e0314226801b013601b4023920501ca00b426b8146814f0184039801b018a08bc04d80a701c20afc16440e1845e5704053801b013601cc11a80c50066069c2d2869700b6477490282ff05be0e8c1ab834c8197049c10a8023207501260628048818703143c8947680c303143aa8060811b006c062875b005a0f8c071808702f2489a041c02d228901b606286a9089a4892004c8890012504a019c0c50036055c036808300e6) (ReplayFast.packedGroup 6 0x95c91c830105fe1ec44528f1f003e034c0058e351606069c5924001803e033c05b80a1000200fc1f580490796169c12b8a0124720bfc1b887a7162e4a7417a4049803e00fc00080d3001602dc56583052d6a2b2201fc01f019e034c05083ed006e280412a4037803e0dc4a8a8ae0806b007c01a80a1016e101450087ff090e2b62000c01f01a6033c05b800107da00dc180803e8087007c148403f803e034c050825704a9000600f80d3016e02841f580370602095c0008aca806f007c0508ac512222bd201ac01f0dcd00ce00f8ae12d6a2bd2018c17d03d6041c909402fabee00c2009c01300ed00ae00780b080530fcc00f83ed15c5008e00f8b08803b01b4075401b80b6000a00ac01f016e00bc0848152802701cc25f80aa8013004c00a801f0036002487f81990172008c00e8297033202e4131807f098201bc43991892262451488e91950d864212011c199002a007c00d8009004600fc1ff807e8047008c87f4015803e002487f80150026066405c82a30045004e004801300410056004801f00d202e4151801501b1008e8ab819d21b9006e00f801a803b03cc14e80b8803702040048043010e022c23d8023007a504c01440098012021c00e8009010e008400d918900fa08fa00dc0090036022c2a582f90cc600cc0158e1f052500ce0fa80c4803b1404010801b832a43fa004d0ff006a00dc004801b20ce49a400e926903ae494c7d682f900aa050200ed06703ae494c7d6801f05f2130c32e803321860084448845509824754938864105ce015a00dc009006a43fc00d815d030a074c92b401b803600dc17c803300aa4c9c4488049017a01340c2902920ee00747fb404da50246e400e90ee8037387c0c28fbc801300d401b801b009a07ac01b801f20ce49a40eb9253016e350c00486c5023900d6032801f00ce0344008803501aa49da033c065003e43fc28d80d10021019600f807d01a2004406a806480af015c0738e19212a02fc07b879328e9013e0398828806b148428c91068053020403c801f009e004403380f9008600d44f683b5005101e6103804f00fd01d637892ef2ad2040a017c263005d012e0f5804a80e3007c599406180b60182034c1b50025019e80c918903ae45ca009c05b00ce004c448836701e60d92033c06701aa007c0438545023e0042033c067010e03d4372843f010e18d4079867e80cb01949294067810e0202031c01f0219017e27281068083016c020405d816a403c8ba81d322d5010603980870136000ca0d92990ead00f600780ae806b090c87f40238086062a004c009004600d40e7804f24fa075c92d4035806a0024122403995de02cc5614035a9fe007c9938027859e0062011c0090046073c8309057003e03548c780ab0a320042011c04f20e10026004807d085e08a40138ed91c22008c04584b909e20102011c03500f2038c01e81990045009e0fa91808013009c0048fb11eea18ac1044009804e3b6425c805d019a3b6402a93270986130444880090236012401c405d804e01f49204039a36e431493c91d724f643b402f92b1012d009e76c8027209a384401c906f00ab01ec25c84f2807300e438e9060809301ec25c84f4807300e429985010083037c07140398cc622448198e111db24c9c280902302363fcc03984ff09da01ec265906f0b363f8c04b84c90f7a01d483640279db2009c01c807309da00f603d84b9091100e60138039030a3e8c76c807b097213d40804039830a198c0718039112203048e884c3098242fc993926b236a180c7554039830a038c7d18ed90067023403984e508dd009e33181fb009e4912003c007004e000c0d086c7006500de04980fd24d207d491f402b8056495c91b81f520b900ce052825b032e029a015c02b0366075c828402ba0d606fc921402780ba48fc01c9066801b0fb402c4003809e000c03686a90fea00da001c00d007a000a011c13300e1000e01180030042007c006803704c6130c2608085004e0274072825f007e0ffa013c07305f21654272977f00220794061912722f245d40fa805f01461f2c1ff9325004e01044249112804700341034003801a012401180030e7e01542854003801a008c015804900661a3c17c8003097a01542cd402b801a027c0248033020a1a8c317963b0a22070407f40238eae00ac00680228057003401b80830132115444883670f221cfc28881b503820d92006d3270c6250fc034802b003e0032015c06d081e1e1c354400d8eae0d7401b93932aae036c03486310e7e0374015820507160032015d3272aae0d7403980670e7e18c406e824b0152139c06d802b0c7247ac6ff91f9207a075c8f9402ba64e0d74033873f0c62037405480631122197c015906524ce075c92840a980c2195403140678c621d5c39f80dd00cd01a6aab835d01e1018e31d9127201a45ec1269112807b01843c8873f0ca60124027803d0a15008e034873f009e0124aac80ed0d3e1a840318023007a027a011c653009e02a401180a28153013c07080a280d3013c70387e10d521cfc07680a90e1e03a202ac04f040e00f62748037009e015470380610f22162439f87410a2203ec034803d007e242a01ec2a1007a0b2a04ec049009e00cc4ef9424806f007c01b406783b6004201bc67d006e013c04e809f09720124019868f00060064033873f0d3e))) (q (ReplayFast.packedGroup 5 0x162009c01f0002000c01080a10b4a004c03a82271599004e00f85bf0006008400080a1016e0d641e988992dd24a8458c8f17040a2b8a001c01f0002028405b801300a62b3400a800302ee595c1ac400380f6007c00a80010026021c05b809500a2016c00181db02fa0964374946507ca008a00ad5150051004e00f80168013007c05080130b4e018c010806d002a016c00481eb02d2043c00e8ae0802b016c00f806d00c6008405b800902d257b444e87b70f4a0224064804b0c2e2bca009c01f0026018c01080b715b22b0c036808f07b654fc374801107ea0054445805b03d605f4986872c802b170c1f992a1253a57b43a781690e0202b40044013803e018c01080a1016e01142d280131596016c0234013803e02dc39a8063004200e4a9f80110142169434b83d507020c3c1ad889b0e6e006437483390466016c06e400d803e155c0508ad916662bbc2d383770285001e02d81ea8003007c0008021016e001c016800f02fa00340084007803e02dc003800b80b605f2003c01f0002008400580110aae001c8ba400d86fa0032003c061003e002c00885fd0be217ec00986530c9e0054012800700b619f2003c01f025202dc158829f000e500c0134025800200842ab837d2295005603d807300360142009c01f002602dc02d817d003e0004010800b0022155c00c926906fa10043ab83e528ca1ba439680911115004e00f80010042002c0088557016e016c0be800324d1002e200800b0002016c00f84e5004202dc0be81eb020e1d5c934400b803e1394000802106fa02dc397805b02fa07ac01881071f3e00ac1a980128003545400f8019003e034c0008ac3001602dc00a83012d6a2b1200ac01f0802034c0008029016e02842148ad90e5e00540f48017804a004200ac0c70015000600f807b002a02dc00b84010052028400c80ef15de0f9404a800b0002021c028805b00064b6200bc015008200da00ac01f0016000405b80a1022e058c1bd8371003200cc97b80171605002e00f800b000202dc20080a1003200bc17f806b002a045c1b88149162d00be00f800b0796075420080290142095c20387fd0ffe1ea445a8035003e4a7495080b7041e00ba01ac01f080200a400583cb016e101c40187750ffa4a7456f86b9296e1d3436980110e0205540be400b803e034c05b8ac315920bfc35c805b02fa0a22000c01f01a6002c06780b70142000401a83ed007e0f2c2d3825724721ec44528f1f0086545400b806a807f007c0698254806b007c069800b000200fc01a837b01ae2b1201ac01f00160fac06780b7006a260c00b8ac8807f007c1f58001019e02dc05083cb0b4e) (q (ReplayFast.packedGroup 3 0x1494c801f0002018c01080a1016e001c02285a500ea2b2a003c01f0002018c010800d00e20ddc02c83f1040a2c92002c01f016e05f400180110002018c0108479007600140388aef06ee09a2002c01f0002000c23c803b0022018c01080a10b4a01d4a9f8ae08007003c00f82f90002018c01080b703d605f4039805f007a3e7c02784bf00b9000600f80010022000c01080b709ca003c02d8107000e05f48ba4001800a0004009817701d6006ca0d4005803e02840008005159a169c00180210aae02dc593810b02862b8c1028b1907e2002a002c01f0002004c0bb8003004202dc1f38e8d02160014014800b8016) (ReplayFast.packedGroup 1 0x5b0002000c065800900f6000400180bb00da24c2001c01f0006004400080b702fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36922 : (runProg 6 (evenMask 217) (s36922,get4 s36922 0) p36922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z6779 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),(R (R Z4354 u22 22) u120 120),(R (R Z7672 u64 64) u88 88),(R Z772 u80 80)⟩,⟨Z1606,(R Z5079 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z149,Z3825,(R (R Z6940 u16 16) u80 80),Z149⟩,⟨Z1004,(R Z4603 u102 102),(R Z7841 u64 64),Z1004⟩,⟨(R u104 Z1851 104),Z5222,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2682 49),(R Z6186 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,(R Z4042 u8 8),Z7323,Z332⟩,⟨Z1219,(R (R Z4795 u8 8) u120 120),Z1219,Z1219⟩,⟨(R u106 Z2177 106),(R (R Z5386 u102 102) u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z6390,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4200,(R (R Z7474 u16 16) u80 80),Z545⟩,⟨(R u91 Z1440 91),Z4931,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2314 109),Z5603,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z6566 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,Z6799,(R u65 Z31 65)⟩,⟨(R Z905 u22 22),(R Z4405 u120 120),(R Z7722 u64 64),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5106 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6028 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3877,(R (R Z7075 u16 16) u80 80),Z179⟩,⟨Z1031,(R Z4696 u120 120),Z1031,Z1031⟩,⟨(R u45 Z1879 45),Z5262,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,Z6242,Z2778,Z2778⟩⟩,⟨⟨(R u104 Z392 104),Z4068,(R (R Z7412 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1323,(R Z4821 u8 8),Z1323,Z1323⟩,⟨Z2209,(R Z5437 u22 22),Z2209,Z2209⟩,⟨(R u60 Z3068 60),Z6436,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z573,(R Z4240 u120 120),Z7496,Z573⟩,⟨(R u29 Z1477 29),(R Z4961 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z5708 u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,Z6632,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z6826 u88 88),(R u65 Z64 65)⟩,⟨Z936,Z4452,Z7754,Z936⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3978 u8 8),Z7154,(R u1 Z206 1)⟩,⟨Z1128,(R Z4749 u8 8),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5303 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2832 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z476,Z4115,(R (R (R Z7431 u16 16) u80 80) u88 88),Z476⟩,⟨Z1359,(R (R Z4859 u8 8) u102 102),Z1359,Z1359⟩,⟨Z2237,(R (R Z5476 u22 22) u102 102),Z2237,Z2237⟩,⟨Z3199,(R Z6476 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z605,Z4291,(R Z7572 u88 88),Z605⟩,⟨(R u93 Z1497 93),(R Z4987 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z5759 u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,Z6674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,Z6864,(R u1 Z101 1)⟩,⟨Z985,(R Z4553 u102 102),(R Z7796 u64 64),Z985⟩,⟨Z1827,Z5197,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z6136,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,(R Z4008 u8 8),Z7221,Z285⟩,⟨Z1157,(R Z4771 u8 8),Z1157,Z1157⟩,⟨(R u45 Z2096 45),Z5342,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2921 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4156 u102 102),(R (R Z7449 u16 16) u80 80),(R u106 Z503 106)⟩,⟨(R u91 Z1408 91),Z4905,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R Z2264 u42 42),Z5536,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3317,Z6528,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4320 u22 22),(R Z7631 u64 64),Z671⟩,⟨(R u93 Z1533 93),Z5049,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2469 104),Z5954,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3545,Z6739,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z6783 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z830,(R Z4363 u22 22),(R (R Z7686 u64 64) u88 88),Z830⟩,⟨(R (R Z1631 u16 16) u64 64),Z5086,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6004,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3854,(R Z6970 u64 64),(R Z163 u8 8)⟩,⟨Z1008,(R Z4615 u102 102),(R Z7850 u64 64),Z1008⟩,⟨(R u104 Z1855 104),Z5229,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2713 113),Z6194,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4051,(R (R Z7398 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1254,(R (R Z4802 u8 8) u22 22),Z1254,Z1254⟩,⟨(R u106 Z2182 106),(R Z5408 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3011 63),(R Z6404 u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u91 Z550 91),Z4210,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u91 Z550 91)⟩,⟨(R u91 Z1445 91),Z4939,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2318 109),Z5612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R Z6805 u64 64),(R u1 Z36 1)⟩,⟨Z920,Z4414,Z7730,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5113,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z3881,(R (R Z7080 u16 16) u80 80),Z184⟩,⟨(R Z1038 u88 88),(R Z4733 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5268 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6258,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4080,(R (R Z7417 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1335,(R Z4828 u8 8),Z1335,Z1335⟩,⟨Z2215,(R Z5454 u22 22),Z2215,Z2215⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6448 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z580,(R Z4254 u22 22),(R Z7521 u64 64),Z580⟩,⟨(R u93 Z1485 93),Z4968,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z5719 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3452,Z6644,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z6841,(R u65 Z68 65)⟩,⟨(R Z958 u27 27),Z4515,(R Z7767 u64 64),(R Z958 u27 27)⟩,⟨Z1789,(R Z5160 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6098 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3983 u8 8),(R Z7169 u64 64),(R u65 Z232 65)⟩,⟨Z1141,(R Z4754 u8 8),Z1141,Z1141⟩,⟨(R u103 Z2015 103),(R Z5314 u22 22),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2847,(R (R Z6313 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z488,(R Z4130 u22 22),(R (R Z7435 u16 16) u80 80),Z488⟩,⟨(R u91 Z1391 91),(R Z4866 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2241,(R (R Z5495 u22 22) u120 120),Z2241,Z2241⟩,⟨Z3209,(R (R Z6492 u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z612 u80 80),Z4296,Z7590,(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5008 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z5781,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R Z6688 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z6869,(R u65 Z115 65)⟩,⟨Z992,Z4568,(R Z7822 u64 64),Z992⟩,⟨Z1834,Z5203,Z1834,Z1834⟩,⟨(R u60 Z2646 60),Z6148,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4016 u8 8) u102 102),Z7246,(R Z296 u102 102)⟩,⟨Z1170,(R Z4778 u8 8),Z1170,Z1170⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5348 u120 120),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2946,Z6350,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4170,(R (R Z7454 u16 16) u80 80),Z512⟩,⟨(R u91 Z1412 91),Z4910,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2273,(R Z5542 u102 102),Z2273,Z2273⟩,⟨Z3321,Z6536,Z3321,Z3321⟩⟩,⟨⟨(R Z695 u16 16),(R Z4330 u22 22),(R Z7645 u88 88),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5059,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),Z5962,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3555,(R Z6747 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z6788 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4377,(R Z7704 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5092 u22 22),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6012,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3861,Z6983,(R Z167 u8 8)⟩,⟨Z1017,(R Z4677 u120 120),Z1017,Z1017⟩,⟨Z1859,Z5236,Z1859,Z1859⟩,⟨Z2737,Z6208,Z2737,Z2737⟩⟩,⟨⟨Z343,Z4056,(R (R Z7402 u16 16) u80 80),Z343⟩,⟨(R u93 Z1286 93),(R (R Z4808 u8 8) u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2186 106),(R (R Z5422 u22 22) u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3054 60),Z6412,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,Z4216,(R (R (R Z7482 u16 16) u64 64) u80 80),Z556⟩,⟨Z1453,Z4947,Z1453,Z1453⟩,⟨(R u109 Z2322 109),(R Z5620 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z6586,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z6811,(R u1 Z40 1)⟩,⟨Z926,Z4432,Z7735,Z926⟩,⟨Z1725,(R Z5123 u120 120),Z1725,Z1725⟩,⟨(R u113 Z2554 113),(R Z6054 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,Z3885,(R Z7106 u64 64),Z188⟩,⟨(R u29 Z1057 29),(R Z4737 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),Z5275,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2789 63),(R (R Z6293 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4088 u102 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z4834 u8 8) u120 120),Z1348,Z1348⟩,⟨Z2223,(R (R Z5460 u22 22) u120 120),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6456 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4263,Z7536,(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z4974,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5738,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3458,Z6656,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R Z6847 u64 64),Z87⟩,⟨(R u91 Z967 91),Z4531,Z7780,(R u91 Z967 91)⟩,⟨(R u103 Z1809 103),(R Z5179 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),Z6114,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,(R (R Z3990 u8 8) u22 22),(R (R Z7191 u16 16) u80 80),Z256⟩,⟨(R Z1145 u88 88),(R (R Z4759 u8 8) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5322 u22 22),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4138,(R (R Z7440 u16 16) u80 80),(R u106 Z495 106)⟩,⟨(R u91 Z1395 91),(R (R Z4874 u8 8) u102 102),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2249,Z5510,Z2249,Z2249⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6500,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4308,Z7613,(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),Z5019,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z5805 u102 102),Z2435,Z2435⟩,⟨Z3505,(R Z6698 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3801,(R Z6877 u64 64),(R u65 Z125 65)⟩,⟨Z996,(R Z4573 u120 120),(R Z7829 u64 64),Z996⟩,⟨(R Z1843 u40 40),(R Z5209 u22 22),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z6160,Z2664,Z2664⟩⟩,⟨⟨Z300,(R Z4029 u8 8),(R (R Z7297 u16 16) u80 80),Z300⟩,⟨(R Z1196 u88 88),(R (R Z4784 u8 8) u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2166 106),Z5367,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z2959 60),Z6364,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z525,(R Z4176 u120 120),(R (R Z7459 u16 16) u80 80),Z525⟩,⟨(R u60 Z1426 60),Z4919,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2281 106),(R Z5553 u102 102),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3328,Z6548,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4336 u22 22) u102 102),(R (R Z7651 u64 64) u88 88),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5067,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),Z5976,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z6755,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4401,Z7716,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5098 u22 22) u120 120),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6020,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3873,(R (R Z7069 u16 16) u80 80),Z175⟩,⟨Z1024,Z4688,Z1024,Z1024⟩,⟨(R u104 Z1863 104),(R Z5243 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2751,Z6218,Z2751,Z2751⟩⟩,⟨⟨Z347,(R Z4063 u22 22),(R (R Z7408 u16 16) u80 80),Z347⟩,⟨Z1311,(R Z4815 u8 8),Z1311,Z1311⟩,⟨Z2197,(R Z5429 u22 22),Z2197,Z2197⟩,⟨(R u60 Z3061 60),Z6426,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,Z4232,(R (R (R Z7487 u16 16) u64 64) u80 80),Z565⟩,⟨(R u29 Z1470 29),(R Z4953 u22 22),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z5639 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3415,Z6594,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z6819 u88 88),(R u1 Z44 1)⟩,⟨Z931,Z4448,Z7748,Z931⟩,⟨(R Z1737 u42 42),Z5143,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2558 113),Z6068,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z3954,(R Z7136 u64 64),Z192⟩,⟨(R u93 Z1077 93),(R (R Z4742 u8 8) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5283 u102 102),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u63 Z2796 63),(R (R Z6300 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z460,Z4103,(R (R (R Z7427 u16 16) u80 80) u88 88),Z460⟩,⟨Z1355,(R Z4853 u8 8),Z1355,Z1355⟩,⟨Z2230,(R Z5468 u22 22),Z2230,Z2230⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6468 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4276,(R Z7556 u64 64),Z595⟩,⟨(R u93 Z1493 93),Z4981,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z5745,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,Z6664,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z6852,(R u1 Z91 1)⟩,⟨(R u91 Z971 91),(R Z4537 u120 120),Z7787,(R u91 Z971 91)⟩,⟨Z1820,(R Z5188 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6128,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z275,(R Z3996 u8 8),(R (R Z7197 u16 16) u80 80),Z275⟩,⟨Z1149,(R Z4766 u8 8),Z1149,Z1149⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5334,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u49 Z2895 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z499,Z4148,(R (R Z7444 u16 16) u80 80),Z499⟩,⟨(R u91 Z1403 91),(R (R Z4894 u8 8) u120 120),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u60 Z2259 60),(R Z5517 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6518,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4316 u22 22),(R Z7622 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5027 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5853 u120 120),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3519,(R Z6712 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1000,(R Z4599 u102 102),Z7833,Z1000⟩,⟨Z1847,(R Z5216 u22 22),Z1847,Z1847⟩,⟨(R Z2677 u120 120),(R (R Z6173 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z328,(R (R Z4033 u8 8) u120 120),(R (R Z7302 u16 16) u80 80),Z328⟩,⟨Z1200,(R Z4789 u8 8),Z1200,Z1200⟩,⟨(R u106 Z2173 106),Z5376,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2989 106),Z6378,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u91 Z541 91),Z4190,(R (R Z7470 u16 16) u80 80),(R u91 Z541 91)⟩,⟨Z1430,Z4924,Z1430,Z1430⟩,⟨(R u45 Z2298 45),Z5575,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z6558,Z3339,Z3339⟩⟩,⟨⟨(R Z747 u16 16),(R Z4349 u22 22),(R Z7667 u88 88),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5073 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z5984 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R (R Z6764 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z6780 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z773 u80 80),(R (R Z4356 u22 22) u120 120),(R (R Z7677 u64 64) u88 88),(R Z773 u80 80)⟩,⟨(R Z1628 u64 64),Z5082,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z5994,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z156,Z3826,(R (R Z6944 u16 16) u80 80),Z156⟩,⟨Z1005,(R Z4604 u102 102),(R Z7842 u64 64),Z1005⟩,⟨Z1852,Z5224,Z1852,Z1852⟩,⟨(R u49 Z2694 49),(R Z6188 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4043 u8 8),(R (R Z7342 u64 64) u88 88),(R u103 Z333 103)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4797 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u106 Z2178 106),(R Z5388 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6394,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u91 Z546 91),Z4202,(R (R Z7475 u16 16) u80 80),(R u91 Z546 91)⟩,⟨(R u91 Z1441 91),Z4932,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2315 109),(R Z5604 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R Z6568 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z6801,(R u65 Z32 65)⟩,⟨(R Z906 u22 22),(R Z4406 u120 120),Z7724,(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5109,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6030,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3878,(R (R Z7076 u16 16) u80 80),Z180⟩,⟨Z1035,Z4703,Z1035,Z1035⟩,⟨(R u45 Z1880 45),Z5263,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6244,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4070,(R (R Z7413 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,(R (R Z4822 u8 8) u120 120),Z1327,Z1327⟩,⟨Z2210,(R Z5438 u22 22),Z2210,Z2210⟩,⟨(R u60 Z3072 60),Z6438,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z574,Z4246,(R Z7500 u64 64),Z574⟩,⟨(R u29 Z1478 29),(R (R Z4962 u22 22) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2333 45),Z5712,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,Z6636,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z6828 u64 64) u88 88),(R u65 Z65 65)⟩,⟨Z943,Z4462,(R Z7758 u64 64),Z943⟩,⟨Z1773,(R Z5153 u120 120),Z1773,Z1773⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3979 u8 8),(R Z7157 u64 64),(R u65 Z221 65)⟩,⟨Z1138,(R Z4751 u8 8),Z1138,Z1138⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5305,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6309 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z480,Z4122,(R (R (R Z7432 u16 16) u80 80) u88 88),Z480⟩,⟨(R u91 Z1388 91),(R Z4862 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2238,(R (R (R Z5477 u22 22) u102 102) u120 120),Z2238,Z2238⟩,⟨Z3206,(R Z6478 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z606,Z4293,(R (R Z7577 u64 64) u88 88),Z606⟩,⟨(R u93 Z1498 93),(R Z5003 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5774,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3493,Z6676,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,Z6865,(R u1 Z102 1)⟩,⟨Z989,(R Z4555 u102 102),Z7818,Z989⟩,⟨Z1828,Z5198,Z1828,Z1828⟩,⟨Z2628,Z6142,Z2628,Z2628⟩⟩,⟨⟨Z287,(R Z4011 u8 8),(R Z7232 u88 88),Z287⟩,⟨Z1158,(R Z4773 u8 8),Z1158,Z1158⟩,⟨(R Z2107 u42 42),(R Z5343 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4166,(R (R Z7450 u16 16) u80 80),(R u106 Z504 106)⟩,⟨(R u91 Z1409 91),(R Z4906 u22 22),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u106 Z2269 106),Z5537,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3318,(R Z6530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z692 u16 16),(R Z4326 u22 22),(R Z7633 u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5052 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2472 104),Z5956,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3546,Z6743,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z6784 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4364 u22 22),Z7693,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5088 u22 22),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6006,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3858,(R Z6971 u88 88),(R Z164 u8 8)⟩,⟨Z1009,(R Z4616 u102 102),(R Z7852 u64 64),Z1009⟩,⟨(R u104 Z1856 104),Z5230,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2714 113),Z6196,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4052,(R (R (R Z7399 u16 16) u80 80) u88 88),Z340⟩,⟨(R u29 Z1261 29),(R (R Z4803 u8 8) u22 22),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2183 106),Z5410,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u91 Z3041 91),Z6406,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z551,Z4211,(R (R Z7479 u16 16) u80 80),Z551⟩,⟨(R u91 Z1447 91),Z4941,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2319 109),(R Z5613 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,Z6580,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R Z6806 u88 88),(R u1 Z37 1)⟩,⟨Z921,Z4415,(R Z7731 u64 64),Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5118 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6046,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3882,(R (R (R Z7081 u16 16) u64 64) u80 80),Z185⟩,⟨(R Z1040 u88 88),(R Z4734 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1934,Z5271,Z1934,Z1934⟩,⟨(R Z2785 u102 102),Z6266,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z420 1),Z4083,(R (R Z7419 u16 16) u80 80),(R u1 Z420 1)⟩,⟨Z1344,(R (R Z4829 u8 8) u102 102),Z1344,Z1344⟩,⟨Z2217,(R (R Z5455 u22 22) u102 102),Z2217,Z2217⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6450 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z581,(R Z4256 u22 22),(R Z7530 u64 64),Z581⟩,⟨(R u93 Z1486 93),Z4969,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5720 u102 102),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3454,Z6648,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z6842,(R u65 Z69 65)⟩,⟨Z959,Z4516,Z7776,Z959⟩,⟨(R u103 Z1796 103),(R (R Z5161 u102 102) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6102,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u8 8),(R (R Z7173 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R Z4755 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5317 u22 22),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2853,(R (R Z6314 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u106 Z489 106),(R Z4132 u22 22),(R (R Z7437 u16 16) u80 80),(R u106 Z489 106)⟩,⟨(R u91 Z1392 91),(R (R Z4870 u8 8) u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2242,(R Z5497 u22 22),Z2242,Z2242⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6494,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4298 u120 120),(R Z7596 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),Z5010,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5784 u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3500,Z6692,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z6873 u64 64),(R u65 Z116 65)⟩,⟨Z993,Z4569,Z7823,Z993⟩,⟨Z1838,(R Z5204 u120 120),Z1838,Z1838⟩,⟨Z2647,Z6150,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u102 102),(R Z4025 u8 8),(R Z7277 u64 64),(R Z297 u102 102)⟩,⟨Z1172,(R Z4779 u8 8),Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z5350,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2947 60),(R Z6354 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z513,Z4171,(R (R Z7455 u16 16) u80 80),Z513⟩,⟨Z1413,(R Z4912 u102 102),Z1413,Z1413⟩,⟨Z2275,Z5546,Z2275,Z2275⟩,⟨Z3323,Z6542,Z3323,Z3323⟩⟩,⟨⟨Z696,(R Z4332 u22 22),(R Z7646 u88 88),Z696⟩,⟨(R u29 Z1556 29),Z5060,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5966,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3559,(R (R Z6749 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R (R Z6789 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4384,Z7712,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5093 u22 22) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3863,Z6985,Z172⟩,⟨Z1018,(R Z4680 u120 120),Z1018,Z1018⟩,⟨Z1860,Z5237,Z1860,Z1860⟩,⟨Z2742,Z6210,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z344 103),Z4058,(R (R Z7404 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R (R Z4809 u8 8) u22 22) u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u106 Z2187 106),(R Z5425 u22 22),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3055 60),Z6414,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4219 u102 102),(R (R Z7484 u16 16) u80 80),(R u91 Z557 91)⟩,⟨Z1456,(R Z4948 u120 120),Z1456,Z1456⟩,⟨(R u109 Z2323 109),(R (R Z5621 u102 102) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,Z6588,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z6813,(R u1 Z41 1)⟩,⟨Z927,(R Z4435 u102 102),Z7736,Z927⟩,⟨Z1731,Z5138,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z6058,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3886,(R Z7111 u88 88),Z189⟩,⟨(R Z1065 u22 22),(R Z4738 u8 8),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1946 u40 40),(R Z5279 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2791,(R (R Z6294 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),Z4099,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z447 65)⟩,⟨Z1349,(R Z4836 u8 8),Z1349,Z1349⟩,⟨Z2224,(R Z5462 u22 22),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4270,(R Z7538 u64 64),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4975 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5739 u120 120),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3460,Z6658,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z6849,Z88⟩,⟨Z968,Z4532,(R Z7781 u64 64),Z968⟩,⟨(R u103 Z1810 103),Z5181,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,(R (R Z3992 u8 8) u22 22),(R (R Z7192 u16 16) u80 80),Z265⟩,⟨Z1146,(R Z4762 u8 8),Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R (R Z5323 u22 22) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6324 u16 16) u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z496,Z4140,(R (R Z7441 u16 16) u80 80),Z496⟩,⟨(R u91 Z1396 91),(R Z4889 u8 8),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2250 60),(R Z5512 u102 102),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3306,Z6508,Z3306,Z3306⟩⟩,⟨⟨(R Z617 u80 80),(R Z4313 u22 22),Z7614,(R Z617 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5023 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5807 u102 102) u120 120),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3506,(R Z6700 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z6878,(R u65 Z126 65)⟩,⟨Z997,(R Z4576 u120 120),Z7830,Z997⟩,⟨(R Z1844 u40 40),(R Z5211 u22 22),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2670,Z6162,Z2670,Z2670⟩⟩,⟨⟨Z314,(R Z4030 u8 8),(R (R Z7298 u16 16) u80 80),Z314⟩,⟨(R Z1197 u88 88),(R Z4785 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2170 106),Z5368,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z2961 60),Z6366,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z530,Z4182,(R (R (R Z7460 u16 16) u64 64) u80 80),Z530⟩,⟨Z1427,Z4921,Z1427,Z1427⟩,⟨(R u106 Z2283 106),(R Z5554 u102 102),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3333,Z6550,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),(R Z4346 u22 22),(R Z7653 u88 88),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5068,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z5978,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z6759,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z6793,(R u65 Z28 65)⟩,⟨Z883,Z4402,(R Z7717 u64 64),Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5100 u22 22),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6022,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3874,(R (R (R Z7070 u16 16) u80 80) u88 88),Z176⟩,⟨Z1025,(R Z4693 u120 120),Z1025,Z1025⟩,⟨Z1864,Z5245,Z1864,Z1864⟩,⟨(R Z2756 u22 22),Z6228,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z380,(R Z4064 u22 22),(R (R Z7409 u16 16) u80 80),Z380⟩,⟨Z1316,(R Z4816 u8 8),Z1316,Z1316⟩,⟨Z2198,(R Z5432 u22 22),Z2198,Z2198⟩,⟨(R u60 Z3062 60),Z6428,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,Z4233,(R (R (R Z7488 u16 16) u64 64) u80 80),Z567⟩,⟨(R u29 Z1471 29),(R Z4955 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z5641,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z6596,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R Z6820 u88 88),(R u1 Z45 1)⟩,⟨Z932,Z4449,Z7749,Z932⟩,⟨(R u106 Z1753 106),(R Z5144 u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2575,Z6074,Z2575,Z2575⟩⟩,⟨⟨Z193,(R Z3974 u8 8),Z7138,Z193⟩,⟨(R u93 Z1082 93),(R Z4745 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5298,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u63 Z2805 63),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z465,Z4104,(R (R (R Z7428 u16 16) u80 80) u88 88),Z465⟩,⟨Z1356,(R Z4854 u8 8),Z1356,Z1356⟩,⟨Z2232,(R (R Z5469 u22 22) u120 120),Z2232,Z2232⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6470 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4277 u102 102),(R Z7560 u64 64),Z599⟩,⟨(R u93 Z1494 93),(R Z4982 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5748 u120 120),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3467,Z6666,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z6853,(R u1 Z92 1)⟩,⟨Z972,Z4546,(R Z7790 u64 64),Z972⟩,⟨Z1821,(R Z5193 u22 22),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6130,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,(R Z4000 u8 8),(R (R Z7200 u16 16) u80 80),Z276⟩,⟨Z1151,(R Z4768 u8 8),Z1151,Z1151⟩,⟨(R u104 Z2074 104),Z5335,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2901 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4151,(R (R Z7446 u16 16) u80 80),(R u106 Z500 106)⟩,⟨(R u91 Z1404 91),(R Z4896 u8 8),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2260,Z5519,Z2260,Z2260⟩,⟨(R (R Z3314 u120 120) u127 127),Z6520,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4317 u22 22),Z7623,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5043 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5855,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3521,Z6731,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R (R Z6936 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1001,(R Z4600 u102 102),Z7834,Z1001⟩,⟨Z1848,(R Z5217 u22 22),Z1848,Z1848⟩,⟨(R Z2678 u124 124),(R (R Z6174 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z329,(R (R Z4034 u8 8) u120 120),(R (R Z7304 u16 16) u80 80),Z329⟩,⟨Z1206,(R (R Z4790 u8 8) u102 102),Z1206,Z1206⟩,⟨(R u106 Z2174 106),Z5377,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2990,Z6382,Z2990,Z2990⟩⟩,⟨⟨Z542,(R Z4194 u22 22),(R (R Z7471 u16 16) u80 80),Z542⟩,⟨(R u60 Z1431 60),Z4926,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2303 45),(R Z5577 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,Z6560,Z3351,Z3351⟩⟩,⟨⟨(R Z748 u16 16),(R Z4350 u22 22),(R Z7668 u88 88),(R Z748 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5075,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2511 113),Z5986,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z6766,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R (R (R Z6781 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R Z4361 u22 22),(R (R Z7681 u64 64) u88 88),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5083,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3829,(R (R (R Z6945 u16 16) u64 64) u80 80),Z161⟩,⟨Z1006,(R (R Z4607 u102 102) u120 120),(R Z7845 u64 64),Z1006⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨(R Z2705 u61 61),Z6190,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z334,(R Z4044 u8 8),(R Z7369 u64 64),Z334⟩,⟨(R Z1223 u22 22),(R (R Z4799 u8 8) u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u106 Z2179 106),Z5403,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6398 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z547,Z4203,(R (R Z7476 u16 16) u80 80),Z547⟩,⟨(R u91 Z1442 91),(R Z4933 u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2316 109),(R Z5608 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z6574,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z6802,(R u65 Z34 65)⟩,⟨Z907,(R Z4407 u120 120),(R Z7726 u64 64),Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2548,Z6034,Z2548,Z2548⟩⟩,⟨⟨Z181,Z3879,(R (R Z7077 u16 16) u80 80),Z181⟩,⟨(R Z1036 u88 88),Z4704,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5264 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u120 120),(R Z6246 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,Z4072,(R (R Z7414 u16 16) u80 80),Z406⟩,⟨Z1328,(R Z4824 u8 8),Z1328,Z1328⟩,⟨Z2211,(R (R Z5439 u22 22) u120 120),Z2211,Z2211⟩,⟨(R (R u60 Z3073 60) u64 64),Z6440,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z575,Z4247,(R Z7506 u88 88),Z575⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4964 u22 22),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2337 45),(R Z5713 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3434,Z6638,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z6838 u64 64),(R u65 Z66 65)⟩,⟨Z946,Z4463,(R Z7762 u64 64),Z946⟩,⟨(R Z1787 u39 39),Z5155,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6090,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3980 u8 8),Z7158,(R u65 Z226 65)⟩,⟨Z1139,(R Z4752 u8 8),Z1139,Z1139⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5308 u120 120),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2841,(R (R Z6310 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z483 u42 42),Z4123,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z483 u42 42)⟩,⟨(R u91 Z1389 91),(R Z4863 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2239,(R (R Z5479 u22 22) u102 102),Z2239,Z2239⟩,⟨Z3207,(R Z6484 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z607,Z4294,(R Z7587 u64 64),Z607⟩,⟨(R u93 Z1499 93),Z5006,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z5777,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z6678,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z6867,(R u1 Z103 1)⟩,⟨Z990,(R Z4556 u102 102),Z7820,Z990⟩,⟨Z1832,(R Z5199 u102 102),Z1832,Z1832⟩,⟨(R u60 Z2633 60),Z6144,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z290,(R Z4012 u8 8),(R Z7235 u88 88),Z290⟩,⟨Z1164,(R Z4774 u8 8),Z1164,Z1164⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5346,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4167,(R (R Z7451 u16 16) u80 80),(R u106 Z505 106)⟩,⟨(R u91 Z1410 91),Z4907,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u106 Z2270 106),(R Z5538 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3319,(R Z6532 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z693 u16 16),(R Z4327 u22 22),(R (R Z7642 u64 64) u88 88),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z5057,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 Z2475 104),Z5958,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3547,Z6744,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z6786 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4369,(R Z7696 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R Z5089 u22 22),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6008,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z3859,(R Z6975 u88 88),Z165⟩,⟨Z1011,Z4675,Z1011,Z1011⟩,⟨(R u104 Z1857 104),(R Z5231 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2731,Z6198,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z4054,(R (R Z7400 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R Z1278 u27 27),(R (R (R Z4804 u8 8) u22 22) u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2184 106),(R Z5418 u22 22),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u91 Z3045 91),Z6408,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R (R Z7480 u16 16) u80 80),(R u91 Z554 91)⟩,⟨Z1450,Z4942,Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z5615,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z6808,(R u1 Z38 1)⟩,⟨Z922,Z4426,(R Z7732 u64 64),Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5121,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6050,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z3883,(R Z7094 u64 64),Z186⟩,⟨(R Z1041 u88 88),(R Z4735 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z5272,Z1943,Z1943⟩,⟨(R (R Z2786 u102 102) u120 120),Z6270,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4084,(R (R Z7420 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1346,(R Z4832 u8 8),Z1346,Z1346⟩,⟨Z2220,(R Z5458 u22 22),Z2220,Z2220⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6452 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z585,Z4258,Z7532,Z585⟩,⟨(R u93 Z1487 93),(R Z4970 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z5721 u102 102) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3455,(R Z6650 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z6843,(R u65 Z70 65)⟩,⟨(R Z960 u27 27),(R Z4519 u102 102),Z7777,(R Z960 u27 27)⟩,⟨Z1800,(R Z5163 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2591 49),Z6106,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,(R Z3986 u8 8),(R Z7187 u64 64),Z244⟩,⟨(R Z1143 u88 88),(R Z4757 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2020 103),(R (R Z5318 u22 22) u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z491,Z4134,(R (R Z7438 u16 16) u80 80),Z491⟩,⟨(R u91 Z1393 91),(R (R Z4871 u8 8) u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2247,(R (R Z5499 u22 22) u120 120),Z2247,Z2247⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6496,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4300 u120 120),Z7598,(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5012 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R Z5802 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,Z6694,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z6874,(R u65 Z117 65)⟩,⟨Z994,Z4571,Z7824,Z994⟩,⟨(R Z1839 u40 40),Z5206,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u60 Z2648 60),Z6154,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4027 u8 8),Z7278,(R Z298 u102 102)⟩,⟨Z1193,(R (R Z4780 u8 8) u120 120),Z1193,Z1193⟩,⟨(R u106 Z2164 106),Z5363,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z2950 60),Z6358,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z517,Z4172,(R (R Z7456 u16 16) u80 80),Z517⟩,⟨Z1424,Z4916,Z1424,Z1424⟩,⟨Z2277,(R Z5547 u120 120),Z2277,Z2277⟩,⟨Z3325,Z6544,Z3325,Z3325⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4333 u22 22) u102 102),(R Z7647 u88 88),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5062,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2491 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3560,Z6750,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z6790 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4399,Z7713,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5096 u22 22),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6016,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3866,(R Z7021 u64 64),Z173⟩,⟨Z1019,Z4686,Z1019,Z1019⟩,⟨(R u104 Z1861 104),(R Z5238 u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2746,Z6212,Z2746,Z2746⟩⟩,⟨⟨(R u103 Z345 103),(R Z4061 u22 22),(R (R Z7405 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z4811 u8 8) u22 22),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u106 Z2188 106),(R Z5426 u22 22),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3056 60),Z6416,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4220 u102 102),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u91 Z558 91)⟩,⟨(R Z1465 u124 124),Z4950,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2324 109),(R Z5623 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3390,Z6590,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,Z6815,(R u1 Z42 1)⟩,⟨Z928,Z4446,Z7737,Z928⟩,⟨Z1735,(R Z5139 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6062,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,Z3923,(R (R Z7117 u64 64) u88 88),Z190⟩,⟨(R u93 Z1070 93),(R Z4740 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1948 u40 40),(R Z5280 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2792 63),(R (R Z6296 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z455,Z4100,(R (R (R Z7424 u16 16) u80 80) u88 88),Z455⟩,⟨Z1353,(R Z4849 u8 8),Z1353,Z1353⟩,⟨Z2225,(R (R Z5464 u22 22) u102 102),Z2225,Z2225⟩,⟨Z3158,(R Z6460 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z593,Z4273,Z7547,Z593⟩,⟨(R u93 Z1491 93),Z4977,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z5741,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3462,Z6660,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,Z6850,(R u1 Z89 1)⟩,⟨Z969,Z4535,Z7782,Z969⟩,⟨Z1815,(R Z5183 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z3994 u8 8),(R (R Z7195 u16 16) u80 80),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1147 u88 88),(R Z4763 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5325 u22 22),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z497,Z4146,(R (R Z7442 u16 16) u80 80),Z497⟩,⟨(R u91 Z1400 91),(R (R Z4890 u8 8) u120 120),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2251,Z5515,Z2251,Z2251⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6510,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4314 u22 22),(R Z7617 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5024 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5809 u102 102),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3510,Z6704,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z6880 u64 64),(R u65 Z127 65)⟩,⟨Z998,Z4583,(R Z7831 u64 64),Z998⟩,⟨(R u104 Z1845 104),(R Z5212 u22 22),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6170,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z317,(R Z4031 u8 8),(R (R Z7300 u16 16) u80 80),Z317⟩,⟨(R Z1198 u88 88),(R Z4786 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2171 106),(R Z5369 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2978 106),Z6368,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z536 u27 27),Z4183,(R (R Z7468 u16 16) u80 80),(R Z536 u27 27)⟩,⟨(R u60 Z1428 60),(R Z4922 u22 22),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2293 u124 124),(R Z5557 u102 102),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3335,Z6552,Z3335,Z3335⟩⟩,⟨⟨Z722,(R Z4347 u22 22),(R Z7654 u88 88),Z722⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5069 u120 120),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2508 113),Z5980,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z6760,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R Z6794 u88 88),(R u65 Z29 65)⟩,⟨Z903,Z4403,Z7720,Z903⟩,⟨Z1659,Z5102,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6024,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3875,(R (R Z7072 u16 16) u80 80),Z177⟩,⟨Z1029,(R Z4694 u120 120),Z1029,Z1029⟩,⟨Z1868,Z5258,Z1868,Z1868⟩,⟨(R Z2757 u22 22),(R Z6232 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u104 Z383 104),Z4065,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u104 Z383 104)⟩,⟨Z1321,(R (R Z4817 u8 8) u102 102),Z1321,Z1321⟩,⟨Z2199,(R Z5433 u22 22),Z2199,Z2199⟩,⟨(R u60 Z3066 60),Z6430,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,Z4235,(R Z7489 u88 88),Z568⟩,⟨(R u29 Z1473 29),(R (R Z4957 u22 22) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z5643 u120 120),Z2329,Z2329⟩,⟨Z3422,(R Z6600 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R Z6822 u88 88),(R u65 Z62 65)⟩,⟨Z933,Z4450,Z7750,Z933⟩,⟨(R u106 Z1758 106),Z5146,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2576 49),Z6078,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,(R Z3975 u8 8),(R Z7144 u64 64),Z194⟩,⟨(R u93 Z1083 93),(R Z4746 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5299 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2810 u39 39),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z470,(R Z4106 u120 120),(R (R (R Z7429 u16 16) u80 80) u88 88),Z470⟩,⟨Z1357,(R (R Z4855 u8 8) u120 120),Z1357,Z1357⟩,⟨Z2235,(R Z5471 u22 22),Z2235,Z2235⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6472 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z600,(R Z4279 u102 102),(R Z7563 u64 64),Z600⟩,⟨(R u93 Z1495 93),Z4985,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z5756 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,(R Z6670 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R Z6855 u64 64),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4547,(R Z7793 u64 64),(R u91 Z979 91)⟩,⟨Z1822,Z5194,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6132,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,(R Z4006 u8 8),(R (R (R Z7201 u16 16) u64 64) u80 80),Z281⟩,⟨Z1154,(R (R Z4769 u8 8) u22 22),Z1154,Z1154⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5336 u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u49 Z2902 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4152,(R (R Z7447 u16 16) u80 80),(R u106 Z501 106)⟩,⟨(R u91 Z1406 91),(R (R Z4899 u8 8) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u60 Z2261 60),Z5532,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6522,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4318 u22 22),(R Z7626 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5045,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5858 u120 120),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3536,Z6734,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3821,(R (R Z6937 u16 16) u80 80),Z139⟩,⟨Z1002,(R Z4601 u102 102),(R Z7836 u64 64),Z1002⟩,⟨(R u104 Z1849 104),(R (R Z5218 u22 22) u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6178,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4035 u8 8) u120 120),(R (R Z7305 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1208,(R Z4793 u8 8),Z1208,Z1208⟩,⟨(R u106 Z2175 106),(R Z5378 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2991 106),Z6384,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z543,(R Z4195 u22 22),(R (R Z7472 u16 16) u80 80),Z543⟩,⟨(R u60 Z1432 60),Z4927,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5579,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z6562,Z3352,Z3352⟩⟩,⟨⟨Z750,(R Z4351 u22 22),(R Z7669 u88 88),Z750⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5077,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2512 113),Z5988,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z6770,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z6782 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z776,(R Z4362 u22 22),(R (R Z7684 u64 64) u88 88),Z776⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5084 u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6002,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3830,(R Z6958 u64 64),(R Z162 u8 8)⟩,⟨Z1007,(R Z4614 u102 102),(R Z7847 u64 64),Z1007⟩,⟨Z1854,(R Z5226 u102 102),Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6192,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4050,(R Z7382 u64 64),(R u103 Z335 103)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4800 u8 8) u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u106 Z2180 106),Z5406,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6402 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u91 Z548 91),Z4204,(R (R Z7477 u16 16) u80 80),(R u91 Z548 91)⟩,⟨(R u91 Z1444 91),Z4935,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2317 109),Z5611,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z6576,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z6803,Z35⟩,⟨(R Z908 u22 22),(R Z4408 u120 120),(R Z7729 u64 64),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5111 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6038,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3880,(R (R Z7078 u16 16) u80 80),Z183⟩,⟨(R Z1037 u88 88),(R Z4714 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5266,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6254,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4078,(R (R Z7416 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1330,(R Z4827 u8 8),Z1330,Z1330⟩,⟨Z2212,(R Z5441 u22 22),Z2212,Z2212⟩,⟨(R (R u60 Z3074 60) u64 64),Z6444,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z579,Z4248,Z7518,Z579⟩,⟨(R u93 Z1484 93),Z4966,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z5715,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z6640,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z6839,(R u65 Z67 65)⟩,⟨(R Z957 u27 27),Z4464,(R Z7765 u64 64),(R Z957 u27 27)⟩,⟨(R Z1788 u39 39),(R Z5159 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6094,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3982 u8 8),(R Z7166 u64 64),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z4753 u8 8) u22 22),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5313 u22 22),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2844,(R (R Z6312 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z486,Z4126,(R (R Z7434 u16 16) u80 80),Z486⟩,⟨(R u91 Z1390 91),(R (R Z4864 u8 8) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2240,(R Z5494 u22 22),Z2240,Z2240⟩,⟨Z3208,(R Z6488 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z611,Z4295,Z7588,Z611⟩,⟨Z1500,Z5007,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5779 u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,Z6680,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R Z6868 u64 64),(R u1 Z104 1)⟩,⟨Z991,Z4567,Z7821,Z991⟩,⟨Z1833,Z5202,Z1833,Z1833⟩,⟨(R u60 Z2645 60),Z6146,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4015 u8 8) u102 102),Z7244,(R Z295 u102 102)⟩,⟨Z1167,(R (R Z4775 u8 8) u102 102),Z1167,Z1167⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5347,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2942,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z506,Z4168,(R (R (R Z7452 u16 16) u64 64) u80 80),Z506⟩,⟨(R u91 Z1411 91),Z4908,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u106 Z2272 106),Z5540,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3320,Z6534,Z3320,Z3320⟩⟩,⟨⟨(R Z694 u16 16),(R Z4329 u22 22),(R Z7643 u88 88),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5058 u22 22),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u104 Z2478 104),Z5960,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3550,Z6745,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z6787 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4370,Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1645,(R Z5091 u22 22),Z1645,Z1645⟩,⟨Z2522,Z6010,Z2522,Z2522⟩⟩,⟨⟨(R Z166 u8 8),Z3860,(R (R Z6981 u64 64) u88 88),(R Z166 u8 8)⟩,⟨Z1015,Z4676,Z1015,Z1015⟩,⟨Z1858,Z5233,Z1858,Z1858⟩,⟨Z2734,Z6200,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z4055,(R (R Z7401 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z4807 u8 8) u22 22),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u106 Z2185 106),(R Z5420 u22 22),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6410,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z555 91),Z4215,(R (R Z7481 u16 16) u80 80),(R u91 Z555 91)⟩,⟨Z1451,(R Z4943 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z5619 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,Z6584,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,Z6809,(R u1 Z39 1)⟩,⟨Z923,Z4428,Z7734,Z923⟩,⟨Z1712,Z5122,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6052,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z3884,Z7100,Z187⟩,⟨Z1042,(R (R Z4736 u8 8) u22 22),Z1042,Z1042⟩,⟨Z1944,(R Z5273 u120 120),Z1944,Z1944⟩,⟨Z2787,Z6278,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),(R Z4087 u102 102),(R (R Z7421 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1347,(R Z4833 u8 8),Z1347,Z1347⟩,⟨Z2221,(R Z5459 u22 22),Z2221,Z2221⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6454 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4261,Z7535,(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z4973,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z5723 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,Z6654,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z6844,(R u65 Z71 65)⟩,⟨(R Z962 u27 27),(R Z4520 u102 102),Z7778,(R Z962 u27 27)⟩,⟨(R u103 Z1808 103),Z5178,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,(R (R Z3989 u8 8) u22 22),(R (R (R Z7190 u16 16) u80 80) u88 88),Z247⟩,⟨(R Z1144 u88 88),(R Z4758 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5321 u22 22),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2862 u64 64),(R (R Z6321 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z4135,(R (R Z7439 u16 16) u80 80),(R u106 Z492 106)⟩,⟨(R u91 Z1394 91),(R (R (R Z4872 u8 8) u102 102) u120 120),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2248 60),(R Z5501 u22 22),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6498,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4306,(R Z7604 u64 64),Z615⟩,⟨(R u29 Z1506 29),Z5015,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5803 u102 102) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3503,Z6696,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z6875,(R u65 Z118 65)⟩,⟨Z995,Z4572,(R Z7826 u64 64),Z995⟩,⟨Z1842,(R Z5208 u22 22),Z1842,Z1842⟩,⟨Z2651,Z6156,Z2651,Z2651⟩⟩,⟨⟨(R Z299 u102 102),(R Z4028 u8 8),(R Z7282 u64 64),(R Z299 u102 102)⟩,⟨(R Z1195 u88 88),(R Z4782 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2165 106),(R Z5364 u102 102),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z2957 60),Z6362,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z519,(R Z4174 u120 120),(R (R Z7458 u16 16) u80 80),Z519⟩,⟨Z1425,(R Z4917 u120 120),Z1425,Z1425⟩,⟨(R u106 Z2279 106),Z5549,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3327,Z6546,Z3327,Z3327⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4334 u22 22) u102 102),(R Z7649 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5064 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z5974,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6751,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z6791 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4400,Z7715,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5097 u22 22),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6018,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3868,(R Z7033 u64 64),Z174⟩,⟨Z1023,Z4687,Z1023,Z1023⟩,⟨(R u104 Z1862 104),Z5242,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2748,Z6216,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z346 103),(R Z4062 u22 22),(R (R Z7406 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1307,(R Z4813 u8 8),Z1307,Z1307⟩,⟨Z2189,(R (R Z5427 u22 22) u120 120),Z2189,Z2189⟩,⟨(R u60 Z3060 60),Z6424,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z560,Z4231,(R (R Z7486 u16 16) u80 80),Z560⟩,⟨(R u29 Z1468 29),(R Z4952 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5638,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,Z6592,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z6817 u64 64),(R u1 Z43 1)⟩,⟨Z930,Z4447,(R Z7740 u64 64),Z930⟩,⟨(R Z1736 u42 42),Z5142,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2557 113),Z6066,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,Z3934,(R Z7127 u64 64),Z191⟩,⟨(R u93 Z1076 93),(R Z4741 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R (R Z5281 u102 102) u120 120),Z1949,Z1949⟩,⟨Z2794,(R (R Z6298 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z459,Z4101,(R (R (R Z7425 u16 16) u80 80) u88 88),Z459⟩,⟨Z1354,(R (R Z4850 u8 8) u102 102),Z1354,Z1354⟩,⟨Z2229,(R Z5467 u22 22),Z2229,Z2229⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6466 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4274,Z7552,Z594⟩,⟨(R u93 Z1492 93),Z4980,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z5743 u120 120),Z2382,Z2382⟩,⟨Z3463,Z6662,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,Z6851,(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z4536,(R Z7786 u64 64),(R u91 Z970 91)⟩,⟨Z1818,Z5185,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6122 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z3995 u8 8),(R (R Z7196 u16 16) u80 80),(R (R Z270 u8 8) u22 22)⟩,⟨Z1148,(R (R Z4764 u8 8) u120 120),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5330,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2893,(R (R Z6328 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z498 106),Z4147,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u106 Z498 106)⟩,⟨(R u91 Z1401 91),(R Z4892 u8 8),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u60 Z2252 60),Z5516,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6512,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4315 u22 22),Z7618,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5025 u102 102) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5812 u102 102) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3512,(R Z6708 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R Z6882 u64 64),(R u65 Z128 65)⟩,⟨Z999,Z4584,(R Z7832 u64 64),Z999⟩,⟨Z1846,(R (R Z5213 u22 22) u102 102),Z1846,Z1846⟩,⟨(R (R Z2676 u120 120) u124 124),Z6172,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4032 u8 8),(R (R Z7301 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1199 u88 88),(R Z4788 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2172 106),Z5371,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2979,Z6374,Z2979,Z2979⟩⟩,⟨⟨Z539,Z4184,(R (R Z7469 u16 16) u80 80),Z539⟩,⟨(R u60 Z1429 60),Z4923,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2297 45),Z5572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,Z6554,Z3337,Z3337⟩⟩,⟨⟨Z724,(R Z4348 u22 22),(R (R Z7659 u64 64) u88 88),Z724⟩,⟨(R u93 Z1581 93),Z5071,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R Z5982 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,(R Z6763 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z6797,(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z4404,Z7721,(R Z904 u22 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5104,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6026 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3876,(R (R Z7073 u16 16) u80 80),Z178⟩,⟨Z1030,(R Z4695 u120 120),Z1030,Z1030⟩,⟨Z1871,(R Z5259 u102 102),Z1871,Z1871⟩,⟨Z2769,Z6238,Z2769,Z2769⟩⟩,⟨⟨(R u104 Z386 104),Z4066,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u104 Z386 104)⟩,⟨Z1322,(R Z4820 u8 8),Z1322,Z1322⟩,⟨Z2205,(R (R Z5434 u22 22) u102 102),Z2205,Z2205⟩,⟨(R u60 Z3067 60),Z6434,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,(R Z4238 u120 120),Z7492,Z569⟩,⟨(R u29 Z1475 29),(R Z4960 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z5645,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3424,Z6630,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R Z6823 u88 88),(R u65 Z63 65)⟩,⟨Z934,Z4451,(R Z7753 u64 64),Z934⟩,⟨(R Z1761 u102 102),(R Z5148 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z6080,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3976 u8 8),Z7153,(R u1 Z195 1)⟩,⟨Z1091,(R (R Z4747 u8 8) u120 120),Z1091,Z1091⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5301,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2829 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z471,Z4114,(R (R (R Z7430 u16 16) u80 80) u88 88),Z471⟩,⟨Z1358,(R Z4857 u8 8),Z1358,Z1358⟩,⟨Z2236,(R (R Z5475 u22 22) u102 102),Z2236,Z2236⟩,⟨Z3195,(R Z6474 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z601,(R Z4280 u102 102),(R Z7571 u88 88),Z601⟩,⟨(R u93 Z1496 93),Z4986,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5757 u102 102) u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3489,(R Z6672 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,Z6863,(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z4548,(R Z7795 u64 64),(R u91 Z980 91)⟩,⟨Z1826,Z5195,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6134,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z284,(R Z4007 u8 8),Z7209,Z284⟩,⟨Z1155,(R Z4770 u8 8),Z1155,Z1155⟩,⟨Z2083,Z5341,Z2083,Z2083⟩,⟨(R u49 Z2907 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z502,(R Z4155 u102 102),(R (R Z7448 u16 16) u80 80),Z502⟩,⟨(R u91 Z1407 91),Z4904,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2262 60),(R Z5533 u102 102),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6524,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4319 u22 22),(R Z7629 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5047 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2466 104),(R Z5864 u120 120),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3540,Z6735,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3823,(R (R Z6939 u16 16) u80 80),Z141⟩,⟨Z1003,(R Z4602 u102 102),Z7840,Z1003⟩,⟨(R u104 Z1850 104),(R Z5220 u22 22),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6184,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z331,(R (R Z4036 u8 8) u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),Z331⟩,⟨Z1210,(R Z4794 u8 8),Z1210,Z1210⟩,⟨(R u106 Z2176 106),(R Z5385 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2994 u124 124),Z6386,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4196 u22 22),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u91 Z544 91)⟩,⟨(R u60 Z1433 60),(R Z4928 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),(R Z5599 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,Z6564,Z3353,Z3353⟩⟩,⟨⟨(R Z771 u80 80),(R Z4352 u22 22),(R Z7670 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5078,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z5990,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R Z6778 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36922 ok36922)
