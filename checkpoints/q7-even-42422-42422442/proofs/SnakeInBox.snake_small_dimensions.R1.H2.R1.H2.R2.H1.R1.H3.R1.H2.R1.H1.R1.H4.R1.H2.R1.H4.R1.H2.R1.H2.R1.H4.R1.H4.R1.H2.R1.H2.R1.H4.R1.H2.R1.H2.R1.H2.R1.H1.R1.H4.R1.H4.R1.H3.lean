import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s17563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130512367248523272) (lf 57349) (lf 57349)) (node (lf 16174817449) (lf 134148203872312) (lf 16174817449) (lf 16174817449)) (lf 6912794663) (lf 3211625)) (node (node (lf 1188959098322862084) (lf 891803996086911014) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 2105537) (lf 62129856913489) (lf 116561320198228)) (node (node (lf 954862087049461892) (lf 6125057697579801018376) (lf 954862087049461892) (lf 954862087049461892)) (lf 16309215443) (lf 1117028512710705334) (lf 954855490583167016)) (node (node (lf 127005875364007) (lf 7305658333195195957270) (lf 127005875364007) (lf 127005875364007)) (lf 2072797) (lf 3244303) (lf 1008906383632629804))) (node (node (node (lf 1597575) (lf 1062934733606715404) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 1153049061244076102) (lf 64325255864357) (lf 64325255864357)) (lf 13282160193960349040680) (lf 3187075)) (node (node (lf 3020038157) (lf 16844980280) (lf 3020038157) (lf 3020038157)) (lf 1613957) (lf 16443662547) (lf 131954281570416)) (node (node (lf 1220745) (lf 1153011673955860492) (lf 1220745) (lf 1220745)) (lf 1098999269653364884) (lf 140754200477940) (lf 12215238814)) (node (node (lf 57728185999369) (lf 747687703466000420) (lf 57728185999369) (lf 57728185999369)) (lf 942183) (lf 3162407) (lf 131954281660528))) (node (node (node (lf 13221568645) (lf 1130531059751780372) (lf 13221568645) (lf 13221568645)) (lf 100617327796375) (lf 1126030764565946538) (lf 1008913528579162128)) (node (node (lf 1187857) (lf 1130538759554515012) (lf 1187857) (lf 1187857)) (lf 13356277897) (lf 134706483601589) (lf 756691608480841744)) (node (node (lf 1581201) (lf 1107963581578215438) (lf 1581201) (lf 1581201)) (lf 1108003719927611542) (lf 9445872513900345000124) (lf 116561118740564)) (node (node (lf 59926403915789) (lf 1107975676206120996) (lf 59926403915789) (lf 59926403915789)) (lf 1990819) (lf 3342661) (lf 123158188703840))) (node (node (node (lf 4764917767) (lf 1130494776941264932) (lf 4764917767) (lf 4764917767)) (lf 1466539) (lf 16980484325) (lf 774711505823563816)) (node (node (lf 1543675923) (lf 1130537662458789992) (lf 1543675923) (lf 1543675923)) (lf 16040845511) (lf 9298276040562678857908) (lf 9150359758868735950864)) (node (node (lf 125905692598437) (lf 140747420925972) (lf 125905692598437) (lf 125905692598437)) (lf 2056415) (lf 1157563659344150720) (lf 1135030262003892320)) (node (node (lf 96218744414351) (lf 1098969576328790054) (lf 96218744414351) (lf 96218744414351)) (lf 15638241445) (lf 3342681) (lf 1080987068757049440)))) (node (node (node (node (lf 286727) (lf 1062934733338279944) (lf 286727) (lf 286727)) (node (lf 1080959579624636560) (lf 1099008059235991608) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 15638257831) (lf 3162479)) (node (node (lf 1188972292932182020) (lf 1044926383417786406) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 614467) (lf 141303419363561) (lf 138551552753788)) (node (node (lf 14429642899) (lf 1153011673687425032) (lf 14429642899) (lf 14429642899)) (lf 1744981) (lf 66528440393785) (lf 1134999475678314536)) (node (node (lf 8486322021408760414342) (lf 82468741251094) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1843423) (lf 3277077) (lf 1008911881190768684))) (node (node (node (lf 1335443) (lf 140754333827084) (lf 1335443) (lf 1335443)) (node (lf 134702322573477) (lf 1099005860212703312) (lf 134702322573477) (lf 134702322573477)) (lf 16175145191) (lf 3506557)) (node (node (lf 11610988677) (lf 138004547862584) (lf 11610988677) (lf 11610988677)) (lf 1468220762288046086) (lf 9224480056519836713138) (lf 963886879429279828)) (node (node (lf 1269899) (lf 9076861010750892507148) (lf 1269899) (lf 1269899)) (lf 7986667591) (lf 2072827) (lf 123156980547680)) (node (node (lf 15637749927) (lf 90165322645540) (lf 15637749927) (lf 15637749927)) (lf 1892581) (lf 3309863) (lf 1080980470479323220))) (node (node (node (lf 11074183301) (lf 738675561106538518) (lf 11074183301) (lf 11074183301)) (lf 135252212596902) (lf 139104396091627) (lf 12215107651)) (node (node (lf 44531361882121) (lf 1062958374113345606) (lf 44531361882121) (lf 44531361882121)) (lf 13289160840) (lf 136905641205973) (lf 100066162507792)) (node (node (lf 303139) (lf 6124994653782087483412) (lf 303139) (lf 303139)) (lf 8120967255) (lf 210014640652382) (lf 136352328040568)) (node (node (lf 11611185293) (lf 9076861023945032040484) (lf 11611185293) (lf 11611185293)) (lf 7852597349) (lf 3260743) (lf 1080987068085960800))) (node (node (node (lf 11208302727) (lf 891802896575283236) (lf 11208302727) (lf 11208302727)) (lf 2056363) (lf 9298240007368016167084) (lf 100066833752104)) (node (node (lf 14161207443) (lf 1130534364192292972) (lf 14161207443) (lf 14161207443)) (lf 15973728454) (lf 7986896983) (lf 1080963975791640592)) (node (node (lf 125906229502117) (lf 1044916484390387732) (lf 125906229502117) (lf 125906229502117)) (lf 1126021967398977690) (lf 3219847) (lf 954858789789138984)) (node (node (lf 12953444525) (lf 9003056034351061729318) (lf 12953444525) (lf 12953444525)) (lf 16443547813) (lf 3490139) (lf 8855446079352376918102)))) (node (node (node (node (lf 1106053) (lf 140747891343368) (lf 1106053) (lf 1106053)) (node (lf 12282405043) (lf 140753863868472) (lf 12282405043) (lf 12282405043)) (lf 16577781959) (lf 3178869)) (node (node (lf 1384585) (lf 1130534359494672422) (lf 1384585) (lf 1384585)) (lf 1728707) (lf 16175177961) (lf 12886392899)) (node (node (lf 12282159239) (lf 1153012773199069192) (lf 12282159239) (lf 12282159239)) (lf 102762974726246480931749908) (lf 8121131113) (lf 105564660285484)) (node (node (lf 22542605918217) (lf 8560181045397803286550) (lf 22542605918217) (lf 22542605918217)) (lf 1843297) (lf 3277079) (lf 9150666019036560490540))) (node (node (node (lf 1409359877) (lf 140747891392526) (lf 1409359877) (lf 1409359877)) (node (lf 134702859460757) (lf 9076861061328427384936) (lf 134702859460757) (lf 134702859460757)) (lf 136904835899561) (lf 89620802043920)) (node (node (lf 148435076464646) (lf 138005219033144) (lf 148435076464646) (lf 148435076464646)) (lf 1761479) (lf 66528305913909) (lf 1080980471888609364)) (node (node (lf 10671546511) (lf 738668409583337486) (lf 10671546511) (lf 10671546511)) (lf 103367511432038389123694614) (lf 208915598835804) (lf 105565197156404)) (node (node (lf 1044928033423917192) (lf 891802891542118436) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1876131) (lf 3277113) (lf 1080987067549089888))) (node (node (node (lf 1006706695) (lf 137998776074262) (lf 1006706695) (lf 1006706695)) (lf 171527639564328) (lf 139104127639725) (lf 116558836432963)) (node (node (lf 79724190736521) (lf 1130538759688732742) (lf 79724190736521) (lf 79724190736521)) (lf 15906611397) (lf 139104664461493) (lf 1008893187614048272)) (node (node (lf 1400995) (lf 738671708118220820) (lf 1400995) (lf 1400995)) (lf 189124053827670) (lf 141304224686305) (lf 1080980469405581396)) (node (node (lf 15906218125) (lf 1062940778772758566) (lf 15906218125) (lf 15906218125)) (lf 7315693637) (lf 3178833) (lf 963886881375436884))) (node (node (node (lf 13355835527) (lf 1044925283906158628) (lf 13355835527) (lf 13355835527)) (lf 12953559213) (lf 16175194347) (lf 95669055676460)) (node (node (lf 10182981059645083369476) (lf 1130538762373087342) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 130856783495310) (lf 136905775440087) (lf 1116998270368808976)) (node (node (lf 8412526037914533249156) (lf 9003056024455457079316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8389369941) (lf 3482023) (lf 1008906383364194344)) (node (node (lf 11745435793) (lf 140750642249784) (lf 11745435793) (lf 11745435793)) (lf 7986815079) (lf 3473761) (lf 1130485978969063432)))) (node (node (node (node (lf 1597573) (lf 137998104985612) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 1044943972181082182) (lf 16308953267) (lf 16308953267)) (lf 1908841) (lf 3277175)) (node (node (lf 11476770955) (lf 107762541953080) (lf 11476770955) (lf 11476770955)) (lf 1459221259480481796) (lf 1990771) (lf 116561118781524)) (node (node (lf 118209782210711) (lf 9076861008551869251592) (lf 118209782210711) (lf 118209782210711)) (lf 121510330671253) (lf 141303956300021) (lf 1080958479173025836)) (node (node (lf 57727112241161) (lf 9003056025554968707094) (lf 57727112241161) (lf 57727112241161)) (lf 843877) (lf 3490077) (lf 136351657083000))) (node (node (node (lf 2483200005) (lf 85222083723284) (lf 2483200005) (lf 2483200005)) (node (lf 1098981675319574676) (lf 9076897092324469669996) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 9150666052579048063144) (lf 954842291477438480)) (node (node (lf 10671480967) (lf 138001863278660) (lf 10671480967) (lf 10671480967)) (lf 14430036103) (lf 136905641320661) (lf 1117010368419266646)) (node (node (lf 1581215) (lf 882783597659455502) (lf 1581215) (lf 1581215)) (lf 135804116066455) (lf 141304224653501) (lf 1116991674238566452)) (node (node (lf 11745452171) (lf 1044925280483409956) (lf 11745452171) (lf 11745452171)) (lf 1990891) (lf 3178821) (lf 9150539922645040398388))) (node (node (node (lf 1543626759) (lf 1130531059885998102) (lf 1543626759) (lf 1543626759)) (lf 1405189058262892584) (lf 132507057823917) (lf 136350046027843)) (node (node (lf 1187983) (lf 138004547862608) (lf 1187983) (lf 1187983)) (lf 14765555852) (lf 9298276040563618513076) (lf 783718703803203600)) (node (node (lf 88255274378863047984037892) (lf 8560036929110215540756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1810643) (lf 141303956250817) (lf 1117010365936238678)) (node (node (lf 11745452175) (lf 8560181054193896308774) (lf 11745452175) (lf 11745452175)) (lf 6778560549) (lf 3178841) (lf 1008923977160851542))) (node (node (node (lf 1122313) (lf 91269867438118) (lf 1122313) (lf 1122313)) (lf 16980091053) (lf 16040911023) (lf 107214464729140)) (node (node (lf 12147925125) (lf 1152998479547695112) (lf 12147925125) (lf 12147925125)) (lf 1728595) (lf 1117028513516142806) (lf 9150593946049359642640)) (node (node (lf 10847144904496058220550) (lf 8560027923010472411158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1843421) (lf 3293449) (lf 9298275998224501112872)) (node (node (lf 12953428137) (lf 1098987168514752568) (lf 12953428137) (lf 12953428137)) (lf 7449927751) (lf 3162467) (lf 85221278416904))))) (node (node (node (node (node (lf 90117) (lf 85221278613512) (lf 90117) (lf 90117)) (node (lf 16174620817) (lf 135247849717816) (lf 16174620817) (lf 16174620817)) (lf 16040927463) (lf 3260777)) (node (node (lf 9740061023700435124228) (lf 1130512369261789222) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1597507) (lf 62129722695761) (lf 131953073610864)) (node (node (lf 1237015) (lf 738665109437841416) (lf 1237015) (lf 1237015)) (lf 14430134419) (lf 1112522164304265398) (lf 1008898686111711272)) (node (node (lf 6715398561535624495238) (lf 747680006884605974) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6510338135) (lf 3408145) (lf 1116992774689718316))) (node (node (node (lf 1204363) (lf 1130533258238197772) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 9076861042636729712710) (lf 64325255864341) (lf 64325255864341)) (lf 13282196222757368004648) (lf 3219847)) (node (node (lf 9887652990688889487364) (lf 127553751547960) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 15369674949) (lf 16443662515) (lf 136352328081528)) (node (node (lf 10067542152) (lf 1153012773467504652) (lf 10067542152) (lf 10067542152)) (lf 1098995421161226388) (lf 136905708437736) (lf 12886327454)) (node (node (lf 11342766245) (lf 8560036937906308562980) (lf 11342766245) (lf 11342766245)) (lf 843843) (lf 3211559) (lf 136352328171640))) (node (node (node (lf 10000375941) (lf 1130538756333289492) (lf 10000375941) (lf 10000375941)) (lf 135801968418983) (lf 1941613) (lf 1134996725959720976)) (node (node (lf 9346855575561) (lf 108862053679174) (lf 9346855575561) (lf 9346855575561)) (lf 15637995657) (lf 139104933028069) (lf 774706006990356496)) (node (node (lf 1843345) (lf 1153049057485979662) (lf 1843345) (lf 1843345)) (lf 1108007568553853078) (lf 9445872513899808129212) (lf 117660630368342)) (node (node (lf 11611234469) (lf 140748494864420) (lf 11611234469) (lf 11611234469)) (lf 8929278100447367282850) (lf 3162439) (lf 131954281726064))) (node (node (node (lf 4765048839) (lf 90170355810340) (lf 4765048839) (lf 4765048839)) (lf 1466523) (lf 139104127590573) (lf 95668787241000)) (node (node (lf 10134659219) (lf 1130538761970434152) (lf 10134659219) (lf 10134659219)) (lf 14966907023) (lf 2023543) (lf 105564794388496)) (node (node (lf 99517145063557) (lf 891794095449096212) (lf 99517145063557) (lf 99517145063557)) (lf 1826971) (lf 1157563658807279808) (lf 1117024659587399792)) (node (node (lf 131403384938639) (lf 1107976775717748774) (lf 131403384938639) (lf 131403384938639)) (lf 15906676933) (lf 3359067) (lf 1135030264285593696)))) (node (node (node (node (lf 548871) (lf 1130533257969762312) (lf 548871) (lf 548871)) (node (lf 1080969475363537040) (lf 1108015258624950328) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 16577847527) (lf 3285391)) (node (node (lf 1122439) (lf 1130531060959739942) (lf 1122439) (lf 1122439)) (lf 680003) (lf 16175194345) (lf 105565197197364)) (node (node (lf 10671546503) (lf 747672308692598792) (lf 10671546503) (lf 10671546503)) (lf 7852433477) (lf 8121147497) (lf 95669055635500)) (node (node (lf 8486322024707295297670) (lf 1044917583901818902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827031) (lf 3293461) (lf 8265105209906579554348))) (node (node (node (lf 7158066364012550996100) (lf 85221681266702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 1108013059601662032) (lf 134702322573461) (lf 134702322573461)) (lf 16712016103) (lf 3539325)) (node (node (lf 774698310208405636) (lf 130852286480440) (lf 774698310208405636) (lf 774698310208405636)) (lf 1468229558381068294) (lf 2007157) (lf 963886881576763476)) (node (node (lf 156136825323532) (lf 1153055654421626892) (lf 156136825323532) (lf 156136825323532)) (lf 5839052823) (lf 2056435) (lf 131953073569904)) (node (node (lf 11342749833) (lf 1044925280483213348) (lf 11342749833) (lf 11342749833)) (lf 1925349) (lf 3326247) (lf 1117009267498352724))) (node (node (node (lf 13221666949) (lf 747682760361295894) (lf 13221666949) (lf 13221666949)) (lf 135252212596886) (lf 16175177963) (lf 12886237342)) (node (node (lf 1224988445433233416) (lf 1130533262130511942) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 15570878600) (lf 136905641205941) (lf 105563720646672)) (node (node (lf 319523) (lf 9002686729286012026900) (lf 319523) (lf 319523)) (lf 8120967253) (lf 141304224751857) (lf 138551351296124)) (node (node (lf 15906218149) (lf 891803990382542886) (lf 15906218149) (lf 15906218149)) (lf 7047258181) (lf 3293511) (lf 1135030263614505056))) (node (node (node (lf 13355786375) (lf 1130512369127571492) (lf 13355786375) (lf 13355786375)) (lf 2056347) (lf 1957999) (lf 105564391890984)) (node (node (lf 7748434236364146507923) (lf 1108015261108060268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14899789966) (lf 13798705064518622167126) (lf 954868683783176208)) (node (node (lf 6641602578041397330052) (lf 1062930883168305172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6510321749) (lf 3260675) (lf 7822230227550390878248)) (node (node (lf 11745468561) (lf 1153049059096592422) (lf 11745468561) (lf 11745468561)) (lf 15369543845) (lf 3539291) (lf 698134917183275016)))) (node (node (node (node (lf 1138821) (lf 140754333794312) (lf 1138821) (lf 1138821)) (node (lf 12148170899) (lf 140753998102584) (lf 12148170899) (lf 12148170899)) (lf 16577781927) (lf 3195253)) (node (node (lf 1138699) (lf 1130537658029604902) (lf 1138699) (lf 1138699)) (lf 1613893) (lf 17248952557) (lf 117659959320662)) (node (node (lf 14429642887) (lf 1044909887320424456) (lf 14429642887) (lf 14429642887)) (lf 134704470319301) (lf 66528306077753) (lf 954857689606422572)) (node (node (lf 57727112241189) (lf 8707754997987748134934) (lf 57727112241189) (lf 57727112241189)) (lf 1585320401457348688) (lf 3326231) (lf 105565197287476))) (node (node (node (lf 2483101701) (lf 738675560972320788) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 1153052362060709992) (lf 134702322458773) (lf 134702322458773)) (lf 16712081641) (lf 756694357259911184)) (node (node (lf 11745239183) (lf 17181139000) (lf 11745239183) (lf 11745239183)) (lf 1892551) (lf 68727329169461) (lf 1117009268907638868)) (node (node (lf 14966579351) (lf 747675608838094862) (lf 14966579351) (lf 14966579351)) (lf 135804116164807) (lf 208915598770268) (lf 954862087652933684)) (node (node (lf 11745468587) (lf 8560181053094384680996) (lf 11745468587) (lf 11745468587)) (lf 1990887) (lf 3309881) (lf 1135043457217167480))) (node (node (node (lf 1543577607) (lf 1130511268676403222) (lf 1543577607) (lf 1543577607)) (lf 171531867463732) (lf 15906726061) (lf 117658348077123)) (node (node (lf 9731956877) (lf 140754334302278) (lf 9731956877) (lf 9731956877)) (lf 14832672909) (lf 139104664330421) (lf 1080950781652107280)) (node (node (lf 1466531) (lf 8560027921910960783380) (lf 1466531) (lf 1466531)) (lf 189124053827668) (lf 141304224686273) (lf 1117009266424610900)) (node (node (lf 130303739076749) (lf 140748628885542) (lf 130303739076749) (lf 130303739076749)) (lf 7315693605) (lf 3244369) (lf 1008922877649223764))) (node (node (node (lf 11208417415) (lf 1062939682415673380) (lf 11208417415) (lf 11208417415)) (lf 16980123837) (lf 16175194343) (lf 105564660326444)) (node (node (lf 12147925139) (lf 1130538762775740532) (lf 12147925139) (lf 12147925139)) (lf 62128917192721) (lf 136905775440055) (lf 1135012668878323728)) (node (node (lf 8412526040113556504708) (lf 9076861015148939018260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 761941) (lf 3514795) (lf 1008911880922333224)) (node (node (lf 16174669993) (lf 108857020432440) (lf 16174669993) (lf 16174669993)) (lf 7047274567) (lf 3490145) (lf 738675560167014408)))) (node (node (node (node (lf 1138823) (lf 85221547048972) (lf 1138823) (lf 1138823)) (node (lf 16308920467) (lf 1071965570347958342) (lf 16308920467) (lf 16308920467)) (lf 66528037642281) (lf 3309943)) (node (node (lf 11476787339) (lf 138001863180344) (lf 11476787339) (lf 11476787339)) (lf 11953940565910645915652) (lf 7986913395) (lf 123158188548192)) (node (node (lf 7896026205551422750854) (lf 1153055654153191432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 134704470204565) (lf 136905775554793) (lf 1116987276192055340)) (node (node (lf 31338833158153) (lf 9076861016248450646038) (lf 31338833158153) (lf 31338833158153)) (lf 942181) (lf 3522845) (lf 116561118871636))) (node (node (node (lf 4630683653) (lf 137998641856532) (lf 4630683653) (lf 4630683653)) (node (lf 1098977826827436180) (lf 1153056760375722092) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7449976939) (lf 954870333050617872)) (node (node (lf 11745222791) (lf 1044942876092203076) (lf 11745222791) (lf 11745222791)) (lf 15503909063) (lf 136905641320629) (lf 1135030264486920288)) (node (node (lf 1843359) (lf 891790796914212878) (lf 1843359) (lf 1843359)) (lf 1108007568553951430) (lf 141304224522429) (lf 1135006072748081204)) (node (node (lf 15772016811) (lf 1062939679261327396) (lf 15772016811) (lf 15772016811)) (lf 1925315) (lf 3195205) (lf 9298276004821570879540))) (node (node (node (lf 2617368583) (lf 1062934734277804054) (lf 2617368583) (lf 2617368583)) (lf 1548467) (lf 16980517101) (lf 136352529367160)) (node (node (lf 9731940489) (lf 1062977065811017832) (lf 9731940489) (lf 9731940489)) (lf 15839297676) (lf 9298276040563618382004) (lf 7822176171160722800656)) (node (node (lf 88255274414891845003001860) (lf 9002758786880050085908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 2056413) (lf 141303956119745) (lf 1135024764445753430)) (node (node (lf 11745419407) (lf 1044926379995037734) (lf 11745419407) (lf 11745419407)) (lf 15906709733) (lf 3211609) (lf 1080981571198910550))) (node (node (node (lf 22541129293831) (lf 137999849816102) (lf 22541129293831) (lf 22541129293831)) (lf 1135012671898681516) (lf 1080995317913796782) (lf 12215238819)) (node (node (lf 14295408773) (lf 1153002877594271752) (lf 14295408773) (lf 14295408773)) (lf 14430150867) (lf 1117028513516142774) (lf 9298167898639304491024)) (node (node (lf 1324114368157466630) (lf 8707601875600417259542) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 16980386013) (lf 3326217) (lf 105564794617900)) (node (node (lf 11611218065) (lf 140750776483896) (lf 11611218065) (lf 11611218065)) (lf 7449927719) (lf 3195235) (lf 137997836550152))))) (node (node (node (node (node (lf 155653) (lf 1044920334828765192) (lf 155653) (lf 155653)) (node (lf 16174817425) (lf 17180524600) (lf 16174817425) (lf 16174817425)) (lf 16577798375) (lf 3309929)) (node (node (lf 1188972292462395396) (lf 91269867634726) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 565315) (lf 1657386792527921232) (lf 131954482987120)) (node (node (lf 1252047976952643590) (lf 738665111048454152) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 16309182611) (lf 2039929) (lf 1080956280149770280)) (node (node (lf 8486322024707362447522) (lf 8560036930209727168534) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 794719) (lf 3522833) (lf 954868685662224428))) (node (node (node (lf 1335435) (lf 1130538755796418572) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 1062977062656868432) (lf 64324987297813) (lf 64324987297813)) (lf 13282196226605860044840) (lf 3391869)) (node (node (lf 11610988683) (lf 138004279394360) (lf 11610988683) (lf 11610988683)) (lf 14295801989) (lf 16577880275) (lf 138551351337084)) (node (node (lf 1302683) (lf 140746884055052) (lf 1302683) (lf 1302683)) (lf 1098999269653250196) (lf 140754200477928) (lf 116559910781012)) (node (node (lf 92919941079177) (lf 1153012775078117412) (lf 92919941079177) (lf 92919941079177)) (lf 942187) (lf 3227943) (lf 138551351427196))) (node (node (node (lf 11074117765) (lf 140747891441684) (lf 11074117765) (lf 11074117765)) (lf 135801968320663) (lf 68726792478765) (lf 1134986279256612880)) (node (node (lf 44531361898509) (lf 138001997496390) (lf 44531361898509) (lf 44531361898509)) (lf 15637979273) (lf 139104933028053) (lf 95668115996688)) (node (node (lf 1843393) (lf 9076861011850404134926) (lf 1843393) (lf 1843393)) (lf 6510272597) (lf 9335178535360133824700) (lf 123158188507232)) (node (node (lf 11611234445) (lf 9003056033251550101540) (lf 11611234445) (lf 11611234445)) (lf 1876069) (lf 3211591) (lf 138551351492732))) (node (node (node (lf 9597689991) (lf 137999715598372) (lf 9597689991) (lf 9597689991)) (lf 2056371) (lf 15906676909) (lf 107214062026792)) (node (node (lf 14161191059) (lf 140754334580840) (lf 14161191059) (lf 14161191059)) (lf 16040648847) (lf 8121147507) (lf 7822230214356251344912)) (node (node (lf 125906229469349) (lf 8560181044298291658772) (lf 125906229469349) (lf 125906229469349)) (lf 2056403) (lf 1157561459784024256) (lf 1135039058096914544)) (node (node (lf 1071952929991475342) (lf 140748629082150) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15906676901) (lf 3391835) (lf 1117024661869101168)))) (node (node (node (node (lf 155659) (lf 1130534357481406472) (lf 155659) (lf 155659)) (node (lf 1080969475363504272) (lf 140753326932024) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 16040911047) (lf 3309935)) (node (node (lf 1122437) (lf 1062940781927301158) (lf 1122437) (lf 1122437)) (lf 1614019) (lf 17248952559) (lf 954870335466537012)) (node (node (lf 12282224791) (lf 7305658325498614562824) (lf 12282224791) (lf 12282224791)) (lf 5704818709) (lf 66528440295481) (lf 810742501530304556)) (node (node (lf 1384489) (lf 140747555143702) (lf 1384489) (lf 1384489)) (lf 14967038111) (lf 3162391) (lf 8855446056262632734764))) (node (node (node (lf 1089541) (lf 137998239399950) (lf 1089541) (lf 1089541)) (node (lf 103915996881045) (lf 1108015258624950352) (lf 103915996881045) (lf 103915996881045)) (lf 16175145189) (lf 3383707)) (node (node (lf 1171471) (lf 138004682096696) (lf 1171471) (lf 1171471)) (lf 12027736550504384708614) (lf 68727597867093) (lf 1008922877850550356)) (node (node (lf 19059671060) (lf 666610815545278478) (lf 19059671060) (lf 19059671060)) (lf 7986667543) (lf 2056427) (lf 136351120081016)) (node (node (lf 15637749925) (lf 140748494667812) (lf 15637749925) (lf 15637749925)) (lf 1990885) (lf 3178809) (lf 1117010367009980502))) (node (node (node (lf 13221798021) (lf 1130494776001740822) (lf 13221798021) (lf 13221798021)) (lf 135252212498582) (lf 132507057873069) (lf 12886196291)) (node (node (lf 1225023080250851340) (lf 1130534361642156102) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 15570862216) (lf 136905641074869) (lf 954849992085504016)) (node (node (lf 1351843) (lf 6125057704176870785044) (lf 1351843) (lf 1351843)) (lf 189122443133012) (lf 141304224751841) (lf 963886879093735508)) (node (node (lf 12684992653) (lf 91264834273318) (lf 12684992653) (lf 12684992653)) (lf 7047258149) (lf 3342663) (lf 1117024661198012528))) (node (node (node (lf 10134610055) (lf 90170356006948) (lf 10134610055) (lf 10134610055)) (lf 1126003272882405530) (lf 7584211051) (lf 1080956280485314600)) (node (node (lf 1220629) (lf 1130538762238869612) (lf 1220629) (lf 1220629)) (lf 15973531790) (lf 136905775538391) (lf 963875883037933584)) (node (node (lf 8412526040113757855906) (lf 1071938082557263892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8389402717) (lf 3285391) (lf 9150395800859894513704)) (node (node (lf 16174669997) (lf 9076861025044543668262) (lf 16174669997) (lf 16174669997)) (lf 1892455) (lf 3318163) (lf 698136016694919176)))) (node (node (node (node (lf 1204357) (lf 698136016963354636) (lf 1204357) (lf 1204357)) (node (lf 16308936883) (lf 1153049061109858372) (lf 16308936883) (lf 16308936883)) (lf 15503777959) (lf 3277173)) (node (node (lf 1006739467) (lf 1130538757541249062) (lf 1006739467) (lf 1006739467)) (lf 1459221260487139394) (lf 17248952553) (lf 117660831891542)) (node (node (lf 14429905047) (lf 140746615619592) (lf 14429905047) (lf 14429905047)) (lf 117112149942421) (lf 8121131065) (lf 963864888861179948)) (node (node (lf 31338833174537) (lf 1044917583902015510) (lf 31338833174537) (lf 31338833174537)) (lf 17248821469) (lf 3375389) (lf 12886393006))) (node (node (node (lf 4630585349) (lf 747682760227078164) (lf 4630585349) (lf 4630585349)) (node (lf 846776247694688404) (lf 1153056760107286632) (lf 846776247694688404) (lf 846776247694688404)) (lf 16175145129) (lf 95668451541008)) (node (node (lf 10671480971) (lf 17181925432) (lf 10671480971) (lf 10671480971)) (lf 1630343) (lf 112434528969722038816768052) (lf 1135023667417153620)) (node (node (lf 999886538786652302) (lf 78070694739982) (lf 999886538786652302) (lf 999886538786652302)) (lf 135804116164759) (lf 1711436585663037532) (lf 1008905283181477940)) (node (node (lf 11611234443) (lf 9002902910864219226148) (lf 11611234443) (lf 11611234443)) (lf 1892547) (lf 3350935) (lf 963875885453852724))) (node (node (node (lf 2617319431) (lf 1130512368188047382) (lf 2617319431) (lf 2617319431)) (lf 1405189058262892584) (lf 139104396091621) (lf 123155906297923)) (node (node (lf 9731956877) (lf 138004279394384) (lf 9731956877) (lf 9731956877)) (lf 15906414733) (lf 134705544077493) (lf 1116979578671136784)) (node (node (lf 29140078370853) (lf 7305658332095684329492) (lf 29140078370853) (lf 29140078370853)) (lf 1558297154291384394) (lf 141304224555201) (lf 1135023664934125652)) (node (node (lf 8707709974640019669132) (lf 882796791798988838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7852564549) (lf 3539285) (lf 1080980471687282772))) (node (node (node (lf 13355901063) (lf 140748495478820) (lf 13355901063) (lf 13355901063)) (lf 12685058221) (lf 16175194287) (lf 1008900885470511148)) (node (node (lf 14295408787) (lf 140753998405750) (lf 14295408787) (lf 14295408787)) (lf 184725470445649) (lf 136905775308983) (lf 9150539902853831098384)) (node (node (lf 1324080283297005574) (lf 6125057705276382412822) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 1024093) (lf 3178761) (lf 9150539916047970631720)) (node (node (lf 12953444497) (lf 1044943972181000248) (lf 12953444497) (lf 12953444497)) (lf 7047274535) (lf 3514795) (lf 747682759421771784)))) (node (node (node (node (lf 1204359) (lf 1044920335097200652) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 1107994367903793222) (lf 1482805) (lf 1482805)) (lf 13282196226605860044900) (lf 3342711)) (node (node (lf 765696608578928779) (lf 108862053597240) (lf 765696608578928779) (lf 765696608578928779)) (lf 1745093) (lf 7852679251) (lf 123158187999299)) (node (node (lf 1237141) (lf 1153002877862707212) (lf 1237141) (lf 1237141)) (lf 1098999269653364932) (lf 141303956300009) (lf 1135001674701570092)) (node (node (lf 57728185999397) (lf 747687701855387684) (lf 57728185999397) (lf 57728185999397)) (lf 827459) (lf 3195173) (lf 117660630499414))) (node (node (node (lf 9463472261) (lf 137998642053140) (lf 9463472261) (lf 9463472261)) (lf 9002857884217955877012) (lf 16040960235) (lf 963877532305375248)) (node (node (lf 11745353871) (lf 1130531062973005892) (lf 11745353871) (lf 11745353871)) (lf 14430036103) (lf 139104664576213) (lf 1135039055815114819)) (node (node (lf 12953313425) (lf 1044913185855504398) (lf 12953313425) (lf 12953313425)) (lf 999917328870719638) (lf 9445872513900345131228) (lf 123157517418592)) (node (node (lf 15771984011) (lf 1071946878650286116) (lf 15771984011) (lf 15771984011)) (lf 1925283) (lf 3260741) (lf 116561118937172))) (node (node (node (lf 4764852231) (lf 1130538756467507222) (lf 4764852231) (lf 4764852231)) (lf 1548459) (lf 139104396091565) (lf 138549069316163)) (node (node (lf 1187981) (lf 1130533264412213352) (lf 1187981) (lf 1187981)) (lf 15839494284) (lf 9150688575524852891828) (lf 9150341744470226436112)) (node (node (lf 88255274414894044026257412) (lf 891794094777892884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1810587) (lf 1157563659344281824) (lf 1080987066475348064)) (node (node (lf 16040452263) (lf 1062940778772955174) (lf 16040452263) (lf 16040452263)) (lf 16443580645) (lf 3277145) (lf 1117010368217940054))) (node (node (node (lf 22541129293829) (lf 882796796832153638) (lf 22541129293829) (lf 22541129293829)) (lf 1581245) (lf 1974385) (lf 12886327459)) (node (node (lf 14295670933) (lf 6124994647185017716744) (lf 14295670933) (lf 14295670933)) (lf 16309199059) (lf 1117028513516011702) (lf 9298275985030361579536)) (node (node (lf 100617059377319) (lf 9002749780780306956310) (lf 100617059377319) (lf 100617059377319)) (lf 1810645) (lf 3326221) (lf 8264952087519248678956)) (node (node (lf 16174653609) (lf 127550328799288) (lf 16174653609) (lf 16174653609)) (lf 7986798663) (lf 3342691) (lf 882790748243132424))))) (node (node (node (node (node (lf 155655) (lf 1130531058946473992) (lf 155655) (lf 155655)) (node (lf 864786797510852752) (lf 140753058463800) (lf 864786797510852752) (lf 864786797510852752)) (lf 15638257863) (lf 3342697)) (node (node (lf 1188972292932182022) (lf 137999850012710) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 581699) (lf 132507192107241) (lf 138550143377532)) (node (node (lf 10671546515) (lf 8560027915313891016712) (lf 10671546515) (lf 10671546515)) (lf 8929188018558074372242) (lf 66528440393833) (lf 1116985077168799784)) (node (node (lf 8486285992611741450374) (lf 8707610882799672016918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101321431) (lf 3195157) (lf 963875884916981804))) (node (node (node (lf 1597579) (lf 140747891376140) (lf 1597579) (lf 1597579)) (node (lf 99517816152213) (lf 1071984262045827152) (lf 99517816152213) (lf 99517816152213)) (lf 13282196226605860028456) (lf 3416479)) (node (node (lf 11611021453) (lf 129752774836280) (lf 11611021453) (lf 11611021453)) (lf 1630279) (lf 16577880243) (lf 138551552901244)) (node (node (lf 1269907) (lf 1153049057351761932) (lf 1269907) (lf 1269907)) (lf 1761367) (lf 140754200461544) (lf 117659422408790)) (node (node (lf 11342766217) (lf 891802890870915108) (lf 11342766217) (lf 11342766217)) (lf 106994141370981130044981282) (lf 3260711) (lf 963886880167477332))) (node (node (node (lf 13221601413) (lf 140754333892628) (lf 13221601413) (lf 13221601413)) (lf 100617260679318) (lf 68727060930605) (lf 1135014318145765392)) (node (node (lf 44531361898505) (lf 1130531063107223622) (lf 44531361898505) (lf 44531361898505)) (lf 15570878660) (lf 139104933028021) (lf 810734804009386000)) (node (node (lf 123158188507280) (lf 6051207677487115059220) (lf 123158188507280) (lf 123158188507280)) (lf 8120885333) (lf 974959) (lf 131954281529456)) (node (node (lf 12684992677) (lf 1153049058962374692) (lf 12684992677) (lf 12684992677)) (lf 7315726437) (lf 3227975) (lf 1080981570527821910))) (node (node (node (lf 10134560903) (lf 882795697320525860) (lf 10134560903) (lf 10134560903)) (lf 1400987) (lf 16980484269) (lf 810740302842593320)) (node (node (lf 12013723795) (lf 1071986464089030764) (lf 12013723795) (lf 12013723795)) (lf 16040845455) (lf 8121147479) (lf 9150395787665754980368)) (node (node (lf 99517413499013) (lf 9002902902068126203924) (lf 99517413499013) (lf 99517413499013)) (lf 1728667) (lf 3195139) (lf 1135043456143425656)) (node (node (lf 11745468585) (lf 8781695105466144456742) (lf 11745468585) (lf 11745468585)) (lf 16443547845) (lf 3440987) (lf 1135043458425127032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130538755527983112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1080969475229286544) (lf 140753461166136) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 16040911015) (lf 3457393)) (node (node (lf 1187977) (lf 1130533259983028262) (lf 1187977) (lf 1187977)) (lf 1630403) (lf 141303419347177) (lf 1008913530995081268)) (node (node (lf 14429708439) (lf 8560036922513145774088) (lf 14429708439) (lf 14429708439)) (lf 7852433429) (lf 8121147449) (lf 100067102146604)) (node (node (lf 31338833174565) (lf 891795194960723990) (lf 31338833174565) (lf 31338833174565)) (lf 1826975) (lf 3211543) (lf 9150593961442522431532))) (node (node (node (lf 872488965) (lf 1062934733740933134) (lf 872488965) (lf 872488965)) (node (lf 134702859460773) (lf 1108016358136594512) (lf 134702859460773) (lf 134702859460773)) (lf 16712016101) (lf 3408255)) (node (node (lf 1215980696489771014) (lf 138005084799032) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 12027736550504384708614) (lf 68727597867061) (lf 1080980466318344259)) (node (node (lf 19059671052) (lf 675618014800035854) (lf 19059671052) (lf 19059671052)) (lf 65426780905495) (lf 2072701) (lf 138550143336572)) (node (node (lf 15637749897) (lf 882795692287361060) (lf 15637749897) (lf 15637749897)) (lf 1876163) (lf 3211577) (lf 1135024765519495254))) (node (node (node (lf 1105927) (lf 85222217941014) (lf 1105927) (lf 1105927)) (lf 66524279119913) (lf 16980484331) (lf 116559172583508)) (node (node (lf 1225023080250851336) (lf 1130537660177088582) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1486246156182241290) (lf 139104664461525) (lf 963857191340261392)) (node (node (lf 1368227) (lf 7305649324896429572116) (lf 1368227) (lf 1368227)) (lf 189124053745748) (lf 141304224751809) (lf 1008922875367522388)) (node (node (lf 15906349229) (lf 1044926379994841126) (lf 15906349229) (lf 15906349229)) (lf 7852630117) (lf 3162443) (lf 1135043457754038392))) (node (node (node (lf 11208351879) (lf 137999715794980) (lf 11208351879) (lf 11208351879)) (lf 12953559221) (lf 1648379043718709350) (lf 1116985077504344104)) (node (node (lf 5704687637) (lf 140754334613612) (lf 5704687637) (lf 5704687637)) (lf 15973728398) (lf 136905775538359) (lf 1008911879311720464)) (node (node (lf 8412490009117514285188) (lf 140747421122580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 794717) (lf 3318163) (lf 9297969753449839362088)) (node (node (lf 12953444521) (lf 891820483057057848) (lf 12953444521) (lf 12953444521)) (lf 7449944167) (lf 3408225) (lf 1130481580922486792)))) (node (node (node (node (lf 1335429) (lf 1130494775330652172) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 9076861041537218084932) (lf 12282388627) (lf 12282388627)) (lf 9076870068535266164902) (lf 3252619)) (node (node (lf 9597722763) (lf 140754334040102) (lf 9597722763) (lf 9597722763)) (lf 1459212463387459588) (lf 1153054011731837160) (lf 131953610063939)) (node (node (lf 100615985488019) (lf 1153049057083326472) (lf 100615985488019) (lf 100615985488019)) (lf 134705007206597) (lf 8121032761) (lf 1008900885134966828)) (node (node (lf 57728185999399) (lf 1071939182068891670) (lf 57728185999399) (lf 57728185999399)) (lf 140752589668572) (lf 3391773) (lf 123157517549664))) (node (node (node (lf 1409392645) (lf 1130494775867523092) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675319574692) (lf 9076870070726705397868) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 16712016041) (lf 105564056190992)) (node (node (lf 11745222795) (lf 1130512371275055172) (lf 11745222795) (lf 11745222795)) (lf 15503909063) (lf 139104933028083) (lf 1080981571400237142)) (node (node (lf 1302673) (lf 140747018272782) (lf 1302673) (lf 1302673)) (lf 135804653068487) (lf 141304224719085) (lf 1080962877219536948)) (node (node (lf 15772000427) (lf 1153030367264423972) (lf 15772000427) (lf 15772000427)) (lf 1892515) (lf 3547567) (lf 1008911881727639604))) (node (node (node (lf 4764803079) (lf 1044920335768289302) (lf 4764803079) (lf 4764803079)) (lf 171531867463720) (lf 16175177957) (lf 131954482856048)) (node (node (lf 9731956873) (lf 129752774836304) (lf 9731956873) (lf 9731956873)) (lf 15839494340) (lf 9298276040563618513108) (lf 1134993977180651536)) (node (node (lf 88253503491431971867082756) (lf 747678907372978196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1827037) (lf 141303956250849) (lf 1080981568917209174)) (node (node (lf 11745452199) (lf 891803991053746214) (lf 11745452199) (lf 11745452199)) (lf 7852564517) (lf 3424599) (lf 1117009268706312276))) (node (node (node (lf 13356032135) (lf 140754334023716) (lf 13356032135) (lf 13356032135)) (lf 16980091061) (lf 16040943791) (lf 1135001675037114412)) (node (node (lf 117110136283283) (lf 140754334695542) (lf 117110136283283) (lf 117110136283283)) (lf 184725470322704) (lf 135805189939383) (lf 9150548910053085855760)) (node (node (lf 10847144904496058220550) (lf 738672807629848598) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15101305045) (lf 3211529) (lf 9298113868637915480104)) (node (node (lf 16174817455) (lf 1062958370958917688) (lf 16174817455) (lf 16174817455)) (lf 7986864231) (lf 3539297) (lf 1130494775062216712)))) (node (node (node (node (lf 1335431) (lf 1130531059214909452) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 9003056051943247773766) (lf 31339638464533) (lf 31339638464533)) (lf 108807751488355205487820840) (lf 3449251)) (node (node (lf 1155085) (lf 138001997414456) (lf 1155085) (lf 1155085)) (lf 1876165) (lf 16577896691) (lf 123158390112352)) (node (node (lf 1237129) (lf 738667310071709708) (lf 1237129) (lf 1237129)) (lf 990909030104334484) (lf 141303956283625) (lf 98967724736564)) (node (node (lf 57727112224777) (lf 7305658340891777351716) (lf 57727112224777) (lf 57727112224777)) (lf 827427) (lf 3309861) (lf 123158188638304))) (node (node (node (lf 11074084997) (lf 1044920335634071572) (lf 11074084997) (lf 11074084997)) (lf 1098981675319459988) (lf 16040943787) (lf 1008895936393117712)) (node (node (lf 6420178585566483398790) (lf 1130533261996294212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15637995717) (lf 139104664576181) (lf 1135043458626453624)) (node (node (lf 15101075615) (lf 1071934784022380558) (lf 15101075615) (lf 15101075615)) (lf 1108007568553951382) (lf 9445872513900345131196) (lf 131953610440816)) (node (node (lf 1417261) (lf 1098968476817162276) (lf 1417261) (lf 1417261)) (lf 1990851) (lf 3293509) (lf 117660630564950))) (node (node (node (lf 2617434119) (lf 747687708499165220) (lf 2617434119) (lf 2617434119)) (lf 1548443) (lf 16175177901) (lf 138551552622716)) (node (node (lf 1187977) (lf 1130534363923857512) (lf 1187977) (lf 1187977)) (lf 129757137633420) (lf 9298262528114529304756) (lf 864785696119160848)) (node (node (lf 99517413531813) (lf 1044916484390191124) (lf 99517413531813) (lf 99517413531813)) (lf 1827027) (lf 1157563659344281792) (lf 1117015863494377568)) (node (node (lf 16040452239) (lf 1071947978161913894) (lf 16040452239) (lf 16040452239)) (lf 15638241477) (lf 3293529) (lf 1135024766727454806))) (node (node (node (lf 9740061023700435124228) (lf 1130511269750145062) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 17248559293) (lf 62129856946281) (lf 12886327363)) (node (node (lf 117110136283269) (lf 7305586267904576503816) (lf 117110136283269) (lf 117110136283269)) (lf 14295916691) (lf 9150697582724241866934) (lf 105564391850024)) (node (node (lf 100617059360903) (lf 747680005273993238) (lf 100617059360903) (lf 100617059360903)) (lf 16980353237) (lf 3162383) (lf 105565331488812)) (node (node (lf 16174817453) (lf 130849266335800) (lf 16174817453) (lf 16174817453)) (lf 7986798631) (lf 3178857) (lf 1130511267736879112))))))
set_option maxRecDepth 524288 in
private def p17563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164207fc16301fe08ee11f825b0475277e1c582b10675138603b8a6682d70534022816a89b713841d684da93bb0fcc21149db8a32270a4ebc3eb02e50c5618a8368932b025c055498f878200aa4c4c989131e26524eac3a9132f0eac23d4995931227f24c7c5151451262628b8511140125be24f860e92db025c05f496b8a521582280c49f09b913f627e83b30a0125a6209818a92c70bf425446138c46184a0dac151036a00aa4abc93b12832214043493f803e0f0a49ec40112770a1c1554939850e018c15646158c16185249ac21104d924ce0a7840f078524be0bc892d947a15d2462c38905d5230e3118576914328f42ff45d18b321742442c5c30c4215d241ec3c30a5612941b445af880610e22cec2850531166631085c28b170d7416c415982920562250c52b094115be14283cb0531128625083688adb087c1e6803902b515a61e584228acf09542d086210b59150e269854087a70df414e82d8862f14a41bf84c50a890c4e187812c81cf0e042a14009801e15a42b340078192014c02b8007131e001c064807b00a60154028804f125e260c53d814f082a055c0c38995034625dc4c4851700120b944cb409b8ade162a004c99507de0f344c484230c0615b42d88256800f032403d80c100aa015c028804f00120004003893b13ae04c40ed814f013602fc0ab80231432039c50d840f0316061c12281a313e628744d883f10a1a0f3421186010ad216740ad821f023a258a073c04f02ae286446288c308d60ba41c5811b023a09044b189f304da2a3c13e80e713610786189831706d107061c8814682af053c20481a9030d039e0d181c7040d026e04d81e1017d002e275839b0845001e0ab80c900f60154028800b000e000408e893312ae273407385050a1e145c28a89e313b627944f08411092a0f7421c82bf035a27544d0830d14dd039e09889cd023a255c4438885051e030402782b105ca039c4ed8407057e2754538830d1342161c0a681ad07c208740b8816d002a070c0e381cb023611041e1821904d9039e17289df110e22140278a8f150226844ea814d009a0fac2cc80bf153207640e080e707a609b22ccc2e513be2a044ea8a8f13420fac0a682e3051e008c04d85af05661662416c37d05b916be1f5804d029a221c44281cb02e608742c38309061e0b444f08a5906d116664ef888713ba11042cc41c187d601340a68887110a013c0ec80b703ce2a640b980e7043a09b42c381c1061e2782117c211049107061f3804d038e08bc0b94157952a09041228415029e032403d805100f2013c0048001023a04340ab8935128224b428785af030e06a40d1893d038224c22d7c051048a250449a850f023a24b4416882b0482053c0ee817d150624fc2d782bf127229c418689310b0e0f840e3821d02d916be0288079127a0b3454f893107d601341e9c1c702dd055e20a814f051e030402780090002076c1728187017e06a40d1812901360b3441e8157145e26f44b689ff144e07061f88a9082af20f4060800900020f4c23e8157135227f41e683ef084a18042b4859d014205620abc83d001200040e089691372087c12a85af0ad216740508156838311f441e83ef084a180c2b685b104aa0fbc41e847d084a18042b4859d0012000445083cd151e05640e0896b092625ba450c83d12a221bc11189bf07ce270c2498441137616661e184990b3120f641e89fd0a16280a41ec5170a1e28aa1e9c00900020f4c4d488a113fa0f3413683ef084609f4300820b0ad206fc54e43d387a620f44378a8f11a90f4e004800104da09f410581bf039e110455089691372289410f83d304aa056c551ca890b5d2a861f78aa1078612642cc896b151e26ea2ccc3ef0016002421d847f078e0e9c2cc84249543002400083c507ce108c30086030ad215b42ce85b102b209544a88223137d2a5620a814f019201ec028804f14e62a540c44a9f823a2a3c4964587800e00042c38254953b16740ac4a7187b2002c000830d043e0a6c53882549537182c2d84a99851a0534026802a951f087c547458781e2161c2d74a8f801200041f78517079a2a3a54bc37d06d12a560048001023a076c496893503ba06a40d1893f127a24c428b83ef1521161e31185868c1318843044a9384de051a548c3cd043e2a3e211815b151b2a243004a8b8bb62a26311859c950f06a40c4409d82520272542c0c1028d2a061868a809507075c1364a6f87b2087c537829a9503002c00083cb07de145c2118a5b053529fe30185dd8c16177253ec2230f7129ee49781db130529e61bc82d894ef104c0c440f581ea03ec0154a7586fa0c7a531ca63072529ce0a78415031529c62dd86230b5d12161e583d1090929be07885bd0b13182c2c44a6d893e135a535c5290a8529a631185ba94cf10540c44a658b2e17ba531c5f90bdd29861a78a5f8b76188c2ed4a5d801600041e582990846296e2dd86230c012966250830694af10f42344a55875213ea529c5730c51183e20584fa8ae315c43074a5182a2054c1364a4f8a5209e42338544949b0dd4525c4af0a61165e313859694930a441b44a4786ea111c2994a458422290e0d9827504d929061ba812c947f0dd42984a3d8c421682312c0e300550c8617d83208bf3189c31245998bfe18842fc45738ae61662066c0a1025e03342cb86270b05) (ReplayFast.packedGroup 6 0xcb42754189800a01ec0e28195031107164a0807b000a07144bb824113822b5404285790bda16a4044818884832b54203839f07320ce415f89af07aa26fc24f84ff048a268402a8a00838b01ec0028ad500a602142bc85ed0b52055c0c4c9a1080e0f1457382bf0311055e1cf839902f100164d489b100f60e6c1cc800502ae2702002cabf000906260e289ba800b00140c48aec838b0f444d741899362001402b860c800b26c40c4807b078a0714002803112a209044d08343156509062048aea838b015c0428ab50af62b0c4d0418983522b120abc05715820ca428785cb0bda186c275407b838a26a40ca89a1018201ec56d891f031a10240a78189157a26f40ab81d70482151c4e0424190de21b41218acb156209f412041c5928207144d44089829602220e2c07b038a26c456a80850af217b42d9850504ad0906219820e838b2b1403d80570a0a2a1c2e585ed0b66095a03dc3a300f6247c56d8aec80f70e8c03d8aec80fb0384082407b874601f403d818d018221bc436814f0812061c0c48abd03ae26f430682bf135e2a9c1fb8241038a09b21fbc9c107ee25dc4e0832d1352092c287821104322b742df85bb0bda188c30d85db09d60d3c24d8ad295bb0a14548829b15a726fc1848ad2954f10240a7818d030e075c0c4886f10da2b2c0e2c1cd04fa0714107460d957a26f4204818d00f226c45708a8707f218344dd43a38746250602a8051154e26821d1c3a313622b541d1894113612b6e0618aa787fa24c24a0c085057e26bc14cc285053215da1fec1db02ad0e8e1d18941006a2a9c51543a380ae0e8c4e089bb07fa26845648977152a26ec02b83fd15522682564c287065e2b34557caaf0b9525061d189c100ae250456043fd874627041fe8057054e01e420481a9157a2a1c4de860d8b9610ec2f6860d08de11f4280c43907be0b221d1c50113422b244d883a315ab00d456a43a39352015404285770af2188c2f685bb0b5216cc56d8055029605e412a83a3043a2b72564c501158b268402a8ac900aa2b12568c38b06d12b16042800506862a544bb434380aa0cac08285910c160d0a55ac055155324f44a0cab50b851406202886f10da053c4a089b10352061c0c482bf048609144d78977050a00d402980850aee188c2dd850115220a6c4df830907ba127c26b8277150525060a7840500ae06a40c4824512ee25040428005065604142c8860b0b922a1a4a0c057158924be1fc893a855726e45548941125e26a40ca89a108122b9415589b0928324bc5768ad1125f24bc4a089b1158f0afc4e189af0a3e0f544df494192822afc497495780ae2b02497c399073e255c4d08055125d255e4ab8407158e0f14573c1a9092210e2565c24304d9094610e825092af26c402b839912ad2b1e4dd83d1135e0afc4d88ac7080a2b2a563c05713760f3c4df80870af616d42e68ac11382127c1ce83990af615e42da85ed0b9a16a41568acd064e0cac56389a0955326e45738aa895e70b5451545fb8c4617ec1d34ae187b606345704aef829e0622573caed15ce2bbc572c407029e06340c381db1262014456a8035010215dc31185bb15222b92578c44107852bbe5738407031a0afc4d7803515a2268402a81c508720f7457789be95a32b9c203814f031a061c0ed893100a22b441ef83dd135e26fc01a8aef9522230c0404ad195a2270a576c9a1032a26a2155c057050e06340ca89a1029e0aaa573cae713512bae21c81c5892a270a04cc04301ba02640e280aa95d3170c2e486210c1615d42c88081000a0412573c9b100ae0a1c0c681951342053c20482ab830e2af40ed89bd12620fe415585818b86171c31086170aea1604057800301012b964df851f13852b8e0a5805501130ffc0bc4087810e00040444ae18872123c4e14ac789fe09144bb4aa993722aa45634adf87fe2afc4e04add8a022b5256dc5050a1e14544e08ad9937e127c20382b109f12aa656a803515520224461c8c30b752b5e01a8a9095530a145544501806a0a6c5488309137e0f742804ad5857e26ba569c3dd09b92b1e56389b895a310240d4849508712b3e0a5892f925e021a566c14b080205e2565c9b11283015c4e08941158105de2e58aaf02ed2b1e4d88ac71342015c0438ac98af616d42e6893c958f26c402b8087158b15ec561c5b50b9a2a1e56089c10812053c1548977048a2a1a560c28707fa0ca41564abf8a3a270a154c28706560aa255ec1dd02ad2aee10e8254957306844d44a2f945e16aa55bca8f01092ad6310857501092ace08e8976956307340e2826c955f17b42d442998c4616ec14c4aad8816183c555c3b908f52aa601a8298954f0b544d74aa5878e108a550c423153f24ec54ec5990bfd2a56018811d12a12a4614283d506160a6a547c57b0b6a173449d4a81850e0aa21a1c2870b920aa21a0c34106be0d0a53dc49f07ce0f0a538c12112a129be186829a945328a40824a6780a60414002808494b300d40424a2f8b6a181c20f4a2b806600bc48f4a29847e1722197c3fd065e0ab2513c9dd00ae28963028085143b17b42bc456d829215b226dc4d7042a136a50dc14b13c528660a5819702f2228421245a58b4a185c2c04a0382960654500c17713ff24b404249fd87820ecc0ed806f030d278e1fa805f02f127860a580e102f204142d3823f8c16)) (q (ReplayFast.packedGroup 6 0xff2115c07714e5073e1c08a4e831709841244107820e00aa005c565098a158a002c00b023e00120bcc3f50296062c0bc4059845609b2002c00b039e25dc002806100b226c4498841504af01a40a781a703b6061a06bc0d7017d073e4bb89a100be00164bb8257001600144d48517039e26840a583f5032e278c2d585b50c0e15a416089ae84ff0e2c17741cf800a095c00589771352145c04782c1135e0e5400283cb029e095c20a800b00d6069c0c381dd137a0fbc0eb84e10a2e21bc4368acb039e107419b8600839f001423e847f1376270c0e7827f041d0e564e0832d09d50cde31185bb14e20cce01d807486370fc40c58a1a863316d42d54309832e278212bc00b0242095a171c8a108410ab621e82e884af26c4002895107e60a1c12b897706560ab4168c5c90c16164403e4257823e002a122c03b0ad2296c03a4241832e1434044818b9142108a08cc14f048a29da005c005120a2ae4005410587460412071c38f05d101d614283cb14dd002e03a8327120a00144d485170482038c027805500a601444d089771262053c20a833903b627040c58119001616d42bd80870182001c4b6891e81c70b4408e89a9048201d415c8075000a26a428b8241120a25dc12b89c105c61044199833705a20a3c437886d0612038c1cc83ef07ea109c4de89a108fa07740c584f508f610fc5658369138609f429d855e81c70014071831b135d0c26482897700ea0c9c2ff86050c4217b42c6857914cd0b8e0028419029e06c433784f50cd10b464d48241120a001428b8075064e254430d857b0b6a048c19c800b1381090648280050a2e01d419389b1050e0fcc02b82ad01c6172c2e189af0bda18843028575154a021457989ba81630a1c12040758162047403a40e3806a28942b44075920a01d44d08055000a0fd44d4851712a2186c2bc85ed0b52022418c89c080eb2a1c0588075051e24144d480050a2e1064437886d029e0b341cf89c107e20e54028893105c60c244a880e300960c5401582d1012e181448f85ed000e15e4043430981622a1c482839500a224c414782e3000a0e7c4e083f108320b344d4851710de21b418482d10c06181430585ed0b6215e412a80870446001c4df891f05a603a2168c00510de21b42118aa5079226ec4df82d101d10c26437886d0612161c11181e1137d0e5605889050bce00141cf8419150e02c414782cd1352145c2bd85b5000a27041f8860708460f244df842508fa2a944dd886f10da270c1408537053a158c1c4839501d312841b480e9060d0e7e00280b1120a26a428b88c312ae076c4de893107de014418c85e6816324144d480050a2e25dc0298257138202c44d0839f13c115fe0e8820e84af0cb42c940b1800a10645438077051e1054166814f120a25dc02989a90a2e21bc43682570c36021404389511456030404c80b106360e641f78427137a11f40ee896904862b2c558827d041502c6301860b0b6217fc310857f120a26a412b8087018225dc02980851456000c016861b12a2001420c8a8700ee0b340a7851710de21b414e8a7b12d2076c058893094f7090c12a8ab1043a02ac011810093b70e3c0a343198af217b42d9857b0b6a181c0028423154a0f141e489bb137e127c4e185190a6e2aec26c42578af217b42d980051352145c12b431586320c5218dc00508462a941e283c9137626fc24f831b14f6113c4ed84d6950f001420c82ca8b2714342c9800b87e2002a14dc285053528060a5817893c3052c1fa8178937309dc136495783ba230a0bbc14b02ee24ba4a0c0c30105230e039814f048a25a230ec3f31275002e303861d0015164e2da857b0b26299a30fc3c90a22277230dc0310109183605b802a8bcf2a5404245d786aa175c30f85e68b7f0fcc54f45a1918602122b3c5ab074e16d42fe454785c60da2280c05f13c1129e111850907ef06542b38088865302bc033c6210afd00164dc800500ce01dc4d0806b120a013c4d4832915be14140ca814b02f20e7e2d086210b5a095a194c9a11352065419483ff13820afc4d78035010a15dc31185bb15222b62194c195029605e42d086210aea2b540424067800a019c4dc42ab861a00ec0784253861e0d3a0c4c389072d019e4d8818900d22684200806712ee0a1c027839e839b15ec2da85cd1501062648289b1009e062403989a1023a26a40ca895100622aa20c4c905135226c40278011003a006c437886d12ee0aac19480c102460b2419583df0312268403783f712621414061891f013202ac0e681d1053a040410e84a71382255c2e585ed0b66094a253c409003e008428d8acb046e061425381dd15e10626143818887ef1024037850109160bb2194c9b112ee2414027832b15d22a020c4c19503110aae4bb8287009e063419581a9134206262008329159900164dc8005120a0b0c00289051372047c4d882c5135e25dc030832b031214142754189935226c404889770656018416289af050e29c41fb8189078a0f4415589ba89ff053c270432589ea0932191c32306b20c92275ca7107ef03841868105069e0e8e2c985b50bc10e7e19582ad0b92182c2c8810501c229c21a1c4f506810ca655782ac8557143c4e189c1091e101421c424186560ab20c4c03b061a038414d81050b7201ee310858c800b26e415589a903120014563807a838b) (ReplayFast.packedGroup 6 0xb4c4a28051010a0b4c057894485a7034c02289a8815f00dc48c8051008a019c5188575143a28f430289b10dea27b2001c2f71446019c5188037123223b44758001005a000c01980350062272450b897307d628b44b1897705a625140e48931034627b405785a50de90b4e04b807115320394169854692ef00dc48c80c7135225124b1ca2d00ce28c40168037123200cc4e48035142e00c44b9896314720f240608a3707de247c24084210c0a2874043496387d608cc053817285ef28dc0338a31006e246402b8963018228b424082f692c7258c02380450086285c4e48973146e019c51880371232015c1f7897700ce28c41e5891f0b3e21b4505496392c626ba4d8ca3700ce28c41f7891f0392068c0b783c507d2282c2118513147126be15382ec92c700dc48c8963006627244d4c1c91329258e0338a31006e246402b8a3707de247c55b495181a626521ebc22107ae056a2d8c0fd047114fe55182548a3f17ac2ba4067946e019c0d489ed07f600dc48c81ad139200cc50580370b622462033ca2d123e28dc01b891912a227b42048337128a014406380870aee15d4534859900ce14fc51180af0006147c51c8a91127b0afc50b451f927a0f7421c851f1475254651b83fb006e2464505895114460afc50b80350b61254651b83fb006e246402a891f1276173418c8a00926300dc48c802d006605bc4e4492d818e020c4968a0085330a64042491f806e246448f8931125201144a84931926228c4016896312af27b401b8957123125de2c3893a92c700dc48c833713510ca604a80c301020ca42ba4931806e25dc48c491f946e24c44948037123200bc48f8a2312c626a64a28051018602042ba8067006e2464061809500a202ba4d0c1bf0145258e01b89191342258c51849a180e2063401b8919033227b40ed8969882a061a48fc0371232247c4a28969146225de0d08a0a92d300dc48c8963866e27b44abc1951415247e01780c3123d24c601b8919126225464e4819b1415247e028891e927b125451d4931941624be0c680371232068451881c90ded247e29f8885010121b601d821f02b521ae1f481708df30844125432181fa0c82075c10901d51bde1f0816e873b0bec5684333861a0a6a122caef030e05c4522816e838f0fac0b84037806e27b40e381a7048a0bb2168c3eb02dd091601b89ed034e28dc090897305820b0c50b8a31145a0fbc24083cb066629a4300886d083900de08f80371462266c12282c3144509160908973038e251402d840105a100de43583f50df2071c4a2805b024225cc37b89c9007e282c28b8245142e0fac0b781c91252025401b811f133603841ce46f7879a1bdc1fa8a890c02241643684228df304844b9818d035e06ac5188a0b13920fd42548a8d0df121be1c5833a8a03123451d41c79262071c50b82c514620b045118905023e247a168c32b04af0b4405841c7941614040c6806511da23ac49789c9007e21bc518819713da095c0ed83a9030605bc0b88211038e070c136486f866e0b0c4f68a23080221bc498c12112e521be14b886f0b7124be0ce818f14620cdc4f645018a02282c08f8905024225cc28b8245142e0b04511891f933603840588061065628a2280ca31066e27b41618a230802047c090899b0a0225ca482c3ed07ea095c4f648c3839202aa450c60114d21672437c5990162047c4cd486d8a2e282a435c19714151be60d58a0b1392145c1e684228def12a450546f587ea0664500466f8dee1be41a286f48b8f0b642dbc35705d10bde1f9893b05ee171a0f1c1e30b6d045e0158117017d02c603080b08cd312dc1e1462d8502051a313c2110469188e20981868c430864275461983760f0a30bc35f05dd182e1b182ea8c0f0fcc1e58aa08adb0e3c09a42f78ada0bda2fec40307b6121c21c45f587b610e214bc03b061a0a5a2f9c3dd080a146c21c45ed8bba17222cac3c709061072184c05f061115ae2b5859486370f2c18d45eb8b3213822f4c3c7090610822f3ca5f052917961bc82d68bc70f2428984228a030cac280442787120bba0d3c1a700d216ea212c427073210921cec14b0612065c0bc85a3073a00221f1c3e305b916d628685b48bbf21a443583688ba70f2c21045cf89c2172e557853c8b870d7c17545bb83ba16de207818686270dbc18940e9949203a22dac3f5143116c602a8a028b570654567424187ea09020bbc3f902ed0fde02a83f6894f0154253415780be055a2cdc3db15cd0cbe0318ac8850f0a1c19745438a52150a0aec14902b9056e0a4815a852b0a1414a4297850a0a5a0bdc14b02f505d60a58174855f0a1c15745938b6e166a2c2c5b70b0915162fa85448b2317d42f9457d8b6a15f22bdc5b50af516362f685de8b0f17b42e545418c4e15022b5c62d0ad515e630586188adb185c2e942cf8c420b3a1d3c5fd074d0d562f583548ad7178c1aa45458bd20d522a0c5e506a90b3e2e782ce801f15ac007453f80ba24ba29ec063159914ee0a689d689d714ac4b144e180c624f2073c52901cd12a60ce856c81d7049c07544418a5612a20c3c14f030d06160a7818482e705340b94171829a05c20b6c14d02d905be0a6816e8307053c0c1443f8a5a11021fec5290a810e8e294853e873f14a429e430785220c1a09ac12502690e562948544823301cc08c433780de))) (q (q (ReplayFast.packedGroup 6 0x56c11a8871031e087c444814f00d2250401588bb063e0c34346466d831a049c094815b0cda06740c98879029e01a44a08963005519b6093836306ba0d9c09488491066218c0cb885f029e01a44a0802b063e219c147892d061a255c2ef45a1834e0d8c4b481db05dd056e01f808281ab117c055408383961682027c04f11ad01de050867080d707fc0a3405186c60cdc55e82f0809f0d8c03582eb0cda0b0440d88210cda011c146806b105e013c43988090066031c028882b01aa01dc446808302b60afc46d4077824e04a40a78077005520ae035860a8cdb0d7416b40d5831a01ac027887306c6064444680770b760bba035c35d01aa01ac16b40d59036208406a804f10e616ac032880900de22340c888c91036208406a85ab00ca20240278873006601b417b885a8b570d8c0948125017e077c174406b90362084023828d01aa01ac0278873024e04a40928071017e00ac0ef81db03da079c473888d057e236c0c984810cd901ae1ae81290156011c16b404f824e0d740948981009e0d8c175881b1042011409480d51185013e038806b1012013c40d88210b5607244cd45ab905e031c415888d035a236c1fa85ab114d20ae1b1898f00de20aa4cdc04506ba0b4416b498f82520d74093898195320b5a401c1db00de16ec40149778322020a415c07705d5206e1ae809f05b9035e094812500ca035a40ac3c703321082401c3630fd60ba23f6c3750a651fae03b8968818b1fb43f580c3018a200a3f5c7eb018e206a3f6c7ed102a03244154973824a051a499c43d04c60f6c2fe893309de092a17bc32b05ed258e147836306ba0d9c090811f063e20e419e884f11322274186895786561aaa4a2c28f05d125060938129051a0104015493d822a048a48cc049123118f631e83450c75001e01780069277015c1574931854a0c7a497c12702520efc4c747fd832a02122a1c543009a01043f945438ffa00fc433445786fe09dc2a1444b8896115c1e1492d85220a3c19e4929853a0b5a2a0c38506de150248fc2fb063d246611988ec88ab0a3416b444988aa11241e144d1897e13441e1490d87660ea426e490586de23f22fbc36f11fa29941c945858b0a17da47fc38b05e123f6050812e89b7136c11a48ed87d205ca475c45b05ad22160be824c90db104c0c2462582aa093c20d89aa8b4b09cc53545a187ca05ba1e6c0ed0799161e1d98aaa82db0f940b64547898e0ff222cc17f048d113622c844d078514c625985308a03084411c440f8b2617521ebc2fb06790f36255823886670fa40b6432987c205b218ac3150652018c03088fc86530c54486805f11fd0c56029805500ae260217bc0550802021444282ae80770c3401d8a610535091601f816e83c70f5c110853e806f01b4312400380060c541228037123200cc0d689c8810f137426b82111371000e18a8087066e27b417b81e3000600dc48c82e51552288a17bc003010e00dc17b8918862b021c001803712320c5417bc05705ed0c56043800305ee28c41f9803712320ca40168035142e00c44b9802f125224ec51883f30b0e181418a89c907d628c40f18a0b0bc628e411981c902e50ca651883f3151e078c01b808512310c5601b891914620ca451183f300ae00cc18a4329810e0b940014007800e021218ac1e3156d09160018087048a0bde1728a2285c300d42d08a90848b000c043815713da173c0f1c087000606344ab815780de078a043c2e1010d02be1fa85170ad1021e01b8919128a01440438a17006a0bdc0418575147a15dc53480af13da09144cd81570b39091608e824485ef00dc48c8945018e28b2043c2e1010d056e028815a85c302bc4ab4087928a00dc48c8a2d018e021c17b82e114610bde2ba8599015e27b427082bf14450b862ba8a3d015e27b401b8919128a01444f042d3808a05ba122c973006e246450580af13da0654018894500a209141cc892d14590aa651e8a00848b28b450580af13da00dc48c819512e600c44a28051018e01fc2ba8577048a28c42cc8a6909c2288c199893c848b00dc48c8973006202bc4f68a0b032a251402880c700fe056e2ba8a3d0de9045e54d825481cb0fac0268244810f00dc0438918815f2514057800303ba103c0c68187002200dc48c80511416066c4e4892f125200bc19440af800625140578a31157a01dc039899b01ca15d42cc8a23006e24644a28051055102be4a280af01cb00dc48c805100ce24a407289c900660212072c0371232068c0e4804502de0fac52c8a16815f000c0ee840f006e24644a280510aea166407289c9034602ba072c0030a02000c0ee803712322514028840f079a00cc2bb8a8902b6087450583d7147212a44b98117144611ec1d583b900060b8420c803711da23ac15882cd062a137c1c0836901ca0c1a08bc5750b321872057c18700ee18745114067805e01444a040038006287430280671462247c51b8a0b0a2e10942408a2c8007000c494891f006e24640578007800e021a057c0371232000c494802f123e0212001ca0b006e24640018051128a025c02a89ed029e014c4cd804f00ce28c405789c9079a0bdc511828f146e0fbc48f80d503b608ac08b8047008628b450b89730902174c546886c8007019c51880af13920f340018a3707de247c01b8919010a28743028904815f000c48f80371232) (ReplayFast.packedGroup 6 0x65c48847818182051c4b481f70f01275e15b82ca939306440ed89d28f130f841ee823a8f0301bc3b0460d80de1e043c487e30c1a25a44388a850f031f2c4b481f700de1e024e1c2fb13830a7453a49bf846a20bc0b749bd87ca11a223cc47708f20f0a4ddc2fb06fa0a7418e490f921e14ca169c82f05a608d2417c23507d208e2074c13301d111c61778471105d20ae11b83e5105526c61c0845b072926a61c0839482c703e40b1490f888620b2485c2dd05ae2406023899491030df416b487982721ca242dc4ab0feb216c3fa478190f21e0229ac5930a691d8644087609113242c480819d121d20be17784730786112c1f382d682d313844fd406f82d209d41868889105e01bc0fe856480df22240b48529018226a41088147024a150c521806e935322243e04963871e292222cc11108b122261408888913b1f8423d4889913a05a2204c4090871154e2a98888906b10144b184fa905f22ec0b442e3868201a417147fd891a0bba3b9c30109da12ec417444d889a20d209ac361026905a64d88a85024a26c44b481e70ee61ff40ed81ed0d361a7c13a8563137608440c08a450fc20d8429581350786047c0b489a89377079c27f81db03ba0e3c17847fd93622a143fe89b10f8126e605e81e4936307a44b447f38422091a1ecc37507b114d6315853480df01bc108818708261fca49dc35705e105a613a816880df01bc49d483185620baa408c2b110211aa6354891090230e2c174416982d20f7411b40c3906220440618826935f22d4472819d10ed26a645a88e50342204a4cdc41300de061a4b4c9690e51263e20284fa9303248c06489e492d304e43cf4963875a10e24abc22704d9250605c821304d924fe4e989110336269249dc0730ad921b6034862286170c2c4f8418390da08ac0c1807306811aa64848193122d042e108810b148a14ac3544933834607922cfc7170b3e1d3a496c091024524a608e858a923f0e0416e46a98422291429686a891cf10cc29348db899a20e246bc4cd119303f411d48c388660b2a45dc4c7039d22ae1c083fc8997132c0b2823a914f06ec21f48a385620b2244ec2770619058e0b1823a913311841ca488d89a61bd2444c45b01cd220638b86e50eb921f621b852690f31b943e442b985720d02439c2ed09fe0792438c38f08ea218a434c35905bd219e2a1814690c702f4177485f82a62082419c10f0b151f8629681b704d9042e13a8169099608da083c10b020d02e605c88328c1b1b943f040bb8176183242dca53147d215e14e891e909f01cc0c3484b89ae08e2424c147107f04342c5483984760b441914835887e0f0a419c0b500550f3610883cc84cf098412e82670c3120be10a8440905708dc11c804902dd2086109802a86c70dd41b187f4903b02f40a3461994a21864136481b808a1bda40ac28d051e0b1a34ac6950479129625283c290130df4494480585fa0c72401ca3f01da12ac19147fd8422150a3fcc29d01fa0c8a3fac37511f91fce086824a8deb0a7419146e5948e0dd452988fc8d530f0c349818104911a5613081d48d2713bc27983c2834b11c423983c281cb0694072468d87ea2052336c0550ff9097e1e4825e815f065c05745df80aa1bd2167c289059d16ee1c4856e8a0f09dc283453186f20b721b8c3710a61166e204859a850f0184143458b871e162a168c04d05a114ee026853a879b0dd42cb85f9025a0f3451f45a184ee03f426982388b3f0dcc47e458b817a04d21f1c3e305b115be1bc83968a8704341234507898e0e8a1f7c375025d0f6609783638b2618ac299430d88ce039a14dc03507960fcc0428a270aee15d4534859905360d1c49d42e388262bba155c37d07390396034841301c9097e1f885070845074e3008a690add06161718a0080eb13141fe404f809e010c03a417780c605da0aec021127d026e243847a8107298c2994051808a014201dc04f01360574041803b04c5020e0c6808302b601142c5415d831a0d8c40182ef081216ec0ee802100e624cc0c2415b809a020a04dc04f007605740ad809b04bd056e3fc815b1009057601d818d010605740c680110b76074a0aec15d100a1fd40cb87f884c7098c3f987f5031e1fe203ac12900e9074e1b1880305dd05760ae81d284c7098c0cd819510bd098e43c819110c5097e451819f10c5026e0d0809a83a7228c0cc887882bb06840ca888882b706740d087f2813720140cd887080eb0744055405187ca074c0b7403b823e048401d808d01360b14161807500d2014203ac36306ce0cf40c68263048e057403a818f02b60cac045825e82b70d8c1ae836702b6177a12fc12702521a4c34a802a80eb0d9c1ae831f024e04a441a888100ea21f20aec18d1096063c0ad8848813720e4427812706c60d741b38129058a0b0c18f8899067a227403ac30d06561aac354808b005500ee336803f007601d44518871031e222203ac075033a065c42f407590c6064c43c403b807a037c01f8041005a063404d803b109e20e400881a711560fbc0208899005a01d42dc85990162168444e403b802200fc03c818d033a212441985430796145c01d832b0b4221a204dc25f04c608d442b883f114621c440e80e1043e22ec1ec883f06ba0d9c18f82ab061a026c372859f01420572336c18d024e097c1ae826306ce04a4336883f1146)) (q (ReplayFast.packedGroup 6 0xb6a0d7c191140105a628e851b061627c45088505035e0f541a782c313f60cac4c6811913a605a414a85c482d30b0c0b4434f869e0f542f3429594d20a523a6c40112710c2e1858a108e6b0e141c94703870e0f5a1afc35f072d1a5613983a28b6f1564473455384e6154a03ac54f00e91696227843e899f118426783948b0703f4446429b80ae0a6a220c51912dd086e10d84408ac311dc453408386da020a025c48d00950d0e08a83428a8703f446d404b8096036402584d189260d5c06e82dc81d703cc075449587160cf2035c39100d50bc61af82f08037006c00880aa8097012c226c3910c5910d63a1831f868a1d0211ec119067506f60de843e846f0f0c0db844c8097012c1c787fc845709dc1ca404b891a012a07bc015042603dc4df41b1842a0c7a066c36f019903ae18180ea82cf04543f9407187ba0f8411b404b809610d4165804b03e6080421a828f072201c411581b1029a051c2d8869480e3051c10886950a86053c2d8404b80e2230c02581ff02cd07560ea834906961d320eac753068a1d620b3c0710722276c174404b80e20b2c025899500e216dc24782dc809701c4165839100e2005c00c85b7091e10a421681d5114e0f0c0b382150ac209bc11e804b009a08d211ec07105910756071801282cf005c00c80b584ee13441ca407183aa07b43f581670ab21254038828f07220b340a380b50d2a03cc2d88a990e06198a0eac1670ab20e4440e820682cf125424982b300e20a3c1c88281028e15844b58125017a02d413b8a51040e16c40b381d50b06217c0db84d10479075613b8a51059a09dc02385a503aa06dc268471787020b5a275c14d029e06c2122c3e5048903ae10980ea863f1304275423385a20c7c119831c8027004c00880be8e071c0c39a87170326067c44447358e0606840cb88888e2f240c0cc899c8e071c0c38b818f0336222238bc9cf0322244a381c9ab1346065448346958262048a2d8c0f90b61059e092827514a2070c0b389408b6303cc05c44d787ce135a2d2c275008e012c34a44d989b21f741a587d08b3f043c19e458394a2208413644f380da019409144e78ece0d2c3aa44d986920d143eb44b98472127c252c82f109504d625c813482ff05040bf43db86ba169401d417f82da05fa199c5af0806265a0bfc1390da10446088817f04990b7e1ed8a5682bb0fa426c4023803e05741e1401d8046007405f42ab949212941b4415d82ba009c05f424f899a16c20b6c16d0182051c155830d049d0aae2cf883f02da0304516820c82db093c186876082d705b40b5853b05bd093e027824f0f6e013c09c8734849f13cc51680c1041e28b4127878d0ec209cc29487030f1e106c027877d1166281c1c080e708c210e420283fd121a284c15584e70f15093e381804f02aa1d841398333135a093c09c875e89e728b4060820f09e604e438b44f3945a1d8427981390e7913ce3818155009e09cc19980c1041226b405084f286670ccc0b683a289e709cc29488751242294403784f30cd2047c0c08583121113ce13984f30cd20604126407584e601d2516c18d0e0528ae2768301067520f6208883c945309e413644dd87ce1372043c3e7010d289605281d4803f009400f80be94470864124435786ae0bba220c3050881286615882ca942f13140e74a0b8f2e294c1b8400b8016073a186c2790619280e086856c80eb0dfc03a496988b60e7a381c9690e061f024f1c38113c527b60ee82ee92d31c0c0608147107e25a2279c4f30cd1279624f84fa8e0704e44b481ef0e05169622185a493c71184261839e8cd30e0407383fd089e118433449c9880e0f0a493c38108b60b72485c38108b6242a491c46b09c615223b0c1390ec1011602283e102e121e604f83d28317075c0c54761924621e40f48760924707dc43c477d8efa093c3c748f988860b72439c44305b520ae52089ad044a28fa264c4c90a4d1e5e1b980ef02591dc607686f48c1b21c4107459f8f821e5c0f481f702721d8229ac19f140d071e02681c6897f165c2fc8a41044628fa09ac4c90785032e04f83750a6a0fba027c0c1009e051c306827712d21f041088134809f25a40f7804e80df009c00c80aa809f01bc0278139097e032c0508716819725a4306827700de08444158537018214a4065859f0272209c47c8a8312461c0c0ca8924897f183413b828101cd032e10882d301f204740558247049604a40dc8aca809f0a04027409984ee134c1bf8394809f04e403787170142183413b80cb01ce013c492896900a228144d680c7126e27243b8404f8c1a279413b80cb01ce013c3b881a1032a249c2cd8922809f01bc306827701960e041fe80e7097e110c23089690a520304028804f02a6098404c807903b61dc42c1c195127d032e09c806f0e2e0284037860d027209dc073838107fa12fc230896908ae032c056858313c6054c13082d910e60a3423c49e391f2167e09089e28b0701bc09c860d08ae032c056827701ce0e041fe84bf088611844b485290182013c0a9826101330264439801908f1032e06585830b2e167a04cc995015621cc0138478809f0b4c04c804f04d9279630688ab84ee131c2a788aa85bf0df416f49e3937e00fc11a49e180e607923c0c6e50f1518363c08969107e1832477c44711dd04d6092810d0a86076c09a8a829223) (ReplayFast.packedGroup 6 0xa3c0c68053081a22b406485d300f711f423f80891151014e1ff81ab0ff600d40c6852d0a5605341e1816503a601fa018c28f031a14b4295826b06c20d6c19c8411107a13e41e284310a0a05e4452402d835606341328247035a00b43fd887b114a214402a83f500a622c4018889b01620f2c29585d3084611f428280890c1e01ec45440c980aa02c63028a1d14b100c60d587fb035a229402a852d04d60d841ad814d051a0fac41e889f0b7e0d840a6828d06b614b413583eb107a227c0d587fb035a22941fa818d0a5614a430f88af0062057c0e5815d11521414552403186c20534146835b0a5a09ac1f5883d113e246441d803105ed014e0d5802d0ff621ec02a8851035a22940c68a1b0b5228f450e85ff00a6097c45789190c3620ea029c1ad005a229443d818d10a2286c51e85ff07ea072c02985e9115101fe29585290796108c12f850502ba22ba029c1ad005a229443d818d10a2286c2d18a6903561fec0e581c91152206402983c710f6214450d8a3d0bfe138c1fa81690842061403dc47f1159014e01783c70b3900b60d6818d016203c4016888b00aa2b8c2d48a1d00a6296445e4053831a06b44458ae30b522874029853b043a143c1fb4053835a222c02a818d0392207c017807f01922352016c0b101e2063401680530112040c44783c708fe01ea081c053011214341f880f1031a015457185a9147a28742ff81a907ee08740818a59117d040e044818d0a760724003882280a71434078818d08fa07f4212850d0bfe180c3028a3d15362874571884d00a6095452c821d0a7621fa016c0b101e2063401681031122123444b4103820606be02a85b4805b040c044807b078e00b4447407b87e2143420f807b02e70154120407b8c0a28742ff807b109a0cb453341038a1a0fc423e8089005a223c4268891078e120c02984230bfe18142cc8a1d050e29640c28882811314b42948102805b01540448a3d0bfe16a450e850d07e20fdc10e8241010a001c55283c5005a05cc0e581c9104506162068119117103c60d681ab031a201c3fb87f10a1a03c40c2816f101a10341978800830b063450d8a3d0bfe169c2bc850d07ea107c1cd81c482df14b4294847d08fe202c081c1cb137903c60c681ab02320c6c3ff40b1835a099412381ab031a14ac05880f1100e1fdc3f8880f07ea0c242088a3d023213ec2ff87ff0a0a15a2078c28f0a5a09ac1b0835b029a03c4426889500a6104441e811907d221fc170889281e3015407883ed0822061447140f180aa0a3c296852b029a04641e183c507d203c40b781030a0505be479851302f1040e02a852b06c20d9419f810309f503c645e82e111c102c60d68265048e06ac0c680b102320c5429580f1100e1fdc40787ff09f60f2c081c50502f103c607881af02dd03c6295885910ba215442981030a0613ec1938505055e2a7407841af835e14f418488c6835f14ac2d385a9047e28745338085064e00d428188c082df14ac4458883112a21fc27d83cb006a141451340b183560c540d6818d07da05bc44587f7109a220c0d780b10ae906be0038085102e00c40e488371232224c2f185ff01631664058416f87da06ac18a81ad031a05bc20588e3101e061642e83090b5228f450e85ff000e02142f18825006223cc0e48919108505be0d58315035a0994123841706c20d9419e818d07da280451e85ff035a13f40b7818483530f1c23f841e830b0fb40c688c70bc6234c28c88ce82df06342e7416990f6214444f832f1161056645a850d11ed0466296852b029a0a341f583c282070fcc1fa888281e30f2c4ee40c787ea108a05fc3f50309028e22380828103165c2fc8067862628fa024c4b50c26176a022c93f032a063c484400d8a3a003402282c51229011628e8045131a014c0338925005e012404080c91409012628e8045131a01244fd832b00a60732033c51d008a263402489fb0656014c03380a3126e160454040a380ce14740068045131a01244fd832b00a610dc051833713a5028e3a685cd0af6028c04a89ac80cf14740068a05008e01144c6804913f60cac28d8a110182031c49b833713a60b543a68a0d0b8a0f3c5448437012a26544d681bf006606440ac4049857e0032022c00d0a3a011415f89fa808b146c28e8a11008a0c3c07840458a3a01244e980450bd61842024c1a902310116006851b0a3a284421784050a0a147c02285cd09c1011602b857d009224dc50280c700ce249405189ad035a0112051c03312ed02560e482d080cf031c0178067012a06340c889ad13420b42024c06d0afa0a340988049031a06444d680d9029a0b44026815b140a06fc0e48171141a249410e83cf019200bc25a80a30932024c1e18561017d012602b804881e304744b04049823a186c4b0400d8a3a27c428d8a1102d2245456b85c10af600d4502800d131a014c0428081031a031c0648937124a0cdc4e98191135a01160e4881a801b147450289f10a3628440b4891515ae17042bd8035085e1014271850502060b2421b82a7051e04644e98055001a283c1728937018e0202006c05513e2284456b85bd0c2a17742c485b9147a00d41ea830b11660fec0d789ad029a011410e84b5074a126424e83c3001a2584024822d044e1f840b7400d84a603c41a9836f001a0e0c16785d70661011619480450396)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec272846d090a159a0afc1f900dd05760f4806e82b704ac32b4159827205641da83bb077e0ebc026806f03d2008c282828f11fe13e20acc505025601bc1da83af03f207a421c86650d0a106c1408a34825707fc03741198d5206440cf89ea820706840ce890881ab1564219852480df0504026828d051e01bc2e3404d809a006404a40bf870a1522026c103051a02fc08c888100aa040c35a834b009a035208cc103090e2052053c0a714f1045e13b854682070eec1da847b022e040c1478019051a0b240478146820705040814117851e0e3c05e82ea820707a41dd83af051a01bc078c2d905b60e0423440d580aa1afa065c47b05d902fe1c080be812b1a7c04a82810aa605fa03fc4c704ee08e203dc38d0b3d009e00c869f00fe0e043534019828601ec00c828d004e0de416b80d505b102fe14688ea80f70e2405f839706f60a3c17580cb00f502fe147828d059220541da83af01e2153405f40f180f60e2414782eb01970ed41dd847b017a015432f40c9870e0cf2063c0550d4d025602a86ba81130dec1c3839680f70e244a2405580fe015403d86ad141602bc04a407f81120a341ba838500fe0e4a05fc091087101ee1bc807a81130a3414780890592023c03d8379012a282c02a86ac812b1904027868e81130e14044407f80fe17ba044c28d051e0b1c1648089012a10cc02a80c7017e1ada063c3450d6202fe179808f0c79025604480bf00aa025205fc34506961ae204ac6ab06921aca044c28d012a02fc04485970bf2200c52040bf851a0a3c16383bf052202bc31d82f30d6210cc4ef8811092a02c608a860e815f0a34147808f0591025604080898c5e0a444ef8923102101fe2cb85f907de1fb404f887280f70a3422a82d90886015e04f83d880ab0a34148837d063a220416c84ab0886032a029c44706da14ca028c51303c500d6278833a800700d4001404d88662052001c00306b60b6402882d6806b000c1ad815b0063025416e40038346000a017c52b082613e2016c5930255000e018800300a606b4445802d0a0a015c4718035009a00bc03f807b108100be0c688e315c616a450e81c9103e00bc336403580ae22f401a818d11c62b8c2d48a1d00aa021203fc9190a4501ee25383f711c20874476405780f622f408c840b11be0d8402b814d06b614b4135828d107a231c0c6817680f700d403f866d0aee29a404488dd07a201ea044c1cb12320a5c420407f91c20f5403dc03500aa063414c405787d622f402a818d02ea00d44ff402d835a014c0018031005a0634296852b029a01fc08c88bd050a015c14783c3078a0f941f4816111ba238403d833909f101ee445814b0a52099412488e307fe2b8c284849b06321f3c3c18445074d015e0d6800300fe222c0c688c700f614ac27c832700ad01fe00181ad1116063403d84110b9e231a03dc003035a222c0298031031a099412488e315c6169c54d807b03e6143c3cc407b831a14ac294808911ba01ec28488e104a2057203dc5290f9a1f3c223878311ca07e42af405b8aba05142af40578b961d32029c003035606b44034003806200b40d5818d0006014c3fb87ff07ea0f2c02b880100f6000402d87ef00fe203c28681d3083e05bc172880c80ff06342958339082213e42828a5c80f70fd40c680af055217fa02bc0af00c616fa029c003031a02c402980570c0e0fcc03d807f084901ee02b85be80a702c40018031031a053403d887f00aa014c5718a3d0bfe0fd42da807f954a11f404488be80a7014c1e2817880f702c40c683cb00f629a43008425018e11f4044888f0906221a03dc18d006202c403f83cb00f6287430280c7017d01ee0c68031016201fc03d80bf95ae224a03fc3cb006a063403f83f11142108a03fc3e9079614b4295826b06c20d6c0a680bf051e0f0c41e83ed0846181450e807e817f0f2c01a8883018e181450e866c8163145c018407f912a01ee02a8a5880a714b4135836106b6230445b828f1079000e00182a7083206ac165400382320fb41f5828d035600c40c6852d04d60d841ad8265029a000c3fb8801029620f42068249101e2034286816f1026014c044869710160f1c21d81a90c0217ec27482bb0f8d014e08c83ed035606340fe84930a76202c10e81a9022e180a001c07b0006232c044849311a5000e03d803100a60fac146852d04d60d841ad814d107a000c0e580890a76124c10e8159112e0fdc47b4003911e06bc001407b831a00c4029807f023210341b083eb029a0a341ad852d04d620f41e383ed0162143403d841f112217fc21d860908dd02c61e3889500aa02fa03fc03100a6220c058868c80f714345178ae280a7046423e808900a6220c4658055078e11fc466840b04822342029c11907d60a34296826b06c20d6c0a6883d081a014c478847f0005014e08c840d00a623a444883c702e5014e23f848111b100c60d587fb10f600c444d811900a6227c203840d114a22b403d8119080e229403f80b18bfe28f42ef407f8232101c03f88a480a7014c0d688a480a700c444d811903561fec43d8055031a014c2df807f8d1a22a404484931169014e1f6847d011222a423f88ad081622c428585bf154900c6018889f035a22940d587fb031a0a6a018c52d0a5605341478031114a0f844e4403190f6053401681ab0ff6015401888b107fe) (ReplayFast.packedGroup 6 0x1ba0b4c16903a61a720bac28b051205d20e9c16903a507d6255850083c7118c1ca41d3827219520b9c37d02e5006617d819f138200641e941bf837e19420e2c2bd092906fe1a5865883770acc05541b58ca60d1432841af94560b1c14f80de832702cc13f4191952e0bfc05c413d8cba04f4322417594820dd42b54173873a0bec0948127018e044c15e83d6818f031c498802a82df13d4324416d9012110c02bc05707a505a60a2813b0c990586221880882bf09bc49a415d842220bc06586f882a7281c48b819513d50546227806e829f0e24174414d85e617da09fc35905b9005e00b81688033005c00c4135802e05d201bc017006d04c600b8172816b005c05a412b802e0aaa08cc01702dd042e00b8134820f005c08340f5802e0582078c01702bd037e00b815c8177005c05d40b9802e02e206cc0170215032e00b812a818f005c07a40af802e031a055c017015d01be00b806e8057005c0154025802e10f420582e70555007e1c08968802f005c1de83b1003e037401281fb01e2005c012801f01b207c406f80ab077a0edc0654025804a198c012801703ea19aa055c2bf09d5009600b80df003e02ac00b8025050204640a181c50ac504660a7814d04c502ae0a6814f0156011602289d3135a064448a40c586ae045a055c0df002d01de0c789ea8053281c4e981931359007e00f802581ba005a00fc077015600a400b814f029a037c012801f05ba122c1ab4077802e00a403b40ab802e080c102866a80ef1234268402981b2005a012c14f029a124c248801f82321aa44d28199138d005e014801703ee11d4325814f02a226e200bc01f004a005c3524025818a04c41c88147002f007c01483bd0762005c012827d03d201dc23480ab05b903160fe80c502721a82062c13105e604fc09c8125003e04c41b68391029e158c3358385072617bc0a98a51044e031444b4153841e007c09883910ac6053413a81b50d1504fe01481e703de19cc099c385014504c600f8131050206ec2b14131837605b2062c18f116900a633d802903c6053c0a9886680530ef41db813f08f600a4140827d03f206bc062813102660bba062c14f023e053408e81d3037e294413180c50ccd06fe0a7814d06ca22d442389c1008a06fc32741e382760ef41db81e3027f00a40ff867c80ef0d6c1ae8a50805300a4318813f04fa0a0400f8017004a081c52880ab00ee209a103c6710d0e0ef41d8814f112e089c45a818f0cc6080423488ef0d0504fe3258029802e00941298029027e18dc339869b01560de447c8362827f049400b8025050209f409f8a51015618fc1038674805300a4129c125003e005c01286430d4a19dc140827d14a202ac103c0a1105100a61c88017004a02ac01481fd002e00940558139040e19cc3fa83630956110c416869910fa12b435141fd827218da014c62d0502082c249848d003e25cc31b82dd05b6038c1ad82c114a200a413d40a385e6028a00fc01f03fa18dc0f7863483fb007c31982530c6e14a414081fc84a7007c13e8636806b0bec1c582bb006908f627f823c82d3153c1398168843313bc10c824a84a30bf454b4249885e1322120c003135d039600180e4846f121c16f42358702133a113c00310ed05ce0ae817283e7076c4f6415984d205620d2c2fb02f5012e2948a28803f07cc0608529003e09e4528897305020c3200fc0c1002e0094055801e8053012c027401f870203040f9801f12e60694493838f0a520da401483c1044e0f4c1834227877a0edc419847b1021082617983850bed07162948a510a72247a0d2c227003f14a4139828114a20f6c00f81ef034a209a00fc0c10a5209cc52885530412024400f40c5908a21d410f88b2803f03040e2801f0189089e0f98a8483fb0f6c52840978562025a0f9c5bb0276155432541e388f6007c21341c5824a14a40e241d382a6053413a8234839b12ac3b841c584e629420dfc0ef0ccd06ee0a281ba836b17e42cb81b4837704ec32541b5897e20aa0d7c14f02a6091a0d6c115064906ae10f853f095106a628e8438834b028433041a389a60c82067c0cf0b0a0e4a0cfc38b1061061e0dd85a4830b0f74536417b856212520bcc37b031105b60b6863e82ef16ac3054175811a022c01540978b86277a021c2f50ba2187200cc0970086006201bc43d081a01ba00cc019006d05ce00c8236816b006405a416f803216c209ac0190269041e00c810682d300643344161803211e20afc01908e1057600c81a48177006405d40b9803202e20adc0190c31056600c826682170064085412b80321a4a07ac01901e9031e00c8448815f00642254095803206d2037c019078500ae00c802a80bb12442bf40558086254201ec03d132901360018055009a219202ac003033a065c430404d833a064c43d40278a56263a011c26104ba08d2010c49f144500660578021004614a400c8147024a009c4b14023818e00860a0802100de0a3402a864708ce1c5a010c13900de07a400c809500420e14095804d07760ed41d7828f077e008c34282f306de015434483930a9e01d42f7893b0d02165c08b87970cf1008632d815d02b214140958019012a0eec1da83af00420efc0af8439030e04e4011828106de19940ad8385009a0a3c141828d05e6106c1c98a33142a28844a189eb0be20fec02e814b0ae2)) (q (ReplayFast.packedGroup 6 0x10e42048405045d02be09b81410e89022e06e83d28103118405a407b81e603e4015404b8366012a016c02d0ba901e60dc893480ef098412e8238801b161c0064051845a085a01bc54b015d00d629582508043145c0104007800e0732019c51b030900860ce81aa80270674028400d93aa00da003c07b03d201ec0ff800d04ea0e2c00387eb030604541eb4007835e00340098007034a008408f8152802706bc1c5800d006a092403b8032800f001c03d813904ea1b02006c275001a01ec1388183022a060c3f5819913360d02006c1af001a001c13a8013056200840a98029023e02341a0881113aa2ab43f98170801b06bc186800704ea01ec0d786d904e201e408f817b06b20d9c408800d01360b1416b407987160ac4515800704ea01ec09c86d902a6011410381cb038610fc235816909c602fc36680810dad008613a83331021004e36e834b0db50036293802900420fa400687e0800f01ec0f482751022067c0ab80ad056201ec0ff81af000e04e40b98079011625b40098587019e00a40e582dd06b205ec05889de802717f400941c58226071204ac095068106560ca8438836f040c48b409b887a100c04d419987160d0419e82050486104c1b3889c832b0adc202834082e70b2c16483df0b5d042e244881082030eb452a4095860213ea042c38b02e500fe3a98a4b0ea9001e03d81e9035e0c34003403383a6042c29040218a4a09a4293400d894608a426f4007800e0bec03d81f903fe00fc4ef85f31375001e13d803f071601ec0fc81af056210ac5158021033e089c003800d00270b14032896d05b500361c582b1145610ac113842f00de06dc296827b00f607e40d78271008a0b240e481c705ba0d74136821702d208a40068725002623ec187891a802706544c04007833e02b403d81af03f209ec01f842b004207fc3b480cf056201e4164819f003a004c1c58a2b0856089c217806f036e07fc0fc850504e205a42f9800d006607240e382dd043a0d7412c82170b662874003891d061e24aa019c079064e025418a81230202087412c85ad0b66166450e8a81010a00cc4db4169833e04fe4ef8267027d00860c1884f09ea1be401040d7844e202201fc07b03f206bc29284f50306149c13d81ff04e205a41208153005200fc0e1886b0452067c06b826c82d30ac40cf82cb015a01e406740778a5a05ca014c02900ee065c0ce89a482a7054c0b489150332274a03bc077138d09ee09c807a819f0dbc1c280cf05e61c1213ac1f900f509a61f481d284cf25b403682b884cb074c29241f5840e0b2a0d7c28100f5008627a85210a4a0f7426f83b30042213c10c4081810218ba0d1c37f034502e607e89c2816b0e0405a40a987160ac421981af102101ee1c881470562043c03d834106020c0c408819f081602a405c410994161bf204ac109022607d404a8a2481530d6411380a905b9078e13c84c303c5027604e80a50055098e3d1825f86961e6a12ac6cd04a70d2c36a422788ca114c037409d813a00aa0b4c16902a5085e0018956840f10ac217806e813b025404e420585e21252101c1150df107d608981f48097085c02541fd8e820d2c3a441fb896612b439c41f5821200aa0e6c1b5061a03620dfc139026106d6140813082f315440bc4131826206d43ec40f1894203c20dac1b501b20e0422d82d7037e10cc14f854b073e125c25b80de837f0a7426c41b58fb21f6c09e82f301b204f41c2836f0bee0e4c3c385ef04f2165c1868467039e159418b84c70fa21e5c3da413383e60792007c23f001d036606c813302721d6a099c7df01b303640a2813282eb0f9c26d413381b204c609d874281b305d406c81f7027a04c43f481e90f0104c609e81e902720e1409840d982ea03640da87d9027a1f6c0df81330f0d06fe3ec813d0fb60bcc3ee836d037e1ed452686290b221cd20dfc4d906da09d407e8385072617bc2fc8a3f03ea1efa06cc17501b206d6438814681b305d40a387db027a0364372878681b304943ec813d0fb60bcc1b68385072617bc2cb85f9148228fc07684ab01b21ed41b886f50fa1036606c87be82bb216c2db411984ea0494108810d14061f8408c815c8343117c40441758f3a04e4393416983422442033c29f05ad003e033800e8013019c004416182c20d8a098c71501461d5a005c00b0619038e22e838f024a073c1c0871709420f9c06f81310566038a09ec6ed02721b3a033c13d02ea0dfc0b4836f03f6164c033812d01da215a033c06703fa06d409c8658836b07f40b483490272194a0bac1fd027204f40b4838506de0a2c14485450c5219740ba816f839a28fa09ec06703fa05a409c81be80cf07f40338139027a08140b4816f036904f60fe854f0a4a10ac00b406785120a2c0b4836f070a151431480670fda080a033c169070a0dbc14582890a8a18a403384ab147e080c22181fd0a9e09cc0734067888607f4033854f0d29019e10281fd027a16dc033413d83fa05a41c2836f05160a242a085ef0726151431481fb0b260bcc09e8a3f0626194409b863880cf0a24145816906de0e142a2862903f6164c35780670d7908160fe8169070a0dbc14582890a8a18a40fd859300ea04bc04f890f0407197409c81fd8c9a1a4441f867e83f705a41b7828b05120e141aa40af8ee6141c26380af09e214820e9c4f109da) (ReplayFast.packedGroup 6 0x1cec0aa8708806b008c0e08023006a02cc391405781461e5c3cd403580460e4401a814680a30d2c084400d8c2e00342e14035811600d201bc16d0e3900d601a879b068a067c3ce403580461d04011834502e21d0a017c86914e9008e0178137004600640df402f805e008c092838f006a02ac17481bb101100be1c18139005e00dc02883490fc9014606e883f00ad00de09b83490de100be09c8383004600bc01b80510f86015e0a6877e80a304dc0284037827204dc01b86e900a320fc1054037826e008c36f86f3088e015a017c125071e14a4262802f032215b4262811d0de900be07d82a50645008e011802f02721e6a017c023005e04e43c28385029a21c43ea402f804604dc09c86ea804704dc1a28023037e04e408782b106821e5427a8262804720cc0df401584322214126824b02ae060412d818700de130c44c4003843a028c00a8003005e150a001c037002a000c0a0805102da008a028c583002900de05c8014805f07c400140238fbe0d243f34003872201fc00a80030a86051c46b816501fa133403b80ff04de093c10a8213004500461c983490f220bcc3704003800601fc1c88011028d000e00a807f0722000c03a81468007005426980fd000603fc2d088c900ee08541098165004703d405d8932802b01fc0178713002a00dc1a280230e2900de03f80bf005f00bc00a807f03ee1d040fe8345006e1d0a017c02f00fe00544558023086900be03f81fd03aa050412a8003005e0e140a6873e808b081c29140238ee6131c13b80811352113c0b44015802a01fc01186cd02821d02011c07f002a0d14022814100a21d0c047877303260ac401188a280a305c40ea4045868a0d2c36a813d008a1b22008c14103de0042011c2cb07be03d200ac07f002a008c38983450e2a0114387402380a207dc03f802300a708243b2402386de23f42c9862b0182005402881f700fe0d8c0298443068a158406c877301d6008c15881f480a30304083404589ea080a017c17d02cd000e0018011005e03f404c84d3048a08ea017c00300fe00bc0ea4011802203f402289c301b101160088045069205b437e4011808a000c017839100220362022c051002a03f4001807f038209bc07b8839095601641a4804480b31fd43b34051802a000c03f87110e3609bc1a480f7008b008c06c402f81d6008e1c5808d056202ec175401580fe07f427380bf120a164c31581f7018d00461a4866e800701fc1c88a93000614a400a801101f2051c01783db008a075c028805900f2166c1d14011824604cc00a8003072201fc5498147004600bc00840238a520844038828107b602f200ac003026601fc00a81a3004500be03f844c80471c041a58706802b01fc107828108ae0752008c117002226fc022821300e6046a001c39100fe2a4c001801501fa045c0ea401580fe048c03d80f71072135426080e90186044c017801503ca008c0ac82bb0189005617d80b70029030e008811b137e09840a9407b83aa228c1688175047500be0ee802e80f301e40db891480f301e429a89ac80f3066c08189c6805f0e2c27f81db05e208f2001c39100fe2a4c10881070266000c08e80790df2091c1b2817b005d000e1c8855d042214043138123105e0b4c001811500f612e4252822f13fa2a0c47a80c31166143c337407b8006084426080e900f6057c0ad818b03b2033a03dc36706ba08ca03cc21108b201e403d415389e6278203cc12900f104ce0fb81078722051c03fc13700fd033e20880c480ff20fc03f405984620162062c2f1127608ca05eca8302a501fe03f8139072202f449488710ac6183426580c501ea12ec43e40bd827202f4419892909fa0314067823b02ca03d40d884d8819f20cc09c80e909b103161c78862817b04e4306407f819e131c0628163017a162c1c78929020e01fc26581b9042a03d409940c5819e04e405e820f0a9611d406240cf90e204e41c885651066115c13b8529019d05ce27f82e282e302cc0cf408187520eac0404117833e077c40840cf87020ff4067858a808b054c37b804481d3135426080f4819f04940744095812a0cf2029c75100a61c4a063c0530ec60d2c3a840b5871602d406740bf8e360d2c38940a18e3a028436b40b584d60212051c0a3016a1c7a051c0bf016a045c05181ff02e205041c2836d04de031c1c985ef079a1c82051c17101460504385815d0d89028e0b8870b0e560e1405181410d8905c6455872e82d3074c037842b0a4502fe05a80bf0e59037e1a28006817f02d406f80bf022d04661a480d8817f050405f811903fe1c2a08cc6c506961c943fa84ab0ff102fe362872b0dca02fc3854117816a1c8a06fc0df022e1ecc1a487ae822f045c1a483450b061eaa08bc7ad0696160c3d340df816a037a079c11509ee093420a834081bf1cb439781a306961c92063c6c505e61caa05ac137016a04e43c940b582721b8c0638385016a1e9406f877b02321e5206fc0a302da1e843cd834501521e7205ac385016a22ec3d080dd829a1dea063c7a3018e1e941a5816d0f35031e3d18391018e097a066c2f30199035e01a80d6803300640d240cf81562042063c277018d02ae239803501be02ac1518880818f134c22b89b10ac902fe1a48006816b152c1c08116802b0df40634011802a004408d40b184b6091a038c21100e2))) (q (q (ReplayFast.packedGroup 6 0x24f44968135013a10e2012c04308c214a405680a101b60d9c1808075001a0aec067802501ea026c05183408087030405680af0086028402d40dd815a04a41b440db838a02b4021802301820ac440889df02f60ab40bb840b022a04040394043816a02dc060802f0e9602dc05080b500861d1a06cc0b5016e008c36540a18182124c063401f8142007a06ac703003d0216042801e80af015c00f40d182f2007a027c04f003d006e00d801e8017002c00f40a7814e007a017c02f003d033e0a7801e819b231400f40cb8bca007a064c427003d031e2b7801e818b16ec00f40c38a62007a060c387003d02fe1c4801e817b0ddc00f40b98aae007a05bc145003d02d609d801e8167156c00f40af872e007a056c379003d02ae06d82cc80cf007c1bc846100cd02a600f838905d6077c0a740438e46007c1c483790a5e11f41588811031211dc2af8a2b01ea081c14f80428147047c4eb407194fe108a021c2b1058d00fe53c801f808600fc00f807081430c0c064409d885a123c24481bd00e5005e093802a802300442a8801700e1023e1878a7c80a727d416289ee809703d4408401f827220fc0254017811e030409c801f013a11f400b852f00a50276424804a813329fc20e408f826e007a046c1e109ad015e05d800b00ae053a045c3190bc1022608280808007120c001407b87e6144403d4085809e032203fc51707e601ee04085ed055d01e63a0814500f101461bf8050807b034401e4007800e08aa039c029025501ae011820c80b310140d44057860a03d2028c4bd1009003600680f50c2d001e046837b000d013e1ac835e808b02ec04e4007800e007a01fc073027201fa00fc0590109006e2a88088802f01ec00b8045007e049406080e3071e006c48582ef091a007a01fc0170182011401f807a802f005c02b80170282014200bc0450aa6005c0424045808a01ac41f804e80a7001c02940118022022c3bc408d86f6005a045c52f00221dd4259876c80170de4005401b81c6006a03ac46102a1014e02980751416015a021c043050207dc046405982720162021c1390115000e0018042811b000c0bf408b80061ca2042c0030ddd020e001834c8103000c1a8407f80061f0203dc0030f9501e6001874e80eb000c3e9407380061cf2038c0030e8901ae001875c80b3000c368405780061f8a029c0030f6d014600186fa809f000c3d8404b80061e7a022c0030f9100de42c832b118d00be1bd854d072d00a6295852d00dd008e0a18017800602ba00ac29d101214dc18e401180221ddc257876a802312b4258876e80170e241b44007809e000e003800303d2002c008816d00a2001c01480148023001c3a5883f0f89002e0118017001600440018a17002b01441a287bc8023005c005800304f200441bf8317098a078c22880cb0c420112008c007000607b4028834500220dbc1c286eb0faa0e0418681cf05e614641c981110bde165c3a0812d021a03b400a8123011a0272005c0510692000c003802f03da002a011c023000d00a641f831e804707a400140078046001c0d080028047014401b8139068a1e6a003c04b00a6001c01b802300160e143d2836f0f420bcc1c980830bde110c2cb8028800f030402b8059000d015e1b7838505e60e4c2f7859700ad01661a287a880a7005c3714051802e001a005c3910015012e09c8037802e00dc0358002807f154c0a340378e56001c1c180370d8a0bcc01f836f07261cbc2f785970bf205bc096403f8006285c1a4872c806f001c1a28724806b119c404402f8fae037c001402986de04b4097829d01da027c0174007800e000a00dc381071e242c0784017828204dc00181eb0e450046093804a8007004400b8023000600da008c0170046000c29480850e2a000c00b803500ea0dbc0398553070a00442f7859710f204ba001c03f006a08040298003002e05ac01f807300a200d4011816d01421d9c38480590ab210cc49080d50052006c0fb862280a701cc01f8035002e154c05a811880a300d42a9803f802e008c039803f00a21b4c0b0876480a3005c011803f00e60e140a6816d0dad00fe01a8017004601d401f876306921cfc0388756807f00d4039802300a2008c01a801700e6000c0b5838500ea00fc139814d0d8e1b043128235069204f44e1811d032901461c281ef029a1b1201fc385029a1b5200bc01700461c4c00b803f004600d4001870d1416154c38e403f8046005c38c8023002e000c386836b00e61b0c17987970b2e17bc39a401780a2005c03980350046000c366836f0e6624142cb85930bde18ac01f80530aa61d42029c2f30e69014600b8073006a008c02886cd0eaa05740294051806a154c00b80510046014e104875080a3005c03980230d99005e029801700a201e403d83710c5215cc482407b802e014c011834b0ecd01e6011800300f207ec3fa407980060d2c3dd4051802e000c029807300a1014e029801700e60d1405480d880a3014403f40538006008c039801700f601e40118a0b00a501ee36b8a0b0d8d005e01a8553002e008c03d834b0ec501ee03d8023002e0334056819f03a901fe1a586e680f7005c039802304a5005e0398017004608241a2875705620d0c39f407984121cda00bc0350a9e09cc00b89e301ce113c2158265068a04f2039c141006901c608a81a480b3) (ReplayFast.packedGroup 5 0xc004811f0122009c160849506020d6406a82c5003e048405b8327035a02c409a8025010a024c007862709ba0e54002855f12b225344ad819d0021003e16880a505b90016058862709ba003c1f98021003625d2000c003023e024401382c1092a0c041b3836506820354162801f0082048405a832701ca01a40b9886d00560d0c0dc80250126021c11d80330a2e0fcc04085d90b320abc000806100260084002897d12f6120c1e4802c8027251c009894a80670c9c007897112a614541108738801f003c4bc89c500c2038428a8088801f087c00789990063145418787b8801f0184070800e8037018412b4003823e009c160801f026a024c004849506ce0b141a0829302420c9c0018053139e257c4c580e501c201844d5800f80fa052401c800e8007047c04880270582007c09a8009092a0c041b3836506820354090800313962574072817310da269c1a181b9010e08ec4fc8511061e08943dc4003823e009c1608025003e04d4004849506ce0d641a080030826030414f8073034e06f2001c97f139a27440308002801300c4021840100c6052c08f80230122009c160849506b20354162801f0682048405b8327026a0abc01285c5003600244c5401b864e100403182af0b92177404082c500f61414031829f0186029400d8a090006262200dc01b14d9002604982c512be0384004803905ba013c4d5403180861004031811f0046024401382c1092a0d64162801f024202dc1938135055e00942e485cd047e177418c80810a0a145428b80330a7a01f40c7803112a500ce160849506b20354162834113320f9c01940438086009c08f809105820b1400f8121064e04d4012804b1322264c28b83f5032e0f1c03880808097024c0a5849506b20b14193805f00962594070807d0b1e002401c82dd1366013e05282d08097145c184808b0101010e08f80230122009c160849506b2007c1a080d50526048405b832712ba014c1fa8135004a02144f989f7078e120c01689f907ce1464019c2dd14da029400dc01b041d00b618785110132020a013c0250195005e06080dd002e2b42003c0430f12010c01680eb00320094060804f0096101401389e5106a02540038032809702d4011802501820cec1808097009604fa019c091022600cc164404f808600b400c801b01d600940608429012a00a408f8113059200cc19d8367009e0c04046848900de01dc21f403381820cd4019823b01ba2a62021c02d018204741a08405012900b600c8025016a045424a808506820be41ac836700860484164829305ba042c2af80070956027c076807906e600b4188404381e6045407580c10f12)) (q (ReplayFast.packedGroup 4 0x33406280ad031a002c16e83e3007e003c1658403054200a402b809a801f031401180ad031a006c00582dd004a06d401f83e3016e0024066800f058a047c020801d00ae01aa00ec04d006d002e066800b01960b240e8803c801702d401180cd00160b2c03280a912d9002e01180cd1202011c05a8009019e02fc1ef840300b200a406b800b00ae161c00e8267060d006e06680ad031a049c01d844305ba032c02380bb001202dc0354013853e00a2007c18d001e1fac05f81f2801f03340ab80ce8013003c00980b7001202d4068874b068e05b43a04013816a02dc3a44009801202dc008c0230261003e05c80c480130304004810b018d00260008a18800b032c01f80a701a608dc0644003817e02ba000c091004e047c16080d5003e04d401280050002000c004849506020d9c1b282c506820484193800f02e621b41a181b9010e08ec00889b3129e26d428b808e802300444b28a1f043e00c2008c517004206744b382210ed9003e4ec8955133e145c2548a8b0101001616880a5018500061938121023e009c16082c50012000c000800f000a12541808341004a0214008898500360e641d083f913ce183c220850513d20204111830f0091004628b83f3010217642c685990c0a0abc03089830b2a261a007c94912b2018403f40058002) (q (ReplayFast.packedGroup 3 0x4c00082b1000e2862009c5050009003e1b9812d081e0c42002c0b500090026004855e800b02dc0048747016e00140078748800b1d2c06c86e50e22001437f81e70e45003600480c507a6019c404829d006a004c29b8051064601540064013817a0052003c0b7000d003e05f802e801702fc17580ad1432228c150817b10de10140368013002d001600582b5031a02fc0058005018a02b4159829f05420024011828100d6083c00783b9125e01cc250821b0089003e03782270ac10016056818d01960b6400280ab001202dc2bf4005831a02b416c80cb0016031405f8407091e17d401780b3000a0172005c01b019e) (ReplayFast.packedGroup 1 0x16a02dc00280030032000403c82b1000e228c005873105260be425880ef001d000e0098005016e02b40088003001200341a38078800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17563 : (runProg 6 (evenMask 217) (s17563,get4 s17563 0) p17563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s17563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5996,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1245 88),(R (R Z7709 u92 92) u104 104),(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u49 Z2591 49),Z3794⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z6414,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u88 (R u80 Z1652 80) 88),Z2846,(R Z4396 u23 23)⟩,⟨⟨(R Z510 u78 78),Z6793,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u109 Z2121 109),(R Z3050 u127 127),(R Z5201 u15 15)⟩,⟨⟨Z980,Z7323,Z980,Z980⟩,(R u109 (R u102 Z2363 102) 109),Z3385,(R Z5449 u27 27)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,(R Z7786 u64 64),Z1322,Z1322⟩,(R Z2651 u36 36),Z3866⟩,⟨⟨(R u14 Z261 14),(R (R Z6504 u92 92) u104 104),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u102 (R u100 Z1751 100) 102),(R u113 Z2927 113),(R Z4538 u32 32)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6958 u64 64),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R Z2185 u108 108),(R (R Z3101 u92 92) u108 108),(R (R (R Z5223 u15 15) u23 23) u27 27)⟩,⟨⟨Z1009,(R Z7493 u104 104),Z1009,Z1009⟩,(R u49 Z2496 49),Z3498,(R (R Z5538 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6212,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1400,(R Z2731 u101 101),Z4032⟩,⟨⟨Z353,Z6564,Z353,Z353⟩,(R u100 Z1848 100),Z2982,(R Z4768 u15 15)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z7150 u104 104),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R Z2239 u108 108),Z3207,(R (R Z5261 u15 15) u32 32)⟩,⟨⟨Z1114,(R Z7544 u104 104),Z1114,Z1114⟩,(R u113 Z2519 113),Z3641,(R (R Z5658 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6352,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1493 93),(R u102 Z2777 102),Z4254⟩,⟨⟨(R u1 Z408 1),Z6664,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u103 Z2020 103),Z2998,Z4810⟩,⟨⟨Z922,(R (R Z7247 u64 64) u92 92),Z922,Z922⟩,(R u109 Z2320 109),(R Z3313 u127 127),(R Z5305 u15 15)⟩,⟨⟨Z1186,(R Z7609 u104 104),Z1186,Z1186⟩,(R u113 Z2552 113),Z3732,(R Z5743 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6010,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1250 88),(R Z7724 u92 92),(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R u113 Z2605 113),Z3818⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z6426,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,(R u49 (R u1 Z1678 1) 49),Z2871,(R Z4416 u23 23)⟩,⟨⟨(R u76 Z542 76),(R Z6805 u64 64),(R u76 Z542 76),(R u76 Z542 76)⟩,Z2136,Z3056,(R Z5206 u15 15)⟩,⟨⟨Z986,(R (R Z7345 u92 92) u104 104),Z986,Z986⟩,(R u109 (R u103 Z2410 103) 109),Z3417,(R Z5459 u32 32)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6100 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1342,(R Z7805 u104 104),Z1342,Z1342⟩,(R u100 Z2660 100),Z3878⟩,⟨⟨(R u102 Z292 102),(R Z6516 u92 92),(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R Z1787 u36 36) u39 39),Z2942,Z4650⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7029,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u44 Z2197 44),(R u109 (R u93 Z3141 93) 109),(R (R Z5230 u15 15) u23 23)⟩,⟨⟨(R u88 Z1022 88),(R (R Z7514 u92 92) u104 104),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u113 Z2506 113),Z3505,(R Z5568 u23 23)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6238,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1408 u92 92) u95 95),Z2762,(R (R Z4207 u15 15) u27 27)⟩,⟨⟨Z366,Z6582,Z366,Z366⟩,(R (R (R u100 Z1866 100) u104 104) u108 108),Z2986,(R (R Z4772 u15 15) u27 27)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7175,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u44 Z2248 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5265 u15 15) u32 32)⟩,⟨⟨(R u88 Z1133 88),Z7559,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u49 Z2524 49),Z3647,(R Z5698 u27 27)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6366,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1497 93),Z2782,(R Z4266 u27 27)⟩,⟨⟨(R u65 Z447 65),Z6676,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R u63 Z3011 63),(R Z4845 u27 27)⟩,⟨⟨Z927,(R Z7266 u104 104),Z927,Z927⟩,(R u109 (R Z2328 u101 101) 109),Z3320,(R Z5333 u23 23)⟩,⟨⟨(R u88 Z1229 88),Z7620,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u113 Z2557 113),Z3739,Z5853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6026 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),(R (R Z7731 u64 64) u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2615 113),Z3842⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z6436,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u113 (R u65 Z1705 65) 113),(R u88 Z2879 88),(R (R Z4471 u27 27) u32 32)⟩,⟨⟨(R u76 Z546 76),(R Z6817 u64 64),(R u76 Z546 76),(R u76 Z546 76)⟩,Z2161,(R u44 Z3066 44),(R (R Z5211 u15 15) u32 32)⟩,⟨⟨Z992,Z7364,Z992,Z992⟩,Z2435,Z3427,Z5503⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6166 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1352,Z7835,Z1352,Z1352⟩,Z2669,(R Z3982 u15 15)⟩,⟨⟨(R (R (R Z326 u15 15) u23 23) u39 39),(R Z6528 u92 92),(R (R (R Z326 u15 15) u23 23) u39 39),(R (R (R Z326 u15 15) u23 23) u39 39)⟩,(R u103 (R u100 Z1796 100) 103),Z2962,Z4660⟩,⟨⟨(R u80 Z755 80),(R Z7087 u104 104),(R u80 Z755 80),(R u80 Z755 80)⟩,Z2215,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R Z5236 u15 15) u32 32)⟩,⟨⟨(R Z1039 u92 92),(R Z7531 u104 104),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u113 Z2510 113),Z3585,(R Z5577 u23 23)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6252 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1434 u12 12) u27 27) u32 32),Z2769,(R Z4227 u15 15)⟩,⟨⟨Z380,Z6596,Z380,Z380⟩,(R u102 Z1967 102),Z2990,(R Z4779 u15 15)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7207 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u44 (R (R Z2267 u12 12) u36 36) 44),Z3304,(R Z5294 u15 15)⟩,⟨⟨(R u88 Z1137 88),(R Z7583 u92 92),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u49 Z2528 49),Z3689,(R Z5732 u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6378,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1528 93),(R u103 Z2816 103),(R Z4314 u23 23)⟩,⟨⟨(R Z483 u12 12),Z6696,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u103 (R Z2029 u101 101) 103),Z3033,(R Z4856 u32 32)⟩,⟨⟨Z933,Z7280,Z933,Z933⟩,(R u45 Z2335 45),Z3335,(R Z5358 u27 27)⟩,⟨⟨(R u88 Z1233 88),(R (R Z7696 u64 64) u92 92),(R u88 Z1233 88),(R u88 Z1233 88)⟩,(R u49 Z2577 49),Z3761,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6060 u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),(R Z7770 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2628,Z3855⟩,⟨⟨(R u65 Z226 65),(R Z6494 u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1735 u36 36) u38 38),Z2893,(R Z4526 u32 32)⟩,⟨⟨Z557,Z6876,Z557,Z557⟩,Z2180,Z3079,(R Z5218 u15 15)⟩,⟨⟨Z999,Z7385,Z999,Z999⟩,(R u49 Z2490 49),Z3456,(R (R Z5529 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6190 u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1356 u92 92),Z7846,(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2676,Z4023⟩,⟨⟨(R u103 Z344 103),(R Z6540 u104 104),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u100 Z1800 100),Z2975,Z4684⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z7129 u104 104),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z2235,Z3199,(R Z5244 u15 15)⟩,⟨⟨(R u93 Z1082 93),(R Z7540 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u113 Z2515 113),Z3632,Z5635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6272,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1439 u12 12) u32 32),Z2773,(R Z4243 u15 15)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R Z6612 u104 104),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,(R (R u102 (R Z1972 u101 101) 102) u104 104),Z2994,(R Z4785 u23 23)⟩,⟨⟨Z906,Z7221,Z906,Z906⟩,(R u109 Z2314 109),Z3308,(R Z5300 u15 15)⟩,⟨⟨(R u88 Z1177 88),Z7599,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u49 Z2532 49),Z3725,(R Z5738 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z6406 u92 92),Z141,Z141⟩,(R u93 Z1535 93),(R u103 Z2832 103),(R Z4372 u23 23)⟩,⟨⟨(R u76 Z499 76),(R Z6730 u64 64),(R u76 Z499 76),(R u76 Z499 76)⟩,Z2083,(R Z3046 u127 127),Z4895⟩,⟨⟨(R Z960 u27 27),Z7314,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 (R u102 Z2357 102) 109),Z3357,Z5415⟩,⟨⟨(R u88 Z1238 88),(R Z7702 u92 92),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u49 Z2587 49),Z3765,(R Z5986 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5998 u104 104),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1246 88),(R (R Z7710 u92 92) u104 104),(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u113 Z2602 113),Z3797⟩,⟨⟨(R Z164 u36 36),Z6416,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1659,Z2852,(R Z4406 u23 23)⟩,⟨⟨Z512,(R Z6795 u92 92),Z512,Z512⟩,(R u109 Z2122 109),(R Z3051 u127 127),(R Z5203 u15 15)⟩,⟨⟨Z983,(R Z7324 u104 104),Z983,Z983⟩,(R u45 Z2383 45),Z3393,(R Z5451 u27 27)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,Z7789,Z1323,Z1323⟩,(R Z2652 u36 36),Z3868⟩,⟨⟨(R Z270 u38 38),(R Z6510 u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u102 Z1755 102),(R u113 Z2928 113),(R Z4542 u32 32)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6970 u64 64),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z2186 u108 108),(R (R Z3102 u92 92) u108 108),(R (R (R Z5224 u15 15) u23 23) u32 32)⟩,⟨⟨(R u88 Z1016 88),Z7495,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u49 Z2497 49),Z3500,(R (R Z5539 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6228,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1401,Z2734,Z4042⟩,⟨⟨Z354,(R Z6570 u104 104),Z354,Z354⟩,(R u100 Z1854 100),Z2983,(R Z4769 u15 15)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z7162 u64 64),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,(R Z2240 u108 108),Z3208,(R (R Z5262 u15 15) u32 32)⟩,⟨⟨(R u88 Z1122 88),(R (R Z7545 u64 64) u104 104),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u113 Z2521 113),Z3642,(R (R Z5659 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6358 u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1494 93),Z2778,(R Z4258 u23 23)⟩,⟨⟨(R u65 Z434 65),Z6668,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u103 Z2021 103),Z2999,(R (R Z4815 u23 23) u32 32)⟩,⟨⟨Z923,(R Z7257 u104 104),Z923,Z923⟩,(R u109 Z2321 109),(R Z3314 u127 127),(R Z5307 u15 15)⟩,⟨⟨Z1193,(R Z7610 u104 104),Z1193,Z1193⟩,(R u113 Z2554 113),Z3733,(R Z5745 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6012,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1251 88),(R Z7725 u92 92),(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u113 Z2612 113),Z3823⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z6428,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u49 (R u1 Z1679 1) 49),(R u88 Z2873 88),(R Z4426 u32 32)⟩,⟨⟨(R u76 Z543 76),(R Z6807 u92 92),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u44 Z2150 44),(R u44 Z3060 44),(R (R Z5208 u15 15) u23 23)⟩,⟨⟨Z988,(R Z7347 u92 92),Z988,Z988⟩,(R u109 (R u103 Z2419 103) 109),Z3418,Z5494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6138 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R Z7806 u104 104),Z1343,Z1343⟩,(R u100 Z2662 100),Z3879⟩,⟨⟨(R Z294 u78 78),(R Z6518 u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R Z1788 u36 36) u39 39),Z2946,Z4652⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z7035 u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,(R u44 Z2198 44),(R u109 (R u93 Z3150 93) 109),(R (R Z5231 u15 15) u23 23)⟩,⟨⟨(R u88 Z1027 88),(R Z7516 u92 92),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u113 Z2507 113),Z3506,(R Z5569 u23 23)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6242,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1409 u92 92) u95 95),(R u102 Z2763 102),(R (R Z4210 u15 15) u32 32)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6584,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R (R u100 Z1869 100) u104 104) u108 108),Z2987,(R (R Z4773 u15 15) u32 32)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7185,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u44 Z2254 44),Z3301,(R (R Z5266 u15 15) u32 32)⟩,⟨⟨(R u88 Z1134 88),(R Z7579 u92 92),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u49 Z2525 49),Z3649,(R Z5700 u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6368,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1498 93),Z2787,(R Z4270 u32 32)⟩,⟨⟨Z455,Z6682,Z455,Z455⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z3023 u27 27),(R Z4852 u32 32)⟩,⟨⟨Z930,(R Z7267 u104 104),Z930,Z930⟩,(R u45 Z2330 45),Z3323,Z5345⟩,⟨⟨(R u88 Z1230 88),(R Z7622 u64 64),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u113 Z2558 113),Z3741,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6028 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1286 93),(R (R Z7732 u64 64) u92 92),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2616 113),Z3843⟩,⟨⟨Z194,Z6440,Z194,Z194⟩,Z1712,(R u88 Z2881 88),(R Z4490 u27 27)⟩,⟨⟨(R u76 Z547 76),(R Z6833 u92 92),(R u76 Z547 76),(R u76 Z547 76)⟩,Z2170,Z3067,(R Z5215 u15 15)⟩,⟨⟨Z993,Z7365,Z993,Z993⟩,(R (R Z2459 u16 16) u64 64),Z3430,(R (R Z5510 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6178,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R Z7839 u64 64),Z1353,Z1353⟩,(R u100 Z2671 100),Z3986⟩,⟨⟨(R u103 Z336 103),(R (R Z6530 u64 64) u92 92),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u103 (R u100 Z1797 100) 103),Z2965,Z4664⟩,⟨⟨(R u80 Z757 80),(R Z7099 u104 104),(R u80 Z757 80),(R u80 Z757 80)⟩,Z2229,(R (R (R Z3182 u30 30) u61 61) u64 64),(R Z5240 u15 15)⟩,⟨⟨(R u93 Z1070 93),Z7533,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u113 Z2512 113),Z3586,(R Z5584 u23 23)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6256,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1436 u12 12) u27 27) u32 32),(R u102 Z2770 102),(R Z4231 u15 15)⟩,⟨⟨(R u80 Z381 80),(R Z6600 u64 64),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u102 Z1968 102),Z2991,(R Z4780 u15 15)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7209,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u44 (R (R Z2268 u12 12) u36 36) 44),Z3305,(R Z5295 u15 15)⟩,⟨⟨Z1140,(R (R Z7587 u64 64) u92 92),Z1140,Z1140⟩,(R u49 Z2529 49),Z3691,(R Z5733 u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6382,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1530 93),(R u103 Z2819 103),(R Z4326 u32 32)⟩,⟨⟨(R u76 Z488 76),Z6704,(R u76 Z488 76),(R u76 Z488 76)⟩,Z2050,Z3034,(R Z4857 u32 32)⟩,⟨⟨Z934,Z7285,Z934,Z934⟩,(R u45 (R u14 Z2336 14) 45),Z3337,(R Z5368 u32 32)⟩,⟨⟨(R u88 Z1234 88),(R (R Z7697 u92 92) u104 104),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u49 Z2578 49),Z3762,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6070 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1299 93),(R Z7772 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2646,Z3856⟩,⟨⟨(R u65 Z232 65),(R Z6496 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1736 u36 36),(R u49 Z2895 49),(R Z4534 u32 32)⟩,⟨⟨Z564,(R Z6882 u64 64),Z564,Z564⟩,Z2182,Z3080,(R Z5219 u15 15)⟩,⟨⟨Z1003,Z7390,Z1003,Z1003⟩,(R u49 Z2492 49),Z3458,(R (R Z5535 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6192 u92 92),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1357 u92 92),(R Z7848 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2682 49),Z4024⟩,⟨⟨(R u103 Z345 103),Z6546,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u103 Z1808 103),Z2976,Z4704⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z7137 u104 104),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,(R Z2236 u108 108),Z3200,(R Z5245 u15 15)⟩,⟨⟨(R u93 Z1083 93),(R Z7541 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2516 113),Z3633,Z5650⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6274,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1485 93),(R u102 Z2774 102),(R Z4244 u15 15)⟩,⟨⟨(R u80 Z390 80),Z6654,(R u80 Z390 80),(R u80 Z390 80)⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),Z2995,Z4792⟩,⟨⟨Z907,Z7224,Z907,Z907⟩,(R u109 Z2316 109),Z3309,(R Z5301 u15 15)⟩,⟨⟨(R u88 Z1180 88),(R Z7606 u104 104),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u113 Z2549 113),Z3726,(R Z5739 u32 32)⟩⟩,⟨⟨⟨Z147,(R Z6408 u92 92),Z147,Z147⟩,(R Z1552 u78 78),(R Z2835 u127 127),(R (R Z4374 u23 23) u27 27)⟩,⟨⟨(R u76 Z500 76),(R Z6763 u64 64),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u109 Z2110 109),(R Z3047 u127 127),Z4896⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z7315,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u109 Z2358 109),Z3359,(R (R Z5420 u23 23) u32 32)⟩,⟨⟨(R u88 Z1239 88),(R (R Z7704 u64 64) u92 92),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u49 Z2588 49),Z3767,(R Z5988 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1247 88),(R (R (R Z7711 u64 64) u92 92) u104 104),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u113 Z2603 113),Z3799⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z6418 u104 104),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2866 u24 24) u64 64),(R Z4408 u23 23)⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z6798 u104 104),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,(R u109 Z2128 109),Z3052,(R Z5204 u15 15)⟩,⟨⟨Z984,Z7326,Z984,Z984⟩,(R u63 (R u45 Z2385 45) 63),Z3399,(R Z5457 u32 32)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6096,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,(R Z7803 u104 104),Z1327,Z1327⟩,(R Z2653 u36 36),Z3874⟩,⟨⟨(R u102 Z283 102),(R Z6512 u92 92),(R u102 Z283 102),(R u102 Z283 102)⟩,(R u102 Z1756 102),(R u113 Z2933 113),(R Z4546 u32 32)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6991 u64 64) u92 92),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z2188 u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z5228 u15 15) u23 23)⟩,⟨⟨Z1018,(R Z7500 u64 64),Z1018,Z1018⟩,(R u49 Z2499 49),Z3501,(R (R Z5540 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6230 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1406,Z2743,Z4043⟩,⟨⟨Z357,(R Z6572 u104 104),Z357,Z357⟩,(R u100 Z1860 100),Z2984,(R (R Z4770 u15 15) u23 23)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z7165,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R u44 Z2243 44),Z3209,(R (R Z5263 u15 15) u32 32)⟩,⟨⟨(R u88 Z1124 88),Z7554,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2522,Z3644,(R (R Z5661 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6360 u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1495 93),(R u102 Z2779 102),(R Z4260 u23 23)⟩,⟨⟨(R u65 Z441 65),(R Z6672 u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u103 Z2022 103),(R u63 Z3000 63),Z4831⟩,⟨⟨Z924,Z7259,Z924,Z924⟩,(R u109 Z2323 109),(R Z3315 u127 127),(R Z5308 u15 15)⟩,⟨⟨(R Z1200 u95 95),(R (R Z7611 u64 64) u104 104),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u113 Z2555 113),Z3735,(R Z5747 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6016,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1252 88),(R (R Z7726 u64 64) u92 92),(R u88 Z1252 88),(R u88 Z1252 88)⟩,(R u113 Z2613 113),Z3824⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z6430,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u113 (R u65 Z1695 65) 113),(R u88 Z2875 88),Z4444⟩,⟨⟨(R u76 Z544 76),Z6809,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u44 Z2151 44),Z3061,(R Z5209 u15 15)⟩,⟨⟨Z989,(R (R Z7352 u64 64) u92 92),Z989,Z989⟩,(R u109 Z2421 109),Z3422,Z5499⟩⟩,⟨⟨⟨Z35,(R Z6140 u104 104),Z35,Z35⟩,⟨Z1350,(R Z7810 u104 104),Z1350,Z1350⟩,(R u100 Z2666 100),Z3881⟩,⟨⟨Z300,(R Z6520 u92 92),Z300,Z300⟩,(R Z1789 u36 36),Z2958,Z4656⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z7045 u104 104),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,(R u44 Z2199 44),(R u109 (R u93 Z3151 93) 109),(R (R Z5232 u15 15) u23 23)⟩,⟨⟨(R u88 Z1028 88),(R (R Z7521 u64 64) u92 92),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u113 Z2508 113),Z3581,(R Z5574 u23 23)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6244,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1411 u92 92) u95 95),Z2764,(R (R Z4211 u15 15) u32 32)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6588,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R u100 Z1870 100) u104 104) u108 108),Z2988,(R Z4777 u15 15)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7202,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u44 (R (R Z2264 u12 12) u36 36) 44),Z3302,(R Z5292 u15 15)⟩,⟨⟨(R u88 Z1135 88),(R (R Z7580 u92 92) u104 104),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u49 Z2526 49),Z3651,(R Z5702 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6370 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u93 Z1499 93) u95 95),(R u63 Z2789 63),Z4298⟩,⟨⟨Z459,Z6684,Z459,Z459⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),Z3028,(R Z4853 u32 32)⟩,⟨⟨Z931,(R Z7268 u104 104),Z931,Z931⟩,(R u45 Z2332 45),Z3324,Z5349⟩,⟨⟨(R u88 Z1231 88),Z7625,(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2575,Z3756,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1287 93),(R Z7758 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2617 113),Z3847⟩,⟨⟨(R u1 Z195 1),Z6444,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1733 u36 36) u38 38),(R u88 Z2884 88),(R Z4492 u27 27)⟩,⟨⟨(R u76 Z548 76),(R (R Z6838 u64 64) u92 92),(R u76 Z548 76),(R u76 Z548 76)⟩,Z2171,(R u44 Z3068 44),(R Z5216 u15 15)⟩,⟨⟨Z997,(R Z7371 u104 104),Z997,Z997⟩,(R u80 Z2477 80),Z3451,(R (R (R Z5521 u23 23) u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6182,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1354 u92 92),(R Z7842 u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u100 Z2673 100),(R Z3994 u23 23)⟩,⟨⟨(R u103 Z341 103),(R (R Z6532 u64 64) u92 92),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u103 (R u100 Z1798 100) 103),Z2970,Z4668⟩,⟨⟨(R Z776 u95 95),(R (R Z7120 u92 92) u104 104),(R Z776 u95 95),(R Z776 u95 95)⟩,Z2231,(R (R Z3183 u30 30) u61 61),(R Z5242 u15 15)⟩,⟨⟨(R u93 Z1076 93),Z7536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u113 Z2513 113),Z3613,(R Z5602 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6260,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1437 u12 12) u27 27),Z2771,(R Z4235 u15 15)⟩,⟨⟨(R u88 Z382 88),(R Z6608 u104 104),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u102 Z1969 102),Z2992,(R Z4781 u15 15)⟩,⟨⟨Z894,Z7218,Z894,Z894⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3306,(R Z5296 u15 15)⟩,⟨⟨Z1146,(R Z7589 u104 104),Z1146,Z1146⟩,(R u49 Z2530 49),Z3715,(R Z5734 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6398 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1531 93),(R u103 Z2823 103),Z4350⟩,⟨⟨(R u76 Z489 76),(R Z6710 u64 64),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R (R Z2051 u36 36) u38 38) u39 39),Z3035,Z4886⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z7307,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,(R u45 (R u14 Z2339 14) 45),Z3351,Z5400⟩,⟨⟨(R u88 Z1235 88),(R Z7699 u92 92),(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R u49 Z2579 49),Z3763,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z7774 u104 104),Z1307,Z1307⟩,(R Z2649 u36 36),Z3857⟩,⟨⟨(R Z244 u101 101),(R Z6498 u92 92),(R Z244 u101 101),(R Z244 u101 101)⟩,(R u102 (R u100 Z1749 100) 102),(R u49 Z2901 49),(R Z4535 u32 32)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z6916 u64 64),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R Z2183 u108 108),Z3083,(R Z5220 u15 15)⟩,⟨⟨Z1004,(R Z7490 u92 92),Z1004,Z1004⟩,(R u49 Z2493 49),Z3489,(R (R Z5536 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6204 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1358,(R u113 Z2708 113),Z4028⟩,⟨⟨(R u103 Z346 103),Z6548,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u103 Z1809 103),Z2978,Z4715⟩,⟨⟨(R u80 Z811 80),(R Z7146 u104 104),(R u80 Z811 80),(R u80 Z811 80)⟩,(R Z2237 u108 108),Z3205,(R (R Z5253 u15 15) u27 27)⟩,⟨⟨(R u93 Z1088 93),(R Z7542 u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u113 Z2517 113),Z3637,(R (R Z5656 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6288,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1486 93),Z2775,(R Z4247 u15 15)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z6656,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,(R (R u102 (R Z1974 u101 101) 102) u104 104),Z2996,Z4796⟩,⟨⟨Z908,(R Z7239 u92 92),Z908,Z908⟩,(R u109 Z2317 109),(R Z3311 u127 127),(R Z5303 u15 15)⟩,⟨⟨(R u88 Z1181 88),(R Z7607 u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u113 Z2550 113),Z3729,(R Z5740 u32 32)⟩⟩,⟨⟨⟨Z153,Z6410,Z153,Z153⟩,(R u88 (R u80 Z1646 80) 88),Z2840,(R (R Z4378 u23 23) u32 32)⟩,⟨⟨(R u76 Z501 76),Z6766,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u109 Z2115 109),(R Z3048 u127 127),Z4901⟩,⟨⟨Z967,Z7317,Z967,Z967⟩,(R u109 (R u102 Z2360 102) 109),Z3380,Z5438⟩,⟨⟨(R u88 Z1240 88),(R (R Z7706 u92 92) u104 104),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u49 Z2589 49),Z3774,Z5990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6008,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1248 88),(R (R Z7722 u64 64) u92 92),(R u88 Z1248 88),(R u88 Z1248 88)⟩,(R u113 Z2604 113),Z3800⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R Z6420 u104 104),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u49 (R u1 Z1675 1) 49),Z2867,(R Z4414 u23 23)⟩,⟨⟨(R u76 Z539 76),Z6800,(R u76 Z539 76),(R u76 Z539 76)⟩,Z2133,Z3054,(R Z5205 u15 15)⟩,⟨⟨Z985,Z7327,Z985,Z985⟩,(R u109 Z2409 109),Z3413,(R Z5458 u32 32)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6098 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,(R Z7804 u104 104),Z1341,Z1341⟩,(R Z2654 u36 36),Z3875⟩,⟨⟨(R u102 Z289 102),(R Z6514 u92 92),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1765,(R u113 Z2934 113),(R Z4548 u32 32)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7026 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2189,(R (R Z3104 u92 92) u108 108),(R (R Z5229 u15 15) u23 23)⟩,⟨⟨(R u88 Z1021 88),(R Z7513 u92 92),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u49 Z2505 49),Z3503,(R Z5566 u23 23)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6232 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1407 u92 92) u95 95),Z2749,Z4044⟩,⟨⟨Z360,Z6580,Z360,Z360⟩,(R (R (R u100 Z1865 100) u104 104) u108 108),Z2985,(R Z4771 u15 15)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z7174,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u44 Z2245 44),(R u63 (R u31 Z3229 31) 63),(R (R Z5264 u15 15) u32 32)⟩,⟨⟨(R u88 Z1132 88),(R Z7556 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u49 Z2523 49),Z3645,(R Z5694 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6362,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1496 93),(R u102 Z2780 102),Z4262⟩,⟨⟨(R u65 Z446 65),Z6674,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u103 Z2023 103),(R u63 Z3005 63),Z4835⟩,⟨⟨Z926,Z7262,Z926,Z926⟩,(R u109 Z2324 109),Z3319,(R Z5310 u15 15)⟩,⟨⟨(R u88 Z1228 88),Z7619,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2556 113),Z3737,(R Z5750 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6024,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1253 88),(R (R Z7729 u64 64) u92 92),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u113 Z2614 113),Z3829⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z6432,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u113 (R u65 Z1701 65) 113),Z2877,Z4452⟩,⟨⟨(R u76 Z545 76),Z6812,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u44 Z2152 44),(R u44 Z3062 44),(R (R Z5210 u15 15) u27 27)⟩,⟨⟨Z991,(R Z7362 u104 104),Z991,Z991⟩,(R u109 (R u103 Z2423 103) 109),Z3424,Z5500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6150,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1351,(R Z7813 u104 104),Z1351,Z1351⟩,(R u100 Z2668 100),Z3882⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z6524 u92 92),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,(R Z1791 u39 39),Z2959,Z4659⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z7060 u104 104),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,Z2209,Z3158,(R (R Z5233 u15 15) u23 23)⟩,⟨⟨(R u88 Z1034 88),(R Z7523 u104 104),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u113 Z2509 113),Z3582,(R Z5575 u23 23)⟩⟩,⟨⟨⟨Z88,(R Z6250 u92 92),Z88,Z88⟩,Z1428,(R u102 Z2768 102),(R Z4226 u15 15)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6592,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R Z1894 u38 38) u39 39),Z2989,(R Z4778 u15 15)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7206,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u44 (R (R Z2266 u12 12) u36 36) 44),Z3303,(R Z5293 u15 15)⟩,⟨⟨(R u88 Z1136 88),(R Z7582 u92 92),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u49 Z2527 49),Z3661,(R Z5705 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6372 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1527 93),(R (R Z2810 u23 23) u39 39),Z4302⟩,⟨⟨(R u14 Z478 14),(R Z6688 u64 64),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),Z3029,(R Z4854 u32 32)⟩,⟨⟨Z932,(R (R Z7271 u64 64) u104 104),Z932,Z932⟩,(R u45 (R u14 Z2333 14) 45),Z3326,Z5350⟩,⟨⟨(R u88 Z1232 88),(R Z7688 u92 92),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u49 Z2576 49),Z3759,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1292 93),Z7761,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2626,Z3854⟩,⟨⟨(R u65 Z221 65),(R Z6448 u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1734 u36 36) u38 38),(R Z2887 u104 104),(R Z4499 u27 27)⟩,⟨⟨Z550,(R Z6873 u64 64),Z550,Z550⟩,Z2179,(R u44 Z3072 44),(R Z5217 u15 15)⟩,⟨⟨Z998,(R Z7373 u104 104),Z998,Z998⟩,(R (R Z2482 u104 104) u108 108),Z3452,(R (R Z5527 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1355 u92 92),Z7844,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u100 Z2674 100),(R Z4006 u32 32)⟩,⟨⟨(R u103 Z342 103),Z6536,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u100 Z1799 100),Z2973,Z4680⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z7127 u64 64) u92 92),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z2232,Z3195,(R Z5243 u15 15)⟩,⟨⟨(R u93 Z1077 93),(R Z7538 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2514 113),Z3620,(R Z5603 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6270,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1438 u12 12) u27 27) u32 32),(R u102 Z2772 102),(R Z4240 u15 15)⟩,⟨⟨(R u88 Z385 88),(R Z6610 u104 104),(R u88 Z385 88),(R u88 Z385 88)⟩,(R (R u102 (R Z1971 u101 101) 102) u104 104),Z2993,(R Z4782 u15 15)⟩,⟨⟨Z904,(R Z7219 u104 104),Z904,Z904⟩,(R u109 Z2313 109),Z3307,(R Z5299 u15 15)⟩,⟨⟨(R u88 Z1175 88),(R Z7597 u104 104),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u49 Z2531 49),Z3719,(R Z5735 u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6400 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1533 93),(R u103 Z2829 103),Z4362⟩,⟨⟨Z495,(R Z6712 u64 64),Z495,Z495⟩,(R (R (R Z2053 u36 36) u38 38) u39 39),Z3045,Z4891⟩,⟨⟨(R Z959 u23 23),(R Z7312 u104 104),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z2356 109),Z3352,Z5401⟩,⟨⟨(R u88 Z1236 88),(R Z7700 u92 92),(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u49 Z2586 49),Z3764,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,Z7784,Z1321,Z1321⟩,Z2650,Z3861⟩,⟨⟨Z247,(R Z6500 u92 92),Z247,Z247⟩,(R u102 (R u100 Z1750 100) 102),(R u113 Z2921 113),(R Z4536 u32 32)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z6951 u104 104),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R Z2184 u108 108),Z3089,(R (R Z5222 u15 15) u23 23)⟩,⟨⟨Z1005,Z7492,Z1005,Z1005⟩,(R u49 Z2494 49),Z3495,(R (R Z5537 u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6210,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1359 u92 92),(R u113 Z2720 113),Z4030⟩,⟨⟨Z347,Z6552,Z347,Z347⟩,(R u100 Z1847 100),Z2979,Z4724⟩,⟨⟨(R u80 Z813 80),(R Z7148 u104 104),(R u80 Z813 80),(R u80 Z813 80)⟩,(R Z2238 u108 108),Z3206,(R (R Z5254 u15 15) u27 27)⟩,⟨⟨Z1095,(R Z7543 u104 104),Z1095,Z1095⟩,(R u113 Z2518 113),Z3639,(R (R Z5657 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6350,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1487 93),(R u102 Z2776 102),(R Z4248 u15 15)⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z6660,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,(R u102 (R Z1975 u101 101) 102),Z2997,(R Z4802 u32 32)⟩,⟨⟨Z920,(R Z7242 u92 92),Z920,Z920⟩,(R u109 Z2318 109),(R Z3312 u127 127),(R Z5304 u15 15)⟩,⟨⟨(R u88 Z1184 88),(R Z7608 u104 104),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u113 Z2551 113),Z3730,(R Z5741 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6412,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u88 Z1647 88),Z2841,(R (R Z4379 u23 23) u32 32)⟩,⟨⟨Z505,Z6770,Z505,Z505⟩,(R u109 Z2116 109),Z3049,(R (R Z5197 u15 15) u32 32)⟩,⟨⟨Z979,(R Z7321 u92 92),Z979,Z979⟩,(R u109 Z2361 109),Z3382,(R (R Z5443 u27 27) u32 32)⟩,⟨⟨(R u88 Z1242 88),(R (R Z7708 u92 92) u104 104),(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u49 Z2590 49),Z3793,Z5992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17563 ok17563)
