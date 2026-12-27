import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 2080563215) (lf 83568118792216) (lf 2080563215) (lf 2080563215)) (node (lf 1581121) (lf 936838890701586468) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8707745989688981749780) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 878296495001272336) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733541) (lf 639048) (lf 15637733541) (lf 15637733541)) (node (lf 1053954476615417994) (lf 140753461534830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 8781713111068560949270) (lf 7315497005) (lf 7315497005))) (node (node (lf 711647915559436422) (lf 107214061240366) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 532527) (lf 9298113870836938735660) (lf 532527) (lf 532527)) (node (lf 5436416017) (lf 8560181037701221892104) (lf 5436416017) (lf 5436416017)) (node (lf 13798700558169410289718) (lf 9002947947960004640806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087250813060) (lf 7084369458605781860368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655861) (lf 698134917183275016) (lf 3825655861) (lf 3825655861)) (node (lf 15034138776) (lf 8781325797102559870990) (lf 15034138776) (lf 15034138776)) (node (lf 3195149) (lf 9076734941847163109446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 6510092313) (lf 117658348077086) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 891813891691561016) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9076843000750429503508) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 138552693194836) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 9002650693891923230728) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7305739405685070168100) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 123158389325902) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 963865983540854830) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 9076861008551869251592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 8560181064089500958776) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 95667712540696) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 698136016963354636) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 1153022669206519822) (lf 1826971) (lf 1826971)) (node (lf 3178785) (lf 9003056057440805912656) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 105564793733166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 140750642700356) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1153011674626949142) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 589891) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 819741998834958366) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 7231799291609604079624) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986913395) (lf 9076689887159191650340) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237388) (lf 105562780467216) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322458773) (lf 7822284277342989189172) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 8560117989505461846028) (lf 14295802005) (lf 14295802005)) (node (lf 17249001663) (lf 1153052358839484472) (lf 17249001663) (lf 17249001663))) (node (node (lf 7896026202252887867526) (lf 7526983234382605828120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 738675560569667598) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 8707908115977032499214) (lf 16980353237) (lf 16980353237)) (node (lf 3506479) (lf 1153051262549065832) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 30239724199943) (lf 138550545711156) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 140751448268880) (lf 57729796874311) (lf 57729796874311)) (node (lf 860261) (lf 1153029266813255702) (lf 860261) (lf 860261))) (node (node (lf 43432789794827) (lf 16912769148) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 9002758780282980319240) (lf 53331750412365) (lf 53331750412365)) (node (lf 134706483601589) (lf 1153056755543883812) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29138736029701) (lf 6715389541134645952528) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407757334) (lf 7896125303430559924288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 9076842996352382992396) (lf 16577650899) (lf 16577650899)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))) (node (node (lf 10268893333) (lf 9297942723055982067736) (lf 10268893333) (lf 10268893333)) (node (lf 16980091053) (lf 1062934734143586324) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 6125057704176870785044) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 999886538786652302) (lf 963853888912998424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1098968479434702884) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 8560181044298291658772) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 107212048023568) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 16912449608) (lf 12416491657) (lf 12416491657)) (node (lf 59928820162573) (lf 5239505895649074839560) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1153052356557783062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 98966985883700) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 368657) (lf 819750794525327406) (lf 368657) (lf 368657)) (node (lf 123159329734800) (lf 1153030365385375752) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781943) (lf 1153049059096592422) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 864770298527350800) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543157) (lf 738675560167014408) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 7305649321597894688782) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 9076843028238220197958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1297089473536049168) (lf 98967589650476) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 55531042054213) (lf 1071957876786708536) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1153052356423565332) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 6715389548831227346974) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 6124985639985762959368) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1153022670682914852) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 6641512492847125954576) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864341) (lf 7896125293534955274286) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1153055654153191432) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 8560226100085774745656) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100615582834823) (lf 10201137176) (lf 100615582834823) (lf 100615582834823)) (node (lf 499763) (lf 747682759690207244) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 8707745986390446866446) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178789) (lf 9003074071839315427408) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 116559910174766) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 1071965573368102982) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 8707610882799672016918) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 1335374) (lf 112711552868493) (lf 112711552868493)) (node (lf 846771849111306380) (lf 963857187447832606) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 8707538817509052563464) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 8781587017975575740452) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 8707745985290935238668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999085758) (lf 8560181070686570725444) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1677910037) (lf 9297870665461944008728) (lf 1677910037) (lf 1677910037)) (node (lf 855787295240175770) (lf 891797947900542990) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338079) (lf 9076861011850404134926) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 9003083094431732973676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 116560447045686) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 1108013062084804712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 9076689879462610255894) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 878296495940796446) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971407) (lf 7084369473998944649260) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 7674674271766769500168) (lf 5436465225) (lf 5436465225)) (node (lf 134705544077493) (lf 7674728331454972461094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645083369476) (lf 774698305979777040) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 112155421147208) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 9076861010750892507148) (lf 16577650887) (lf 16577650887)) (node (lf 3416479) (lf 1153049061109858372) (lf 3416479) (lf 3416479))) (node (node (lf 10268876937) (lf 7527082313574408159256) (lf 10268876937) (lf 10268876937)) (node (lf 4228309023) (lf 891797948437413910) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 8560027921910960783380) (lf 17248821469) (lf 17248821469)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 2080579601) (lf 95668115193886) (lf 2080579601) (lf 2080579601)) (node (lf 140750441922744) (lf 936839992360697894) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 8560226080294565445652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907719) (lf 10201096216) (lf 9731907719) (lf 9731907719)) (node (lf 101166211170440) (lf 123158993305676) (lf 101166211170440) (lf 101166211170440)) (node (lf 100344237589254090412032012) (lf 8707493781512778776584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 7231871364596804927524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973581) (lf 112163272884296) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 9297978763947629002798) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 9002947931467330224136) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986913337) (lf 1153051258119880742) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832446984211) (lf 79170072281104) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 891797947497889800) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 9002749776382260445198) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 9076861042636729712710) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 112161729380396) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 936856485035114564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 6789140491931134230550) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 783713201815928862) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 7674512142180183867400) (lf 130305886822541) (lf 130305886822541)) (node (lf 909417) (lf 8707745998485074772004) (lf 909417) (lf 909417))) (node (node (lf 5435957257) (lf 684626313432203280) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 7896161322331974303790) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 7674512144379207122956) (lf 14295916741) (lf 14295916741)) (node (lf 141304224719037) (lf 9076734934150581715000) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 417819) (lf 936833944040112140) (lf 417819) (lf 417819)) (node (lf 8389402717) (lf 8560181040999756775438) (lf 8389402717) (lf 8389402717)) (node (lf 3309861) (lf 9076870055333542608976) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3277175) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 100067638165556) (lf 15369412773) (lf 15369412773)) (node (lf 126458200121538) (lf 140750776918086) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 9002839852772854530070) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 14227767363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 9298113863140357341214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 7674584199774221926408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 8707908128071660404772) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 6346391609265000529936) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 9298167918430513791028) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 1153030365653811212) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249050849) (lf 9076689904751377694788) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825410071) (lf 7822194189957278826520) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 1071941932995690510) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 6051207677487115059220) (lf 15101321431) (lf 15101321431)) (node (lf 3506487) (lf 1153055660864077932) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 12885491776) (lf 12282290311) (lf 12282290311)) (node (lf 12101424440460528091144) (lf 1099008061853302892) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943787) (lf 8781587010278994346006) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 878297596391964716) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458745999) (lf 7896071249239915102252) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 7674728314962298044424) (lf 53331750395977) (lf 53331750395977)) (node (lf 1103514964915290292) (lf 1153029267886997542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 7084333429808762830864) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7896161338824648720460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 6051198666989325418510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 9003083072441500418116) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 12953575583) (lf 1071941933532561430) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1153012774004375572) (lf 843843) (lf 843843)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 6509813777) (lf 10603790366) (lf 6509813777) (lf 6509813777)) (node (lf 614467) (lf 1098969578946330662) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 9076734914359372414996) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 107212584845336) (lf 10268778629) (lf 10268778629)) (node (lf 127555698213000) (lf 15033172046) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912724082885) (lf 6124958618387998687240) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 8707610890496253411364) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44531361898505) (lf 138551552344136) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 7822284274044454305838) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 9076842994153359736840) (lf 16309199059) (lf 16309199059)) (node (lf 206716105818168) (lf 8560172056890246201400) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 84023517546404981246148614) (lf 1134986279256702992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 1071941932593037320) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 7674593210272011567118) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 1153055658313941062) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 954875284410613892) (lf 1062957274601717828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 12886237248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 810734799580200990) (lf 7315234829) (lf 7315234829)) (node (lf 8707800064226900869260) (lf 1153002877594271752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893009) (lf 8560181053094384680996) (lf 893009) (lf 893009))) (node (node (lf 114908697059465) (lf 94567664025616) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 9298167915131978907694) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 7674584201973245181964) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609204125884) (lf 8781713129760258621496) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 118209782145159) (lf 6641539518842936737816) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 1098963530625744908) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 8707800029585975410702) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 1153056758496673872) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 125905692565637) (lf 12080234548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1062963871671484496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 8560172038198548529174) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 6715398563727063498796) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 1153011673687425032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852433461) (lf 9076861023945032040484) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 711647911196475408) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 100060793208886) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 9002947933666353479692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304157438144) (lf 8781587035567761784900) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759285257) (lf 783709902878392344) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 882790749048438804) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 7674521155976508391444) (lf 14967038111) (lf 14967038111)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 117660629778496) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214667) (lf 1108015258960576620) (lf 5302214667) (lf 5302214667)) (node (lf 7315742797) (lf 8707908120375079010326) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938927759) (lf 107213927071788) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 7896125292435443646508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 9002893888271801679880) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896951) (lf 1153030367398641702) (lf 7986896951) (lf 7986896951))) (node (node (lf 954846693886673028) (lf 810727102596153360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 9298167936022699835476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239449) (lf 6051207674188580175886) (lf 15101239449) (lf 15101239449)) (node (lf 3293449) (lf 8560226107782356140102) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 864774696573861912) (lf 1302683) (lf 1302683)) (node (lf 1564855) (lf 882795697320525860) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 86441664369572064459407374) (lf 918817892102406168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532537) (lf 1044925283906158628) (lf 532537) (lf 532537)) (node (lf 1892547) (lf 9002893894868871446548) (lf 1892547) (lf 1892547))) (node (node (lf 9739988966106397196292) (lf 783715955024183312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 14227767368) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 1108019659154571380) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 9003074039953478221846) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783705509597364358) (lf 95668451000366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 385041) (lf 9298122878036193493036) (lf 385041) (lf 385041)) (node (lf 6510223377) (lf 8707754990291166740488) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 9076734924254977064998) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 819734301850910736) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 698136016694919176) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034122392) (lf 6125057700878335901710) (lf 15034122392) (lf 15034122392)) (node (lf 3244301) (lf 1153035867104346182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6510092305) (lf 123155906297886) (lf 6510092305) (lf 6510092305)) (node (lf 1728707) (lf 936849887965347896) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1153049057888632852) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 11544059948) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745468587) (lf 123159664394326) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 1152999579059339272) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076637231) (lf 7674674287159932289060) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1140957193) (lf 83572547584016) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1135002771931070510) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1153051256106614792) (lf 1744981) (lf 1744981)) (node (lf 68727329366109) (lf 8707755016679445807160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421443301511) (lf 98966247473176) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 698139315498287116) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 7305793436785970806798) (lf 1728715) (lf 1728715)) (node (lf 3211553) (lf 9076843033735778336848) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 11677532206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 936857584546742342) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 7231871356900223533078) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 1597512) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 7305586267904576503816) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 1153030367264423972) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941237384) (lf 9664266256) (lf 114358941237384) (lf 114358941237384)) (node (lf 6936804533563976614036) (lf 8265006135112823734324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 7305793435686459179020) (lf 16443416725) (lf 16443416725)) (node (lf 17248936159) (lf 9076897063737167347768) (lf 17248936159) (lf 17248936159))) (node (node (lf 7896026205551489900678) (lf 711652309242986520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 747682759824424974) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9003056021156922195982) (lf 16980353229) (lf 16980353229)) (node (lf 3178801) (lf 1153052362060709992) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 105565330604086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1062977065811017832) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 7674737329858134196246) (lf 860233) (lf 860233))) (node (node (lf 43433863536651) (lf 16912449603) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957943849737030778894) (lf 7822230229749414133804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465229) (lf 1153012773199069192) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 7674674288259443916838) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46730922074117) (lf 7084324422609508073488) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 954868679756595264) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134423) (lf 1153049057351761932) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 8781695121958818873412) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 6715425574329711493144) (lf 101715094462601) (lf 101715094462601)) (node (lf 1135012671898681516) (lf 1071941933398343700) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321425) (lf 7231862348601457147924) (lf 15101321425) (lf 15101321425)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 999903581552459926) (lf 1008889885857792024) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 828753601303609382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 8707754996888236507156) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277830) (lf 1008895936393117712) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880997) (lf 13690847308) (lf 15637880997) (lf 15637880997)) (node (lf 51132458639373) (lf 6789032397843495747592) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127590605) (lf 1153055655092715542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 1135007169977540662) (lf 1187857) (lf 1187857)) (node (lf 532497) (lf 819750794927980590) (lf 532497) (lf 532497)) (node (lf 14027423888) (lf 8560226073697495678984) (lf 14027423888) (lf 14027423888)) (node (lf 16577650871) (lf 8781713119864653971494) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 7822284257551779889168) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 747682759421771784) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 7674584203072756809742) (lf 778323) (lf 778323)) (node (lf 3211535) (lf 1153049061244076102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 10625756967207314849808) (lf 100067101294636) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 46734143692805) (lf 1107986673805738040) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 1153055654958497812) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7527046288075924013086) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 6789068426640514777096) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 7305793448880598712356) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957261) (lf 6715299469142098378768) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 954858784151945262) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 1153056753664835592) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050138345532) (lf 8707800052675719594040) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782161559) (lf 112160387203096) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 828747552983023628) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 8781532962685419290638) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 9076861048134287851600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 117659421818926) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1098987171132375110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 8781397859094644441110) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 639043) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 918821190637289502) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61029271330887) (lf 1153003977105915912) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880243) (lf 9002947946860493013028) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 1008905279020580916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 7674737324360576057356) (lf 1761367) (lf 1761367)) (node (lf 140753998954686) (lf 8707755023276515573828) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 13745439023113) (lf 6420241640352802766872) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 936833944174329870) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 1153051256509267982) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 9076870070726705397868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 12282355879) (lf 117659958689846) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 140753058881640) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1153030366324899862) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370651179753903570950) (lf 918821190502735902) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 7527091331768779194412) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523123217) (lf 8560117987306438590472) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135041812513980628) (lf 8560172046994641551398) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516071190675) (lf 7822194185559232315408) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418967) (lf 117653516173384) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430036119) (lf 1153051256375050252) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 8781713136357328388164) (lf 3449251) (lf 3449251))) (node (node (lf 12416393365) (lf 810731501045317656) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 936833944711200790) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 8707601874500905631764) (lf 17248821457) (lf 17248821457)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1138823) (lf 1138823)) (node (lf 4362330137) (lf 98966650126366) (lf 4362330137) (lf 4362330137)) (node (lf 140750441906360) (lf 1044926383417786406) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 8707800032884510294036) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (node (lf 127555698213028) (lf 138552156323916) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344827885064449117683724) (lf 1152998479547695112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 7305658340891777351716) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898509) (lf 10939383880) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717969971) (lf 864786790799114286) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 9076734907762302648328) (lf 1728595) (lf 1728595)) (node (lf 7986815033) (lf 1153052357631524902) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447049751) (lf 918813494055895056) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 936833943771676680) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 9076536752677232869390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195157) (lf 1153051260267364422) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 11543363628) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 1044942872669356059) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 7231862349700968775702) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 12215148598) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009381) (lf 7895990176750040891422) (lf 4094009381) (lf 4094009381)) (node (lf 130306960629901) (lf 8559955857719852957704) (lf 130306960629901) (lf 130306960629901)) (node (lf 909393) (lf 8781532974780047196196) (lf 909393) (lf 909393))) (node (node (lf 663569) (lf 7895891089861657165840) (lf 663569) (lf 663569)) (node (lf 99517816152213) (lf 9298113871936450363438) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443416787) (lf 6789140486433576091660) (lf 16443416787) (lf 16443416787)) (node (lf 141304224653533) (lf 1153035866164822072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615985488007) (lf 123155503644696) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 1044920335097200652) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 9002902898769591320590) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 1153052360450097232) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 15369281669) (lf 105565196386356) (lf 15369281669) (lf 15369281669)) (node (lf 117661100425350) (lf 1044949469739221019) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 1153022669743390742) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 14228676692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062952877763625100) (lf 9298122870339612098590) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329415253) (lf 9003056033251550101540) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161191059) (lf 6420178585559972954128) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 864791188845625398) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 8560226075896518934540) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249050817) (lf 1153030369411907652) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301641) (lf 9297933715856727310360) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107765) (lf 1107970730014720014) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 6789077440436839301140) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 1153056760375722092) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 112163071557696) (lf 15503646887) (lf 15503646887)) (node (lf 12101532530700077023240) (lf 1099008059705819244) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15772246187) (lf 9002947939163911618582) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 855780147877691534) (lf 8265006130714777223212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448841) (lf 8560172030501967134728) (lf 5436448841) (lf 5436448841)) (node (lf 1135041811574325428) (lf 7674737338654227218470) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136316053) (lf 783705504831881232) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 9298167931624653324364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 7231790287708884205582) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 1153052359644790852) (lf 3211529) (lf 3211529))) (node (node (lf 253979) (lf 819738699897421848) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 140747891458070) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 7674674278363839266836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 6510092319) (lf 112160789856286) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 1107976778201088038) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1153035863748902932) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 1134990677303123992) (lf 10268844169) (lf 10268844169)) (node (lf 127555698196616) (lf 16912449614) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323595) (lf 7674485120582419595272) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 9002758795676143108132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 139279) (lf 112155421147203) (lf 139279) (lf 139279)) (node (lf 12282388627) (lf 7896071250339426730030) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1153049057083326472) (lf 14295916691) (lf 14295916691)) (node (lf 206716105719864) (lf 8707746009480191049784) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 84023517546408279848181766) (lf 9298113855443775946768) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 1098963530357309448) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 8707610878401625505806) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1153056757825585222) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 138550008840236) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1071964473856475204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 8707601875600417259542) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270329483274) (lf 12885450816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 6051207670890045292552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 8707755005684329529380) (lf 860241) (lf 860241))) (node (node (lf 114908697043081) (lf 95667175669776) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 7084369478396991160372) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 8560027917512914272268) (lf 16443482325) (lf 16443482325)) (node (lf 1153060608667254972) (lf 9076861034940148318264) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6715326495144419672198) (lf 6715326495137909162008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 1107970729880502284) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 8781587005880947834894) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 8781713156148537688168) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1071971070926241872) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 8707745990788493377558) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468967) (lf 7084333445201925619756) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644899552838074382) (lf 7305658325498614562824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329169461) (lf 1153051257985663012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 8264852992934283558928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 963870381587415094) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419007622332438) (lf 9076734909961325903884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 9002947964452679057476) (lf 3162371) (lf 3162371))) (node (node (lf 3825410057) (lf 783709903281045528) (lf 3825410057) (lf 3825410057)) (node (lf 16980123837) (lf 891797948303196180) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 8559964871516177481748) (lf 1826975) (lf 1826975)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 123158187999296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 140753327317100) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 9003056025554968707094) (lf 7315693645) (lf 7315693645))) (node (node (lf 96217938911371) (lf 1135001675037114412) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 8265060173910305767468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448785) (lf 9076680864566774104072) (lf 5436448785) (lf 5436448785)) (node (lf 7986798647) (lf 8560226090190170095654) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087250813074) (lf 810727102998806544) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515577) (lf 85221547401228) (lf 1515577) (lf 1515577)) (node (lf 15034138836) (lf 6124994650483552600078) (lf 15034138836) (lf 15034138836)) (node (lf 3326217) (lf 8707800060372300988486) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 7822284261949826400280) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 891802896575283236) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 7305793440084505690132) (lf 1876163) (lf 1876163)) (lf 3375433))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 122606218043535) (lf 7822338305145354944536) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744825) (lf 1062939682415673380) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1153029266679037972) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 878297594512916496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880999) (lf 14362001480) (lf 15637880999) (lf 15637880999)) (node (lf 42336231399437) (lf 140753864188020) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 9076861016248450646038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908618) (lf 107214061289518) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362444817) (lf 9298167914032467279916) (lf 4362444817) (lf 4362444817)) (node (lf 123709085556881) (lf 9002902895471056437256) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880247) (lf 1153035864956862502) (lf 16577880247) (lf 16577880247))) (node (node (lf 17044108140563) (lf 819734302253563920) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543159) (lf 698139315229851656) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 6789140487533087719438) (lf 778333) (lf 778333)) (node (lf 3260685) (lf 8707908146763358076998) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 1297071879068254224) (lf 138549069316126) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1613893) (lf 1044936279022436408) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9076861015148939018260) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 11543273516) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 138552827412566) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 5534689829625983565832) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503516619794991923246) (lf 8560118002699601379364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 44531361882121) (lf 5829855753602429288464) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 918829986730311726) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 9003083039456151584776) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347548) (lf 9076689898154307928120) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992472) (lf 698140415009931276) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 7674728318260832927758) (lf 1728667) (lf 1728667)) (node (lf 3244321) (lf 1153049061915164752) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 112161863598126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630151028807) (lf 1044943975603830854) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798663) (lf 7305658333195195957270) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 13690830915) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 864777995108745246) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 7674521149379438624776) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 8560226089090658467876) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358941221000) (lf 112159850332176) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857885867424759972) (lf 9298023803242437673012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 7674728317161321299980) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248936127) (lf 1153055657374416952) (lf 17248936127) (lf 17248936127))) (node (node (lf 7896026205551422750854) (lf 7895918115857467949080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 828747553117241358) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1153049057485979662) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 1153055660595642472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 12214403126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 1071984265065775208) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 8560181045397803286550) (lf 15638249700) (lf 15638249700))) (node (node (lf 43432789794823) (lf 16913031292) (lf 43432789794823) (lf 43432789794823)) (node (lf 96218744414351) (lf 8264952087519248678956) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 7231952413996934955016) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461493) (lf 9002839861568947552294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 774698305577123856) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 9298113881832055013440) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967038151) (lf 8781713105571002810380) (lf 14967038151) (lf 14967038151)) (node (lf 3285391) (lf 9003056050843736145988) (lf 3285391) (lf 3285391))) (node (node (lf 10268893321) (lf 7084360455804573614104) (lf 10268893321) (lf 10268893321)) (node (lf 4362592311) (lf 140747891441684) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 7305649324896429572116) (lf 17248821471) (lf 17248821471)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 999903581552459918) (lf 8265105198911463276568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 882796796832153638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 9076689878363098628116) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143287027277828) (lf 1135014318145765392) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 116561923440716) (lf 15637717129) (lf 15637717129)) (node (lf 59928551661581) (lf 7305541231908302716936) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1153056754604359702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 107215269199936) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474180087824) (lf 7822239238048180518958) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 123159329734800) (lf 8707800026287440527368) (lf 123159329734800) (lf 123159329734800)) (node (lf 1112522164304265398) (lf 9003074048749571244070) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650327059) (lf 8265006115321614434320) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543129) (lf 828747552714588168) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 8560027918612425900046) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 8781713137456840015942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 1297089473536000016) (lf 105564659515436) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 97926681079912863791333380) (lf 140749837656120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1153056754470141972) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 8264916051025648255006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 7231790284410349322248) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 7674728330355460833316) (lf 7449976937) (lf 7449976937))) (node (node (lf 139273) (lf 7084234350616960499728) (lf 139273) (lf 139273)) (node (lf 93091568025198314593337380) (lf 963865983540903982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200348022960848916) (lf 6051171644292049518604) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852565098911132447113276) (lf 8781587028970692018232) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985488019) (lf 10201186328) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 882790748511567884) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 9002893891570336563214) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 1153051260938453072) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 123156980039726) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 1107994370387132486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 7674674279463350894614) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 1597518) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 9298077834343338311710) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232104501263) (lf 6125057697579801018376) (lf 52232104501263) (lf 52232104501263)) (node (lf 16309182643) (lf 9076734923155465437220) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 123154966773776) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 8265096207105371308084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 8560181039900245147660) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753462083774) (lf 8781541999571487998020) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 31337759301653) (lf 7084324427007554584600) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 1044920335231418382) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9076870019049658892302) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 1153052362329145452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 123157516910646) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 140753058619496) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 8560226081394077073430) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723237347941498886) (lf 1134993975838007326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 9297978762848117375020) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223439) (lf 1153022668803866632) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513980596) (lf 8707745999584586399782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108257235091) (lf 8264916043329066860560) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 123151745400904) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 1153052355886694412) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 9076861041537218084932) (lf 3482023) (lf 3482023))) (node (node (lf 12416393353) (lf 7822230218754297856024) (lf 12416393353) (lf 12416393353)) (node (lf 12953575607) (lf 1044920335768289302) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 7674593213570546450452) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 6509813785) (lf 100066161770526) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 1062940781927301158) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 8781587009179482718228) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 774702703288090648) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554490237064) (lf 14227767374) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827939109294114947084) (lf 5460875831733246869512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 7674593222366639472676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973577) (lf 5235081283) (lf 1140973577) (lf 1140973577)) (node (lf 12282405043) (lf 7527136368864564609070) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1153035862943596552) (lf 5839167571) (lf 5839167571)) (node (lf 7852597305) (lf 7305793459875714990136) (lf 7852597305) (lf 7852597305))) (node (node (lf 84022336846697872777953286) (lf 9298077826646756917264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 1044920334828765192) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 1153011674090078222) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 1153052359779008582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 116559775957036) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1044942876092203076) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 7305649325995941199894) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 12214362166) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 9297942726354516951070) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898132676) (lf 8707529810309797806088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315726417) (lf 1153029267752779812) (lf 7315726417) (lf 7315726417))) (node (node (lf 79724190736521) (lf 9297843639466133225488) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 8265105211006091182126) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916693) (lf 7231862344203410636812) (lf 14295916693) (lf 14295916693)) (node (lf 141304224653501) (lf 8707908139066776682552) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171532423) (lf 138548666662936) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 1062934733606715404) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1153030365788028942) (lf 8389369941) (lf 8389369941)) (node (lf 3162407) (lf 9076897076931306881104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 12080185396) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 1044949473161969744) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 7305793441184017317910) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 14362632278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 8781388844198808289288) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566549) (lf 1153049058962374692) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 864791189248278582) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 8707800028486463782924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 8560226106682844512324) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677893641) (lf 6715398552731947221016) (lf 1677893641) (lf 1677893641)) (node (lf 8389107757) (lf 140747891392526) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 7231799298206673846292) (lf 15101321375) (lf 15101321375)) (node (lf 3178809) (lf 1153056760912593012) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (node (lf 15503515783) (lf 12885540928) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 1108015258624950299) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 9076734915458884042774) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 87420906365063) (lf 107213927022636) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 918828887084433452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 8707745983091911983112) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 8707755006783841157158) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 7527055287578597376016) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1135023662652096590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150809) (lf 7674512145478718750734) (lf 14430150809) (lf 14430150809)) (node (lf 3227913) (lf 1153055658179723332) (lf 3227913) (lf 3227913))) (node (node (lf 221203) (lf 8264961083723387158552) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 140747555692566) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 8560117993903508357140) (lf 1892581) (lf 1892581)) (lf 3260743)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 4362280977) (lf 10603839518) (lf 4362280977) (lf 4362280977)) (node (lf 1614019) (lf 140748629696550) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8707908119275567382548) (lf 7315693605) (lf 7315693605))) (node (node (lf 684626317392527492) (lf 10940039198) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8559928836122088685576) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 1153012775078117412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5435957263) (lf 112163272900684) (lf 5435957263) (lf 5435957263)) (node (lf 16308953267) (lf 8265006131814288850990) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 8781713103371979554824) (lf 16309215443) (lf 16309215443)) (node (lf 206715971502136) (lf 1153029269094957112) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 84023517546408279781031942) (lf 86871619387416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 1107970729612066824) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1153012773601722382) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 8707908152260916215888) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1107993270875504708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 9002749780780306956310) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270329483268) (lf 13087801408) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119232770189) (lf 7896017198347805163550) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 6124994647185017716744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 8781541981979301953572) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 79724123619464) (lf 98965710602256) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 1153011673955860492) (lf 14832803989) (lf 14832803989)) (node (lf 1139544861982818492) (lf 1153051259327840312) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 7895918115861830975622) (lf 7084261376612771282968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 140747891376140) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 9002947934765865107470) (lf 16980386013) (lf 16980386013)) (node (lf 3309863) (lf 9003074085033454960744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1098992668690514000) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9002893895968383074326) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 15033172035) (lf 43433863553039) (lf 43433863553039)) (node (lf 7449468943) (lf 783720898397323308) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 1153052357497307172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 9297870661063897497616) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 105558351347776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248573974) (lf 1153035863212032012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 9076734940747651481668) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 7822203197156533583896) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 936833944576983060) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8707538824106122330132) (lf 1843297) (lf 1843297)) (lf 3473723))) (node (node (node (lf 1122313) (lf 774708755769425936) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 138551351017536) (lf 12416508069) (lf 12416508069)) (node (lf 13758980235) (lf 1099009161364930670) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 9076843001849941131286) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938911367) (lf 1135014320024813612) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154485265) (lf 9298077842039919706156) (lf 3154485265) (lf 3154485265)) (node (lf 6510223433) (lf 1153029265873731592) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 8707800042780114944038) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230218758660702340) (lf 7822230214356251344912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 129752774959212) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159665344664) (lf 7231799294908138962958) (lf 123159665344664) (lf 123159665344664)) (node (lf 3457291) (lf 8781587036667273412678) (lf 3457291) (lf 3457291))) (node (node (lf 1269899) (lf 8265006119719660945432) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 936838887815544859) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 7674728321559367811092) (lf 1876131) (lf 1876131)) (lf 3408201))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 9298077831044803428376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 1071946881670430756) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 7674737328758622568468) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 89619861979152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 15033172040) (lf 15637733513) (lf 15637733513)) (node (lf 44535388872717) (lf 140753998405750) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1153051257046138902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206245908614) (lf 918841538447507508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 532525) (lf 7822230230848925761582) (lf 532525) (lf 532525)) (node (lf 15034097868) (lf 9076689871766028861448) (lf 15034097868) (lf 15034097868)) (node (lf 16577781975) (lf 8707908129171172032550) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 864770298124697616) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 698140414741495816) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 7231862345302922264590) (lf 761939) (lf 761939)) (node (lf 3293453) (lf 9003056051943247773766) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1297089471254298640) (lf 95669054717996) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 46734412161093) (lf 1062950677531951160) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1153051256911921172) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 138553498501216) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 6051198663690790535176) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 8707691955289546227748) (lf 16040943791) (lf 16040943791))) (node (node (lf 139277) (lf 6420151563962208682000) (lf 139277) (lf 139277)) (node (lf 64325255864357) (lf 7822338317239982850094) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 1153052355618258952) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020088513050675347516) (lf 1153030368606601272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 738675560435449868) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 8560172033800502018062) (lf 1663131) (lf 1663131)) (node (lf 3277089) (lf 8781713142954398154832) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 11677581358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 43435608825863) (lf 1062958374113345606) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798631) (lf 7674593214670058078230) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 13691805772) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884109) (lf 86866653675550) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 8559964864919107715080) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 9664315408) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 98961281581108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 8560172032700990390284) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999085790) (lf 7674737355146901635140) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1253401) (lf 8264852997332330070040) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 882790748645785614) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 8781713106670514438158) (lf 6510338127) (lf 6510338127)) (node (lf 3244337) (lf 1153056760107286632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 12214452278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 1099005862830047336) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 8707754997987748134934) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 774706001822973982) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 9297969755648862617644) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 7305739390291907379208) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664330421) (lf 1153022670817132582) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 7527046280379342618640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 9298167925027583557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 9003074034455920082956) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 9076843027138708570180) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 810731500642664472) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 882790749182656534) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 7674584206371291693076) (lf 15101305041) (lf 15101305041)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 891803996086911014) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1153030366190682132) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880969) (lf 117661435084876) (lf 15637880969) (lf 15637880969)) (node (lf 100344827939109294114947140) (lf 7674476113383164837896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140973581) (lf 112155286896707) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 7896026214343152943150) (lf 1466419) (lf 1466419)) (node (lf 15034097808) (lf 8781587002582412951560) (lf 15034097808) (lf 15034097808)) (node (lf 7986913385) (lf 9076861025044543668262) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 918813493921644560) (lf 47830836371475) (lf 47830836371475)) (node (lf 11511056563710617616408) (lf 882790748243132424) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 778267) (lf 8781388847497343172622) (lf 778267) (lf 778267)) (node (lf 3260687) (lf 9003074066341757288518) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 11543314476) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 891820488761327684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 6125057705276382412822) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7305577260705321746440) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 8560172045895129923620) (lf 909421) (lf 909421))) (node (node (lf 5435957257) (lf 7526956208386795044880) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 1135002771931119662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 7674485122781442850828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304224719085) (lf 9002947957855609290808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 891797947766325260) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 7674737325460087685134) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 9003083079038570184784) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 138550143057966) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 140750777180230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 8560117995003019984918) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 14228414548) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877763674252) (lf 963857187447881758) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 7305649318299359805448) (lf 61028197523471) (lf 61028197523471)) (node (lf 1108019665060905138) (lf 1153035864822644772) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298113875234985246772) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 8707754992490189996044) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255903944894) (lf 9002902928456405270596) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1677910025) (lf 7527046284777389129752) (lf 1677910025) (lf 1677910025)) (node (lf 8389140541) (lf 1062934733740933134) (lf 8389140541) (lf 8389140541)) (node (lf 6375989279) (lf 1153052356020912142) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 9076897092324469669996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 138550679928886) (lf 15503581351) (lf 15503581351)) (node (lf 12101532530700077023300) (lf 1071986464089030764) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943819) (lf 8707800033984021921814) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044590043142) (lf 783720904101576748) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 7527136367765052981292) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 7305793433487435923464) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 8781532975879558823974) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516071190661) (lf 9297933711458680799248) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1135019264605536332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1153055654421626892) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 1153051260133146692) (lf 3383707) (lf 3383707))) (node (node (lf 828746454143238280) (lf 9297969744653746339864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1062934734277804054) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 8707610881700160389140) (lf 843877) (lf 843877)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 4362330129) (lf 105563719991326) (lf 4362330129) (lf 4362330129)) (node (lf 581699) (lf 1071947981182058534) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 9002947938064399990804) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 783709901133471768) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279761125512) (lf 14362001486) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114897932) (lf 6051171642093026263048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 8560036937906308562980) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140973577) (lf 13086867528) (lf 1140973577) (lf 1140973577)) (node (lf 12148170899) (lf 864786791201767470) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 8707908112678497615880) (lf 14430150867) (lf 14430150867)) (node (lf 206716105818216) (lf 7674728341350577111096) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 84023517438318590189256710) (lf 954842291477528592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 1062934733338279944) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 7231871352502177021966) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9076897071433748742214) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 117659287601196) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839618) (lf 1044942873944719428) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 7674584207470803320854) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 13087719478) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7315234853) (lf 7084360459103108497438) (lf 7315234853) (lf 7315234853)) (node (lf 8117504253868195217548) (lf 8781316786604770230280) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893033) (lf 7674737337554715590692) (lf 893033) (lf 893033))) (node (node (lf 114908697059469) (lf 86871082516496) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447573) (lf 9298122879135705120814) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 7305649320498383061004) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609204256988) (lf 1153049060304551992) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 118209782210711) (lf 6420178589958019465240) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 1071941932861472780) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 8560226076996030562318) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 1153055658985029712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 1044949471014486096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 7674728322658879438870) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 6641611587432091074604) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 9002749773083725561864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 8781713118765142343716) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 711647910793822224) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 12617996332616565440534) (lf 8781587004781436207116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304224555201) (lf 8707800059272789360708) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3825410069) (lf 7084333434206809341976) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 698140415546802196) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 7305586274501646270484) (lf 1827031) (lf 1827031)) (lf 3277113))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 116561118134336) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 1108015261108060268) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1153035863883120662) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 918841537910636588) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 7822338316140471222316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 8781532959386884407304) (lf 6510223437) (lf 6510223437)) (node (lf 7986896983) (lf 8781541983078813581350) (lf 7986896983) (lf 7986896983))) (node (node (lf 810731505810817156) (lf 783705505234534416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1135030259721961550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255833) (lf 1153002877996924942) (lf 15101255833) (lf 15101255833)) (node (lf 3260681) (lf 1153056757691367492) (lf 3260681) (lf 3260681))) (node (node (lf 221195) (lf 864774696171208728) (lf 221195) (lf 221195)) (node (lf 12819292319) (lf 747687708499165220) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 8781478922788425629716) (lf 1925349) (lf 1925349)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 6509764625) (lf 116558836432926) (lf 6509764625) (lf 6509764625)) (node (lf 1630403) (lf 882806692436803640) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 9003056024455457079316) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 123159530176596) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 8707502788712033533960) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 1135019269370642508) (lf 5435957263) (lf 5435957263)) (node (lf 16308920467) (lf 954858784151896110) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 9003074032256896827400) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 7674737348549831868472) (lf 1024123) (lf 1024123))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 140747891343368) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 7674674275065304383502) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 8781695128555888640080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 100067235512366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 140750642962500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 9076536757075279380502) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 1335368) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 9297969747952281223198) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 6789077433839769534472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 9002902910864219226148) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 100065222246416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 864790089736650804) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 7674674273965792755724) (lf 16443416773) (lf 16443416773)) (node (lf 17249001711) (lf 9003083065844430651448) (lf 17249001711) (lf 17249001711))) (node (node (lf 7896026205551489900690) (lf 711652308840333336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 698140415144149006) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1153035863346249742) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 9076861061328427384936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1107999867945271376) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 9076680872263355498518) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 15033983072) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 8264925065921484406828) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 8707610875103090622472) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576181) (lf 1153055656032239652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29138736029715) (lf 6420241635954756255760) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104703966975552176150) (lf 918839882334961728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134471) (lf 8707908114877520871436) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 1153035866970128452) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 7895990173451506008088) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 1044920335634071572) (lf 16980091061) (lf 16980091061)) (node (lf 6510321745) (lf 1153003977911222292) (lf 6510321745) (lf 6510321745)) (lf 3522875))) (node (node (node (lf 40133852209159) (lf 774698305241579536) (lf 40133852209159) (lf 40133852209159)) (node (lf 11208532105) (lf 13690830920) (lf 11208532105) (lf 11208532105)) (node (lf 15772246155) (lf 1108016360619688046) (lf 15772246155) (lf 15772246155)) (node (lf 8389500973) (lf 1153049058022850582) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 95668450951214) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 385069) (lf 8265096202707324796972) (lf 385069) (lf 385069)) (node (lf 53331750363153) (lf 7674737322161552801800) (lf 53331750363153) (lf 53331750363153)) (node (lf 65428660084791) (lf 8781587019075087368230) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954862087049461892) (lf 9297969740255699828752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772813337) (lf 130852286586990) (lf 31339772813337) (lf 31339772813337)) (node (lf 14363033752) (lf 8707538820807587446798) (lf 14363033752) (lf 14363033752)) (node (lf 3178765) (lf 9002947965552190685254) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 9298023787849274884120) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 936838892849070116) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 8560172037099036901396) (lf 1925351) (lf 1925351)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p36000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a86dc5310b51435629b90d5010d436620b844b21af021c3f790d590c21dc2869c01500360402868c2a305e5433e2618990a19b14ac865c86b102f216440b50c9883a010421e50c78c221b242d44537882e08c429b50c58bba1d6229bc7b50fde09a437e844c841f18b439786930d2a083c258873f0a6e431429f86f307760f1c863871305920cec35d8c22a18f1aec62f50c589621cbc31690c50a7e1bca862c41d0e5e18b4862853f0dd618043328c03009a10f2862c3dd078e08f416450bf809610f2857c4431ef1083e316872f0d2642bc19a87450e7e1a5436886770d3e083c1dc83c305460afc35586010caa1bac3768543217e0d0a860c22f205e091a85fc37b1fba0e4c3ac8573217d215e43587190ed71dac42b50bfa17e4304861c30114854306331871d10ae1dac42486bd060213a452350bf94ea29e45388a63088613a437e8f80a17b16c439250b7882a10b23b4c8610fdd0cd62cd85a7096d083e85787450e7e1d0c316872f0d2a1b4433b869f066a0b2410783cb07ba0f640a086ed0de61d64300857920361aac07c82ef0ed20dec1494d41935213a44d647699a821da26adc22f04853506331886794e2286410989a88ed31c7442a88570ed21dac43388490e4e1af4499ca9b09d22a2219ac62d05860f2436383350dd9083e368869f05920edc1e583dd07b21bb437987590c0218342a185790ae6406c3558451216e002400690bd052609ac17781c1041e356c85f8df51a823ca472781c9025224ca85fd0bf0d76049c69f4d5ba1821c4c85f86bb024e356a860c4032186250285ec37b21821c7442a88570ed21dac4338849218642f4393899909d21af2393c71f0e4d430e09381331aa5430685f8127026635146a5845d1fe33fc453850bf8cc642f67f88986a16f42dc1d2826b052a0de4034809ca16f0a4c14d826d0139374e0ea81cf03b6374a857c7430c5a1cbc3498695055e120c06480cb058a128c06184b3058e42bc2d490a90a661baa857c1fb215e183430790b7004542ee17986aaa16f18043a2873f0e8642e485b809305220a541d0901aa16f18042d290b72176199414a47258e3e1c92499c9331256064c49250bb80d201b42b8857ea16f1b8485b901b052542de2d283c520360a5403490b706f21d541d250b984da1aaa85bc06900da15c42c050b597be07540e48b9500d22fb25ebcbd7170e07245c24bd783aa073c5eb50b18e3e0f4c39350af878a1cfc37586ed0a46150c1918343215e0e741c987590ae642c4859c64b0cc942c60fd81f9037e42c46348c5517be2fb409981c912661bf449550b18d7630c45ff8bdd082a185c01b822f047e40bc21850af8af20e7c3ac50ad882a185c233842ca1571e0c3d645378e5e18b424f84ad0e8616a436285370dd542a636285a8a14f1ed443087d4a14b1b9c39c50a3829e05e206bc5db07fe1d32069c0d30016035a7f6c3f71fd942862eb870b0e95427e37186dd0c2142761ea86830e55426e0fc820aa1330fcc2e987550e96194c1ed85bd0e7619ac0c050958ba6425224bc2a305f1124e2498589092d425e2d685e0a12b1d54849c3f30e99424610f82191339423e4d9821d14f5104e2e1873a83031ce439d86c30c5a18420bdc17b001a0602208c413076a10423b0c04b08711d7e00387610ebd15be337848088b301dc20f856f0cb21162846c3fd0e9d422e3148436a11318641215087883e419a842c3f90e91420e2b48456a1030db4836507f863a0f2283ec31506e141ee0a781c08faf210c3eb506b883e41aa83cc41d046a013401150778a2e16a283ac2a3059141ce5e885a8a0e318dc026843a8fd720bc3f5506f90c61eaa836c6c30e1941ae2b58452a0d3193c82f50678ad6115a3d9c049068205f23b3c7670f65419601180af83fa02ba831c0ab0201418620f8452a0bf107c22a505d8caa416e32e82f4a0a3107c82850598496008a82bc4d320ab40fc432505384f6195c32d874ea0a3197422a504f846e09ea826c14f0375202e40588731061412e0b681710045412630386eca08f107c22c5045883e197422c5043846e197413d50418fd21e0e4278782a07f21cc405479590861e5281ec6c30dd540ee2dd84b6a07316f41ef873aa06f218c3f3481b90622046439881a8edb1db440850359fc220ca411c83b104540ce3b5881ea063208c41d87d0a05f1fac41787b0a05b170c25e502b87b2404a814c1f903fa0402813c71d06a61c5a812c6d707a61ca2811c7cb10b221aa810c2a305e9407e3268664a03b0a8c347824d0595406e31386ed0c021992425c76d109540661ec8408a02f0e8c2044fdb873e3f6a80ac23904760f22809c2a3059d40463da88610fc9403e23e85a8a01b0f84348873ca01701bc080476f8ede1f341ae500987ca3fba803c24907ba0b22802c0fd0419400e0ab820a8f9321a43e450018842108c2d44fff8a2a14ba7fec5150ab13fee18a8ff985460f741e44ff7860e0c2c4b24ff58b0a3f7a7f9c99101ce255a7f8c9a9043a250a7f7c31106b93fb60fc81a504153fae3258fe98c4e19927f3c633087920f63d4810790c21ed2082c1050026041a3aec75d107a17ca7f2c14f00453f8e0fc820c9fc321a4433479b90e61e6a7efc58909ad3f761ce8fdb87ae10227ecc3dd0595355e6aa86af1aad3f5e30385ff03f2082c0d381a50e19) (ReplayFast.packedGroup 6 0x362c37f81db0c92105c898808905aa0b843bd87791d921f84417864b0ff21ef422690f722ea152c766834f0d56181c38640858dfe3a8c0288e37239e021474a51cf83a6473a042cea31c6e074c37f841700a201c46c58115010a1dec3f087f9228247548b6d16d1d99475e312808ca3ab190426790eea3a7181c35551d187e2081a8e7c08921ca46ae1a89174841b3b14834820ca33307a4334c03d01390836106866919a23b141479199021646ac04e51c587e63f728d5c03b024e34e28ccceb72332079471b51999d46018c0e3810b050e3a54118864906a209a43dd88430f3207a46f3811b024e05246c58d3923560652106cec520d208328bfc0f30045279e6f38ea31d960d2419489e6841b19a46688ec5051e08324bcc1c91bcd10f620e843c841b3adc8e282871d2a071c7518979012e07441068e3703ae379c8cc90a292f3071c04e8387071a0e2c01e89791305083603281c703a238dc1068d3903ae379c0a7917f239b45d487b834f23363b328bfc64900ca105c3db87bf10c61f843f387f9089a152c2bf917f0a8200cc756420d8c92019411881c7082e2ffc09a8d8b03ae0b646f38267029e1efc3f087f9089a152c2c084ef03820fdc10651cba1de1fce07691370fe547262fb86aaa38f1c4476551c59286026c4d4497992f2261c18a83d70685470e88c83f507860bca8e0c9832372100c4c351bf93e646e420189f6a37b1c4476651bb87720bca8dcc3ed06de0edc204479790c21e5a334c12d0cd146de1a88268a33f10748cf51998a82150c8cc8eaca36b15b41b481bea3670cf42a186f0a1ef08c487b51b1867a05ea8d7c6cb079146b60a48198a35707fc87d51a98c9e421a8d3c51b0b51469630186050045468e16a8102a343105c1ac914122ea456e8ad87f6a33f011c258843aa33b12bc25085a8a33715b40e050d58a523b2a841c41f0c9a420a334cec521aa19a28ccc61f1d95435683485ef1d6e01648cb86510c9a3a5476686ff21a9465e3098664a32b07546f3519380360352334cec520d219a28c8c23100ae43de32390f6811b19ac34b408b87fa0f22000c08b0002023283dc66b0d551a8e0ef907a8cd33b143518668a2a7454c39782a3200e1a7285fc41d217d1a8e3518eb6a31f1ed443087710dfe021a351c059082e1bfc04387730ef61de43b888630fc220bc430883f0ff21ef48c58e950462192487882670a6e3b3432691710d7e17cc351916ca2a34544349518d8c4a19928c5c62523014626361872f0dd519a676290690cd1461e15583c8a30b08c4323835904d119a67638ec50cd23ada8c1c6ab1d9145d6118864904d119a602c86ff010e1dc443091831d4645e43349174a30745e476686450a6e1c4474a8ecb0c4e46063288664a2ff148c2a0842f1d5945e6767873f0d5e3b2237fc025005a00a48bc46699d9a192411884170ee61dec3bc88630fc220bc41f87f90f7a113413482670dfe0b542f986670cd23b2432586aaa2fb0ffc2ed874aa2f7022c04381cb004a00b48bccde71d5a15048bbc41d0c5210f2873c23103a60d44873808aa2eb0a1474a517385b2099a8b8c41704621924134844d069e152c386516f85aa04228b6cec922d71cfc767516987fe459e2ed909aa2cb002400c86330a7e10f28b1c54102f145862a1833d02f9457e11881d106a206548948268a2bb1c343299094a2b720bc3de51598b3e12d28abc45d082a1ab47648ecf22b21efc3f087f92282455a8acd14322af1cfc76645678ace158c2d4515585b6099a8a9c72f0d2a454630386eaa29f1cd41e4514d8652059a8a5c07920a1452636186330c21451e319853f21913f9e20e8fe6a28b073c044514386b244ba3fac02b004e34e20cbc417089a065c89387f4a28319142a9844c88af20bc3bc43778cb201b422b437586ea0ef41bb513f80b608040cb512f846244ba89ec3f31fb544ee11882d904ce03a489cc7b9226f213c3c65135801a00240dd5133801206f2898c23104ce4394044512f8c7e01841344451883e1142896c231029207341a8826922570664894c7bb224f210c3cc512580e611521a6c24f02ea0d261a683b70691448e2b484508de718a433241c387f21d2a0dfc1c3002a06fa377c14f02ed1a7637985f90ddd1a6634e85f70d312d9636b86d916c9448631b825ca23f0db41b482928a7314e42d4511d8d861bb288dc3bb076a08362ea820c84f70fdc1fd827aa2330fd41b751178c1e008a277c14f0379037627780dd0d4236ea121c22f00620aec1215115829e05f2889c1330236049c6975111814a040a887c0a501fd443636186f0a00707e480185a88417176c105510b8cb609ea884c3ef092d44161ec83f3081d42468489104a20f0ee41df840e8fbf0ecc3f187de8f9f21643e7510593660844511508fa11e088c10f89a6a207440c10e82171339440e4d38211142d440605280cea1ff07f406750fd8a321b3a87dc0a5020143e611c82a50045436602c90d8a1ef0d4c13450f587de1022879c2d50d5543c632490ef882e112a876c05700ca3412875c11d193921461dd83c705911d9611b86570c211c063b288510e0143a611881cf06b2020c873c26921cb041c3b850e382ae158c29050e183aa248a4bfc289059125f6870897f0daa25f2870c6d70db2266a86fc5312191437604387ab8f56218c3b947c7909e)) (q (ReplayFast.packedGroup 6 0x65c4d442eb846e09ec103420b810a105c3f791a1236e1c5476687b71d96218c8a387e71d5a185c01b9157085e3b1c29191891d9d065e3f7809b1bce3a8c0428eb70cbe0a4c2018d39032e060c5ff8d8b023608044c391d112ad065e3f7809b0292060c0529111032e0bac5ff820b0201065e11b80850c7a442c8878ecd03fe154c0cb511184d6444269ccd39024e250a891c6592245205643488148a8b42a42d481570a4114e62a28538a39f08c41708266a363150c8d85131810a105430b842d0be6120c33386791d8e18b4898516b882a10ba1b6c085238e45ac1a7836d1d923a5431d8269846209a28dbc2310c7e46da8e6c10d010d471e04287150e1a1b0c76551898c5a46228b6c2db22d945561189154a38715040f5857ea37b1c54765481f903e216441551b58e1e3b2a8d4c63f22e545e68d090671d9944b63898ecca0cf45e404247ef810a197c14a912d1c6e01d43f78cd1883e197483347ef810a197c14d912d1c6e0a5466887ef1d6d465602590a28fdf016404284650c7a105c1b381e700ea46a48ca854b089a1fbc430877103aa379c0968087004a00b47568541214546560f381c1029e46528d4c08508ca079c4d4512d99a2073c89651838c5a45fe33591318e5e1a4a896ccd1010a197c14a912d00aa021420b8465226245048bdcecd22f33b3c39f91718d623b22898c08508ca1fbc430877122e144b68a58eb69d8b439404147b580ee46a23c6c5350b511de6030912c8dff193c22ac41f08a902160428ec50c9e107c37f845580da115237fc6ff1d2a334402b80851d8a1de403b80731c6e362c3c686291d5a00b43da8ecd0c8e045487447b59d8a0214327841f22451e360428ec50c9e19923bcc08520d23b1237fcec5010a193c0cec41f00f21152042cec5010a33441478eb7033a0214668806b1d2a19240338d8b00d238dc02884171d8a3a8c8d587bf0fc21fe437f864b0c9a3b2476684cf0aa6113a37fcea31d8a1de476691310dfd1de676286ff0c4a45e476346ff8cca3b12042c19d00a23adc0428ec508be3ab437f87931bce1e3431c86510c96193474a8ec91d9a08c416d912b04ce38dc3da806f10c2362c3b881172299067675b877903391e2643087888ef33b1414780851d8a334402c845f0dfe3ab43c98de70ef218e4328864b1d2a3b2411882db04ce1ed44308771025a45360ea8082a25701640e581490fa91de63bc8cd0a1ab079c8da504d803604223eac3590aa644ac8ba419d833a3ada3e1c53f0afd1e4e31490be8f1b3adc3bcc7791d8906768a68e950c9201941188ea3082e3b148bd8cd1033a07943ea85fb0bfa17d42fb86251d8e1e4c6c582d92306099c3db87b50f72218c430884f0fce1f0c3c6917f21aa379c0a7803d0046027c89d80ed03fe133c8268ec90d560fe415482f2a1ab18a4756861321aa00dc218517f88061a0418647939d8a1f543128ec70c523ab42fe85fb229a45ec668819d03ca3a547518793029e00f48cc917f0046042c09a87b7013e34e44318033057212343c080b88f273b143ea86271d9618a42fa85f9033a45348bd8cd11d2a3a8c8de8de703ca01942b6857f0b021c342ee85b9069e15248ba851b0f6a06f443081ff0f421e4c20181d7021608aa3ead14d22f633440ce81e51d2a3a8c32480650462105c76287d51b160b6413387bf0f721f8442787f90f1a460c332864b0c9a3b24267844f01de152c0ff81bf037a05541b883ed07ea100c4eb84ef03ae379a8c1c10b0222027401d8d388fab45348bd8cd1033a07947628bff0faa053c01e91990cca180c3028023015603c427785670a7a3b3c2f48582a2ff01948e647d5a29a3a5475180651d8a379c80f8ecd06a643dc3da88610faa199420181d70c02192c1c78ec90e220c8c7678ecb0dda1cbc3578ec68f270274005803b1a7204040ff840303ae049c112420d8ba617b20ced14d22f6334474a8ea30c92019420b80851d8a38dc1a891ab0f6e1ed43dc87bb10c6218442788430fce1e4c3ea878d0f3245fc30986290c4e18947568ecb1d8e08346f391990216460c6c582d9040244ec0778005088606728c7c0050329460e09a8d3903a2100c019848d071e1b64218420d8c4e3b2c3148ead039a435401b820ca2ff453474a80651d4638dc8d587bb10861e643df87e10ff245ec6688649082e3b148c18ecd06ea154c896844f1bce07a401e919922fe362c26790b31d9145fe1a88ec50cca180c302864b03a23b240cc82db028e45fc4ea5183a03e3b128bdc07d05214536762914d050e33428a6cec50ca21de63bc8084a263189c8e350bf8a8242fa3ecc8730fb20eca3bcc45f0de63ab2106c14922990216762820d010a01cc6c5806d19a201dc71b80791d2a014400c864f022e45ec3bc882f0f7a45cc32391231d991dee32786f2810b08347628085051e1dea4f9c9bf13e627623bdcec5041a33448988e951d6e19243bd806f1b16014408b918f22e708c48b9477b99a238dc0e7877aa2e304b4000477b99a21bfc02880890ef61de43f0882f0ff21ef40288e371d6e105c8a08ecd0c9a44c474a86490462099c8b882d50c0e0b6c8c150d58c52189c86a8eaca2630a1404249f387f6081a042c085012601ac03380691c6e3a8c0e88e951d4638dc1a88d8b13e60b648e189d8810b3adc6688ea300a2021403a806f1d2a) (q (ReplayFast.packedGroup 6 0x15ba0f1c06920c2078c04e810b1ff60a0c35d8ea49ff741847fd41e383c6361475084c3013604744c8514180d2079404e9061010a427684e81409ff73fec874513b80ba46a289cc63f04cd3fee80286bb1d2e19248908ffb1c6d44c632a9046a25f3a942308ea0a25b36342308d88a13b401435d909d08b6362c75751259b1a119c6c3512180ba0b64133913901dd38de71b915b1d6d444689c8262a15b121c856510f88c2116c757510b8c920b643fcc7f91c6d1226241848709123aac75d90a18c5e10ea84ec6bb0d723b42844c37b069237948048ebea0e301a40429089050e41c40f290a10b0242748788a0103ae1aec6f450f1898643a635d8d8ca1434184802508986f601a4042907120a6026c8508581213a43a40eb8403211143a63cc8d711bc22db6765864905b21fe25aeca0116ba08845b650a1a0c20dec2018581213a37940eb9089a0d627da838c08500d2414c04d81412142160484e837b080641c48448d70a0e3116c1bd84c320e2075c6f18d8b0d7237aa871c32913d542861bd90610806160484e8de52113075c844509d829e13bc0e0909987ee422e2ea8fe2a11313a4838c9f920d71d54208422d814200bc05b822d20cf1e9c3c2505380d2079404e5025a0864092696c11d025234b2821c4c30982363a812cd891d7a04742628990a01b03b489c82668ff31fe43df8266a0130ca452a50058d763ae27fdc1ff069e06fa767c64f208d037e06f875e9d9b18b48a94545a0021512439c05521d121a631f915e90c7017489d42eb83f20baa3eac0650fa9083e335820e90c308dc82942d3883a0b4a42cc1eb22c1213e02991a8909b015c8b94843883a4522420c065234120ee20b9140907301948d5482f845e4222416c71f213920ae84c90948e5b1c7c3964241845e0902123c22f048d08fe117823e848b08bc1224431882a10c21bec37d2011080e0f9820284c708c4131444d882e1132133c23104cd0996118826490530fec80247e38e3e4092394c71f0e51113e20b844e8e571c7c39547d38fc61f4a413c83b1071204e41d8812901320ec40447f7905e1fda3c8c82f0f211e1e4178786814721340514807909a201a400c84d10011ffe42c87fe8f9721643e5477d90d21df23b1c8690ec5200e43488028fb721cc3ed47cd90e61f323d3c8430f4d1e9642787a48f03218c3c0475b90c21d6a2f9c8410be5164e41585928fbb20b42c947db904e164a3bec8290b250ece3ee83b28ec71f6c1d940a38efa028a003c763000d1d6e3ad80069d97192403284c321dd3b2632a84509d8f017c8ea4eb780ca45d21bbc41f06ed3ab620f912484f708dc13d4ea3846a4482121c61d04853a5621190e29c6f0194878456f884215ba3b0c41d0ec1379e1f79018980301dc8354bff883a422a5fec077210d056e0fd815a855b08e415644818842120212ec23504b910e620e8438887f107421f432184760c82290c4230a4108260fc8208840f07e4103443b883a10ea21bc41d086d261e1fc90a092f301e482147f1883a41c23f7c5c320191e6602f80651b050b4e254843a832f0f0c1df8370810b0b4c75b819700ca3a543f7808505062ffa37bc1b704d60412229c19f00450b4e37b87ee859b01a483540858fde02140358e370fe2018c8288eb683330b341dc82d2810b38dc74a89790fde01840cb8085085a07b476681990e1e3b2c0e491b11bcd06663f78061032e10b4766835903da021489787bb10861e642298199028e05246f3803d22c246d2229c7ef00da107c2a5845292f338dc74a8ea3010a01840cb87ef085a44b240fc01b01991fc63f781970def02148b8853780da10be32a905e885b107c2b48376832f021433187f1032e3a8c40f8de70dee021475b863d082e1fbc8338ecd0e1e3b3c76591471d5a00dc2178e950d6214dc76488610fca10b435b848323063b1a293c66b0d2510be29381978fe2060c0cb80851d6e18f43f78c0117fa1c5438983871d961bdc8a38ead130e3a5421791750896379a3f8c1971c6e25e404286631c6e1fc474a91791d6d1fc63f7842f0fe1149e2938ea29b1718bc8cf4d398baa160241fc3f51ff51f9e15780b48fc30c8c0be46f78fde021430a86171d96451c7564197810a198c0cb8eb70fce3a542178ea3103e1bda3dfc7e10f7d207e3f781e9007a0214034814f22c23b2c3878ecd06d215b435147e78fde1f9c3f8c2831d451f9e0cb842f810a1c543898ecb1d9a3b3c2a191890d6e3b1a0cbc0850cc6065c74a8eb7085e1bde8bc8e36885f10bc6f346bf8152040a217c183010a10bc765870f22f510be3f78231010a18f420b91471d5a185c01b86f7089a1fc4431883f0fce10bc29186b71d9e3b1c898862d0e5e1afc37546f78462021431e86f722ea099c37e916c8def1fbc8a38ead006e021430b863d18022ff43db844b10c61bdc41f87e722623b3a0cbc1970a4f0a0c3f7436d8156040a105c6530cd618420cbcea3010a3adc3f7819708ba3ab48a391bc832f3a8c6f380851d6e18f43f78c0117fa065c71b81e504163ab430b87131d9a15b4225836d0ca645c2225c037082e1edc3df88630fc21f9c3fc842d085e113422585270a4a172c23b8593103e15625ffc9871d45279e0058102930f021489680850cbe15b488f865b238d082e3f7914713cd065e7518de71d6e1fbc1058e9500d6) (ReplayFast.packedGroup 6 0x361635d8faa830b06143ad4d79877e0b3a6b8c42f1f9534ee37f8f909a5b118422d8fbf0f263db25b6c7950f5d2dae033809c96bb17ac7e947e18bd6143a25fc03922d6091429187e0897312e42cc84be8ff3192403282db09821fe25adc1072346099a5acc2ef0cae413a3c6c53d0f192d2e0a481cd03292d1e32d90808fe7017c76382dd0fe52b2618a8342958f17fc34940ef80b603ba500c64b20f527ce30d80a100660ae405c9041216d03be10080ee90870fe41e447a7959e061c5ad478f8b7a1cda1b1c36303811de602e8b6c831f063c3af422787fe078e2ed8fe2823b16ec25a40b78cd6210a003c085016e1e9c05b8287010a078c003811d016e089c035904505061de43c78ea0937f00cc856478f8402074420189bf0f1e27da113c6bb1c7102de08e800703c602dc113828f1b0635e46c2835103a246fa3bcc08509861de450049bb8c3e45aa113c007010a078c08e80b71376130c11389f3051e3a3c0e88a0093e7017c88549bb851e12247498ea105b22fec71a820103a227ca3bccb6b031606245ac9067158d02de05b8d8d0d76021205bc887023a001c0f18085016e130c80240b7810a02dc100900514021de4103906507e22d723bccac9031638dc35d8e96816f38d426180b6823b021408e87791b0601ac822828722591de60f1811d1af2021400389bb09123a9c3c98d71228e36446c48649051e36141a481cd06521de422189ea937744b46c6912506ee451c6c9870f1b21047608e8287023a01ac8228007010a34cc020809d010a411484e495b876a0de24abc041125318a421d411d810a13a404281e3110e256c1478007023a24a40a0895713763a4c747845b03a23a448a387931d360d248718de0937702144ad811d051e221c0f189bb1d423fec74f49bb810a078c443895b000e0474494814112ae0d4402d811d04020b6488880ee92af2d1c6c586b91c7524a6494828f13763a4c74784c312ad26ee494828f1376130c750835103a2100c49591b9125926ee494828f137619244ab8ffb224126ee75081d1124524a61478e31168e451c3c9811f1ba238f41a481d71251260e2cf85ec92b7221c042895b03c634ec4c1811f040213a489049838c7e192475c495b9d26118474b495783a20474498486985b24032175c11f224100be10089ba800f026c01781e3000e021417587a7850e43a2175c1ed1b0a35e40428d8306a204cc8e0402f910e001c0f182eb013607b40428287005e38d47508e93023a08041a8895720ce260a175c08503d207b4175809b005e0212175ce351d723794750805b0292047410088691d2601ac04d82ea8f1f0fc410342eb92ae0bac32b8e3e844f017c8858e2e816f38bc02e910b1c6900be08e90ce800f078c0428007110e34cc143888701362d1c7538201023a07b40f481c700b600bc2618de51d423a4c0a48351032a0b648948262805f222c4ac4007800e00ec042802f044e44b46c48629087a15e40f481ed228e35c46c28d9106920ca43c29043016d1e1631490b2844f01b47678ed281d72cb40c98b0a805f07a444380070076078c04281ed228e00bc314843d0af203aa05bcb4b09fe02da075c0eb0136080408e888b12b503ae1a48e351c7a047426180b7813625ea017d14703c6021444381ed069244bc69d8201111637a423090f0800f071c0f18085000e07a4696802f0136250a017cd2d005e44942448ea6805f221c5a3805b0f0a116c2618d351bc60284017820101d61e2c3c787810f4e02dc27882268f0b016c7558d370066121c0508201016e1dfc3c287890f4e03ac2738226968f38d422d8e329227168c25b488b8bb60822003c007111607a40f691471ae236146c883492011222e0038041083a078c042888703d207b48a38d2d069241c4261899112262d1c0478e3d11160804563488b841216744454e3d9ba238c41948e3ca0e3422475050658baa0822812c149005e02843af4e3fa04a26424c2c5471fcd221e0369060800f021400381e903da451c6b883491a5a36146c88329013624f2244c06d1d9d001e0498007050e001c76780410c5210f420e81e303d207b48a390df0af242cc0428d2d0282221c445895b203e1222445c20704120ef41df859f02b64192443c88709ce222a4adc95909ce256a244c37506923fec83884891c7e130c4c2506787ee081a244cd371bca3af475f8113098a419a003c1e3010a1224036806b000e44b2769cd8d03da451c6c287151b2137a675c8ed31bd2130c1948ab8a28311f4057510f97f616a269dce3908c238d2003c1ed225e07a40e3910f082e118402f8e391a763a5c6f4835102920804050802f0462065489380068913021404d84890882118489681e903da451c2618d2d1bd244bc1a48ed320cf0ca44bd44898082078c042848920c23622244c1c71a5a418471a8d3703d207b405084891bca44bc0178403040202dc8338224a21f3ae4897914721e31c5475f5071840238ba7fdc2011c6138fe1a883531c7d34e624390b683c701a40f1800d03ca06f40e083f71a723f8a753cd8908b6361a74fc649224134ce8878eb908ce3aaa0f1c069010a41c483081e3050e0a3c7478d851d42047c324805d05b2130c133910b0f72116c89b8e9f01da18a4050843b1a6612c435c8ea683c701a404290712282078c830808521e24012752c0a70942)))) (q (q (ReplayFast.packedGroup 6 0x10f2750c1cf01053a7e2b2855f0b51059e0b382449d2f03bc0ea8d209ae3185c74b49658a821d82166c0ef1a4204b416644c78c52132a166cfcb01de34844b28f9100b2131c166845f1ad23db401387931c4a35c43b9877120de041c6f28f0f05023b6415a823f064a3a6e1428f3a9ae31e4c71280ef1a4235a4013914c898f3f2c4b28f910c8203bc6908059098e3db43148d711e1e0b6c3fc82671f561ef422b84cb010e009c6b44d71898e3db47e589651f2219040778d2100b20a0476c8e9b005635c47d54e9b8c52132c6b480ef1a423b6401580870ee641bc15a8e3f047e18841428fcf1e760c94712804b1309132e02382d2898f3f2c4b28f910c8203bc690805918ea31e401690d9010e131c26584c10ee61dc481b906f020e1da46f2844d1e1e0a0476c86231c7e3a5e8b590b70b661454748c4951c7b201c3ee4de58c8645524b2cb6d1f9603bc6908dc91bca3cec4b281071bd20a1478749659bca3cec71e80ef1a42045c0298fcb0ee21dfc04380831d2235a405089651c4a2d6c7c88641099e0a144348f0e92cb3a446b480ef1a423a5c7b6845f12ca3e4274bce3d0c52012c145843b1db2120c15a80b89d230b347c880ef1a4225963da89649c7b03bc690802b05163b626f2c0ef1a42379471bc02d00523db43c98e249bcb03bc69081171f96014c6f287730ee241bc0838de91e1e19441408ed91c633fa46c98fce9bd3190c4264d93864e364a6f2c0ef1a42021c04181d303b23a1471287b50f263e4422f8f6c9bc31ed47c84aeb95d63e426c9c621048934e63118d389b23190401381251ae3130486c467588f619d269dc31506e52db63278eac82cf2db40b342cd81de3484166845f008e3db25aec08721ca099a5adc0ef1a42072c575c7b51d09279e0778d2112db117c3798f6c92cb073c74242cd81de3484231845f1b2503be4b6803b12ca3cec0f689e71f2201b404e813b026a3eac6e48d7112da279c7c8806d0076259479d81ed013a0a3c7df82831e1e04d46e4913b0f7244dc16c810b01de0b324f3c9651e76279c31e8de493cf259479d8de512da00ec4b28f3b13ce004c03580671e1e372489d87b720de1aec7d5813b05123b64575845d1eda12a421c80d10a820abc7128035105d2bae4f3806b1e1e019c6e4913b0d763eac3de87f700a2259479d81ed089a152c5ae858093cf25b401d89651e7607b404e8283027604d47878fab1b9211843bc496d92ca3cec1418f0f12da3a14030828f1f7e18fc1448ed91ad200c415a882f0f52041c8b98dc900ce099c16a81ed0d763eac09c89e7013925b66b489651e760a2414782831db23efc78786190c7e38fc3d48107227637246c2813916b630047c849659b2238dc7d58aeb12da35a4095828d1a763b640cc8e85056a1ed482989651f22010422d8f6c9a77060c71b8fab12da35a40958aeb1b220dec14682871db206647878375056a0d444b0496d95d625b46c8837b00760a1c787828d20a63a141ba83511a763db48a386290f2643247e78e25069215e419481cd13c534ee6c8828d1db200e43118aeb050e3c3c71b8fab1a760dec0c183511c720dd43db906f1c760914712838b03d204cc4954aeb9c6e3eac6c8828d050e026c76c8f0f1bc2372409a8d6903320ad42018e311eda12e46f4848715de0e1c1c58ae115d60fb47ee4e319b221e4c7484de19c6e3eac6c88d3b1c620bac1008e851c7a1ed43148f911eda34b622d877892db38dc7d58d911a7625b46e48e311a5a0a1c04d8f0f0b0201748b982eb0a961ef43fb844f1f221ed41008e849a5b364471b8fab12da3724718811f1a760a1c787805d05b245cc43487b90f7a028489b87f71ad2378401d8581013a152c036844f1f2125b66c88d3b00ce25b401d8135050e02748cc828d1e1e071c0f28e2508063b64742832506a238e4853838e92db35a40338e371f5636448348f9112da0a3404d8ed90332160c15a80310a463a443c98d2d1b123db2748ce2503ae267a4b6ce371f5635a40958d911d220a346b4812b1db2066415a896509ce25b2748cd91233238948348f911c6e3eac1bd899108b63db48a38fcf051a0ca41a4897a9c6f3a447e58b5d1c6e3c3c6c88d3b0a1e042c09d8139012235a46e49069014201747c88e93899e21a2748cb5d1c6e3c3c6c88d3b0c96143c332828d027604e43098ed91ad2372471f8e8f80ba20f48b94de183ca37847424e37850e36467df87151f9e451c7b68d911f22117471b4d919b223c3c03590509c6f36447878fbf1fa61aec7d585eb0e2a3f3c8a38f6d1c6e143c09d8d690066141c24190b70fda1d9c71f827f1db136467df8d911fa61aec7d585eb0e2a3f3c8a38f6d1c6e04ec09c8d691b9200cc89d87b7206e198c85b84830a0d36467df8fd30d761f847d54d3b9a763efc31d863d1f9614dc7c84d3b9b22192469d4e3f80620ad46ad4e3d8d6642cc7e54e3b806e0c941224b5b80ca01a40f2809d0016009401f803b1db235a415a8d5b16b61ea271cc06106a209a2166c2cd1d0938de30b86151eda451c7e74e3587ba404a718c4c31a7535c62628d709c5f016c3c48797231e03a26f4c4dd1eda08f46b4819909720ad424389ce9bcb0a3c7df4de380ca19248aa4de1823603ba6e8c4a91f55364e7d58f6d0c520b4a6c8c2871e1d363601f81989b13188c6ad902f22d5) (ReplayFast.packedGroup 6 0xb401480271eda38946b4814d03d625b476c814d0a820ce40bd414d92da3b647df8005059a03bc63b8f3b0e2a3f3c1a0854702f60a6403880a50c6e107411a802302a205ac0b6825d087e0b0415e80c907920bc408140e381de34847df84650c7a105c4b68ed9000a0b344c287730ee21dd408387690f2e1f1c22680e3029a060c0e991391e1e01c4177827d071e3cec1a787151f9e18d40c781ef00920d04096840304ba0abc186418f800a063c0ff8b4b032a38940a38224831f225c08489b7013e063a1c7c07116b108962a187b283a70b544b68ed901de34847df8465130a1dc43b4863d029a041c22680e30eee1f5c3cb8005059a074c787807116b209f41a78f3b0e2a100c7e7838f0c6a0c8c7e9822503fe0424082800b014a02a40a2825d059e17ac39883d90eb108965a581951c4a051c024854302fd074e7df863d01de348423289850ee21da4226814d020e038c3ba87a51d6e064c0e9414d800a3efc31e80ef1a4211944c287710ed211342a58e85020e05347878eb7069e44e416a822503fe1dd43d280e303a50896037904d0389074e0778d21025a0c04112414d800a01bc4b68ed901de34847df8465130a1dc4083863d0ed2113407187770fae1dd43d287730f020b345ac82ef04fa3cec0a6801b035a04220a6c96d1db203bc6908fbf08ca1c547e78635069e0014037823508060e3c191812d029a35a402280a50212008c0d28898829b100c11281ff0212002c04f87e704b9038e2a5896d1db203bc6908d8503a63a14071827d0299038e0778f0f05323adc1a786a301c5074e0778d2103a6062c79d8eb704fa3c3a6c2c00500e201bc7878e8503163ada4c2c0ef1a4204b4043496d800a03bc11e896d00e20a524b6cfbf12da3e444c28d6901de348402c8465137700ac09190dd0c312616077823d1f7e001416680a5052a0bbc08181371b0925b6166861500091f7609080008e8b174c3a5461580e610ba0cec0450289066e29489ba829b076c79d40e39d2e3892017d03700ae08c401686170ebe45ac85b84790b66135c3b687dc800b00bc07181eb000a03bc6908dc900a618547b6802d029a021c3b88107033a3c3c8b9802f000a03bc6908dc900a618547b6802d029a021c3b9906f206e038c0ce8f0f0bde192431f8f911f7e0a2c76c8e3f1ad2010c25f801520d100be00280ef1a42372402986151eda00b40a680870ee2041c0ce8f0f005e0d3c1ba82691d6e25b2017c745005e066c4c28fe30bb626120cdc0e303c200be79d800501de34846e480530c2a3db4016814d010e1dc43cb8107033a3c3c742883906a2439c7c8863903363cec0ce8f0f1d0a0d440778d2103a61d146e48207005d066e0e382010336152c2284745859a1d147e9498581c6053c00280ef1a42372402986151eda00b40a680870ee21da40ce8f0f037606fc03b854b1f22192422640059b9203bc6908115059a03bc69086151eda11ac7df864b08be3e44228854b0f6a3a140ce8f0f1b92014c4c287710f121e5c0e78201227e001416c80e8930b18547b680ef1a42117c7c8846b1f7e1ed4742802d1b92014c750461581c6067478780ef1a42372402986151ad21e4c2a08fbf130a3b640158b5b1d36021c2368dd10ec12d6e3b88107109d2616071804b0a8218dc21e461596b63efc071804b130a3f3c30a819d1e1e18fc0778d211b92014c1668541087a17d42fb86371db23a9c3db90f304cd3a9e0778d21004e41bc6c982451e760c8c71cc1eb02f5378630091d296b71e4c071496d8c7e3e443da8fbe81bf1dc43cb81070ee608c471c8351029217c413180df16950b7e192823e81c738940778d2101c63cec0ec819d1e1e00a46e48053022e0b645ad80831f7e1dc4083917304c60d4474286491bc1038e0718e24829b3a6c6e440e381de34846e4811512da3efc0ce8f0f0c7e03bc690837b005208c46e480531f56021c3b881070f2e44e413482df01c641c47c8414b8c6e3a9a071c02900a6021c3b887690ee6105c86c844d099a038c3af8149029a052c818c35d20621562838c2cd01de348432a8bfd08a23a142a58149039644fa7d5c0ef1a4200a402982cd08ca3e4432a8bfd08a23a142a581490396020c3b88797227d2d6e0ce8f0f01de34840148dc900a60b3408b913b0f7a115c0418087039611947428f910caa2ff24b6c0ef1a4200a40ce8f0f1b92014c166864b1f562d6c7c88649022e45cc3de845712da021a7d5c0ef1a420a2c76c80291b92014c08b90411f9e189c85982cc9d3703bc08a8d20833b06747df8fab1d354106310832b01061eac1224fab81de34840ed819d1f7e410476c8dc9059a195c7d544bf8c4612fa833c5d91fc541060ce82811f7d1b1e36383209f5703bc690802b022e014c0418e318ee641bc7184e2f840238ba0cec2cd0cae3eac0ce5009903a1552802c04708713eae0778d21200a3db47d5802b004e3b646b487f1095236127d5c0ef1a42119431e8dc9022e43642618fab1fa617ac283850f095204f2802c63d01de34842328dc9022e014c63a8c79005a185c04390d90ee61dc426184c9099a40dc3b48fab216e11342418d7101623f4c7fdc5eb027a143230cc6191c7d10fe31b804d087d19c61f68fda855b19c4156419d833a3e427e5c6070bee1bc2166cfcb059a1ac47df4ed3804e014c8e64ea7809a)) (q (ReplayFast.packedGroup 6 0x3fa439e51d580b205b28e9c41d23a60ae447b848d17f20a0435b8c34a3a72e9c14091d18d6e2eca478c1fb03fa23c44778022a39b0adc5d351c7821640a2852c5c107be42928bcc22322f14706135839b053146fe33785a8a37b088449151b9835e06d401151b78ae2145c2c1427384e60a528dac2a905f146c620e8421096946ae2d78494a3531b7c3728610836f0fdc2ec81b72135468e30085f50de146861fb81a5040d467e26991978eda20828c7c5d9034e426a8c1c3f70366081a8bdc94122f3086450b51759eaa342c22f8f78a197116c2348ce69fff16d436d872d21963ffa8b8c66d090145b604881429d370ee41da826d1d35457e1368290917f0e6c138829085f7175c3a542f785f60efc17b482d8b5e336c4164867917e219c8af516184d60dd21b9c70b06e5065e135819705e9457e5388307145d455e1fe874ca2ab16f42e987510bd9454e1f98755222143a62de90e8a29316c43f1514587b60fcc3a9840ea27f0e3c0a151378a3e056a897c3ef202d38c61ed873a917f22fc50c88671c6144461eb839f081914be297886a9c6338c4835c3a320d50dce0d583729c6338c451783db07962a1c544911110de209c2d885c90bc244b62768a80a2530fcc892c7530819444633f872b0b622a1a879c3ef1fb543a63ab873aa1cf16dc39548c38d92148245fca1921d2439c4338a2f118622fc1f9882b0eaa42542e98a890d3e1d2c1ea867f0dea43cc2d585bb0b721cac34c8a8310d61b543b58fd10e321a741bd910b87ae1032879c867145e2a2433f8a190bda2a0426e85050b9e29fc34c85b708ee20b4432903f0822135c86a82011d0d08363aa820ca1e3141c7d650e99352085454350e7935208444a15023a0460cb2871c3b9076a0edc13582f50e7e0dc286fc5b71059433e1cd8290892b11dc24a50c38ba217b2856c5d30e9d14be40b852ea14f09dc88c509d8cd618b4349486790ce2862844c3970811421e2f09081904e21725a5c249062e0d0a433cb4b10ce29c2838c4f70bc13a9e2de83e10ba61d441fc873b0e961d343438ea6a09b0f748404e97818a41c2742c2a307fa0be2433c21712862d2c4338e971d0a29541ee904ca1030c541248342a0e302fc011504d81360924180829b0522290c32882a30cca1894165503184920a427f2c57915053e462cf84ba9d0b085c4a18b4b1d0a219c74b83891f22299404d8fe521853e461888f909fcb0a8c1fa826b05220a6417a824d21653f4e317843c9f9f09c41b74e9796963a5c7424fab86221b6c1974e979696219c74b8fab06220e8452a4fbf8daa16d438c83410e513eae74b837b1f230fa42bb8579150a2a0c2e681930dfa14548184f6d8b4612ea79dc0c902893c3e23b848e9db31d4439c47cf8b9a064c37e8ffc865f0f4c197479f87d217340c986fd04060d743e7879e9d4f194c0c04e9796963a5c4334ea58a36056a74dc0f705e53a5e1cd8a649d0b29c410d8a869c8b173c0738202969738dc5a5432f865e1f2c43587289c6f0f64718c3f3202d389639782ca9ba30f6423c4dc988ee135a6c2c0710045077e2fc81de9ad304b46514b4b969626a2690c0670211336e4378b59904e17825a5c1c7042a2d2c5ac8866997b03241674c798b6a1f8a63ac33d0d392d663988a8696970f644334aeb8baa3fb24f3c3db08f10d5e1fd8356930b1964228496d87b21cc244cc5ff0cc9225e811832e90133f843f147d786961ece1e182ca8eef10241df82ca8e630fcc3aa840e8d4716d436a87288a8f457432991d2897f205c295447987de103a225c5330b510ece0c5835c86af03e48454355874610421a0c76b10d50b36404886e857b21ac3b5871c856712042d442b1854e1a4a102c04b2141077e303869283a709ac179418f80ee41820a6c3ed01df0e64206406381de05340328063197905360778cdb00c2330a077c05500ae016472240e38c4638fa051c1dd09dd0226029811701050016166800501c618547c880a30c923c3c1428089031d028e22586a30a8e0d0416680050c2a3e440a680e301b203bc6908c7518f20224742816d031e0a147879145045e105c3b9877120de041c3b48d5b1d6e43bc22682b305620d5c1aa819107661d7c23c80a2831f00140778d21029a1a8c1a0844b0a8e05b46b480a5047a0b341488071031d022616680050c2a3e443988771020e074c3b9906f206e0224712814f00de112c3518547047a0d040a680e301de348463b816d1ad202940218109040a0af47b684bf03be06941c78290857b010c3148ea505791cc63518341029a2612225c2cd01c6192c8cb4089859a001430a8f9101c61cc479d82851e1e1924351814d0c9603bc6908c7518f202240e586650de6184c2fb8f6d0d56112c0e94089859a001430a8f9101c61a8c1a0814d0c9603bc69080890ee2041c0e986ab0bee1992398c6a30a8e0d04166814d01c6192c0778d2103b238c404446a3859a001430a8f9101c6192c4f345479db20b34071843f8c5642ca1a0c0e301de38dc69042f180de3f9215ec5390879074e0a68005059a0b541778f0f032b1924133418f85de0e3c08483f922cd05b671f812321b905460a781e10381053607180ef1a42015402c8aea81c70b340778d2101c6014402a805700b23a147878f910cae421a071c005059a038c30a8f9081c703bc69080e3004a) (q (ReplayFast.packedGroup 6 0x14140828b182a43dc613514d80ae3fae1408c1499a3048c57b808717de01643da8c468fbb048c07187b108ae1f746319069188e016422f80868fbb038c3d88457024611ac76980870d622f3c02b8c6f23ba0bbc60a423f976a00940268041009647346028b9717c2048c11f8af717de3fac631882f0f52041c8a687dd0106119402b8c4719a230528a6c1fb03f2071c0ec9135037a309c1a7856b06ce311c75b8c149fd7009457b8bef0f6a311c02c914c95ef01540e58082847f2ed43b9906f1ab608fc30c86210646318c638853f23461bca389c0a1022202e2222caf707760f1c167819b0e263fac15c85a70b361114212848d097a28c2223c5eb081d11161dd83c7059e066c3898af722de3fac15c91eb024e24e42178b91057207e4433813d23ba28cc16a82ef088e11145c58267107a090a8b7cfeb0572049c04b89389fd72e04020803f007a473435b8bb31fd62e8c5d38bad0776166c1e285a517720d2c2a4916e95ef2bdc8e88af7238e41a45d751c795ee1c4c0cd91c717421adc5d9864b23ce117c3798baca3cf009408b86b71766016404387730ee241bc08391e705022ea43249172a3cf2e9c30e91e6a38f00948e38bb108c6476a8f3d1cd1ab62e9a8edc05903fa07e408482ef175219248ec51c7a38e016401291dd05aa0bbc5d4864904ce476c3de8bad08ae012c04181d517452bde389819b004a2bdc8f3805923de1adc5e691dd05aa0bbc609864904ce47643db845f20de30d4121804d180547be09182b9004a028435b91ef186a013460182430f5a1e0c05a51ef8246117c4f951e7885e1adc6224c5d80ae18fc8ec4afd88da18546224af785721c4c0cd802507760f1c16783c515ee08f430e8feb23ce2bf402c816d08be118c6188c5d00960d2c5ee91ed865628a257ecfeb0c96048c15c807d07760f1c1678939027e185457e51e795ee187471f87b108ae1c4c0cd802503fa07e483491ed02da3b4c02c80571792479c60751ed9fd6192c57e845f0b36192c2d386f3097a30fc2f5850695fb166c1dd873d0c3a38fc3d887eb057200941e382cf1896169c2cd86f3097a30bc24684310daa2bf257bc7130c96066c57b8c098c56199257bc2b907760f1c167859b1fd61cf460491ed0c9601f42d3859b15ee1bcc25e4af795fa1bcc36b86d5009e2b840ba8af6a3db192c24686f317f147a60fe81f923cf0bbc08449f3891a27ca8b7c52906562b8a389c3c7078245bc17c819b07760b3c0fe81f90e2647a435791e68f8b41bc3e251eba3d601340208b88a3d72e3c01f8bf8a3cf169c2cd8bb717320ae402084bd1876123404b89668e270f1c1e0916f05ea0be40cd80250e26479c30e86b70d5e31945db865116da312402c816d08be1bcc61d51e9821604028f3c6af180d45be0cd83bb078e0b3c38986af22dd47968ee813ca3c701540e591ac81ff07f40fc80fea2df47346038bb7004a090c3d8845722de01040258b9917c647862d385a10b3616940fe81f903aa02248eac10920e545be5db85a70b3612f461d848d14611c4e1dd83c7059e169c0fd859b03fa41e425e86af18762edc24682b91461066e0fd81fd03361c4c11a802322de475415c91e0a3ab0f1c1e08c6f23aa0bd460a82db1155475614088e98d62318a389c19b07760f1c16781fb078207f438988e905ea08dc8ea8022a3c31abc5db51d5a39a229a474d1cd03f607f447891e111d231bc60282db182a08dc8ea802291d323c40fe81f9021207ec0fe91df046e008c20e88e8a3c323c40fe81f9176e0b740848ba0a39b47848e68bb48e27066c1dd83c7059e169c0fd83c10b3607f425e841d004608dc17a91dd23be23c48f087131769478615a82b91809477e8ef82dd05b2305a8efc5a70b42166c2d28bc305b641ca8eec1fd03f2042285dcc0d05b22f1a389cba917422e9c16c82b711e1066e0cd83bb078e0b3c38981fb03fa45bc15b82b9174e08d401190bb0d722ec285dc2b9083e2ebc0fe81fb056e2e9c83c8bad175242ec8edc0650c9220345c0802d08be476285dc6090c060f1c1e090baa3b307f40fc810920520b540858b5ca3a74394043516f87760f1c1678b7d83f607f447cc8a3114e008a474c1f911f223dc47480e7178e12345d0480d827240a20cdc1fb03fa2ed40cd8023046a301415a83bb078e0b3c451419b87760f1c1678713182a2ed434f81fd03f2107420f8c39188e00cc32480650336301415a86231ab620343d4419b982a107c62380650c92107461c80330bf607f40fc825d0336318c1468b970246117c0438771101b041c8b987f784ce45bc5e7419b982a107c62380650c92107461c803316fa0f1c0f883c108ba185c0cd91d30fd61fdc8b590b7137e43bc22685b3090a14542e5877d101a135c06c82d905e622aa8e9c0650c9207f40fc87bd2276099c35d8bcf05aa316407fc13901fd066e20e8c39083e311c22e865f182a01940198b970532048c19c833b010e2f846388773206e066a389c1fb03fa08dc01191d3176a4764602827d0502309c631871318f61cfc63b51d9856a229a8ead1d918c6107461c86230066107c6238287172e117c8ea51d9883e311c20e8c3908ba23d28e9c59b0b4e107425e91d3056e23dc8ed91d10b36169c20e84bd056e23dc32b83bb23b1476e15b841d0cae0eec2cd848d0d6e30d48ecc67d11fa) (ReplayFast.packedGroup 6 0x17bc426826723ce2f3211fc185047e0ca45d98c65172a47743af90511826015c6f287b720de417c62e804b009230d40718c028ebf47740c28329172a2ecc091823f18ca0f1c0fd83bb078207f482d82f9179a0b743af90790592300c15a813d12bd1d7e0c28329172a477411f905b17662f346328bdf186a1d7c8288c128ebf10540508053004e08c46f287b70ebe30040a48beca3bb06141948bb3047e02d41e381fb07760f040fe8c4523ba0bd411b91e5188a2e5461a845f0fed47860fd8049067207ac0bb51dd830a0ca45ca823f18ca2ecc8f0823723d230d422f87f323ba2f328f4cbb3016a0f1c0fd83bb03fa479620e862f20f2129c01182c9009647ac5ef8c03056a0eec1e28c67069647b28f0c23f030a0ca46328641172a01645d98123004e07ec0fe8c1305b6099c3de8457010e117c855cc3520f20a52194c0b5078e0eec3128329059219941258c5ca09319343a74ecd9752305c60787f3178525c617a91dc8da7009c0168bac865302d43698329025a08fc05a8625078e0f044b8918105e9320e1dd83c1081125c64b891e507760f04223850e92e3477409e896392e20c0417f8962960f412434a497192be0c1c4b848998c4605b2434c62511321a5a369c625094e1a5c2ff86f2865308fc5cc8b81078e0f041948b8b05ea190c8ee8b830142044402e8869099e41a45c84329847e02d43128b81160e1a6434a866703fa07ec305860900460ca45c786d303fa07ec05a86250d2a182c30480230c0e0a040278b9f1d9a05d437646d3890600cc8ee828117062e240508111056a188c71f90ab01710ca65c78b99078e0f0419486d317060be416e8c828da7120c5b68b910c820a141408b8d1736187c019841507760f145c48345045e0ad41938e3f15ce1ea43d8875d0fd61b4c2184c8397360eec1e28281050a2e245c68345056a0c9c56b4329971e2e6c30f8b99078e0eec1e0859b078a16945c582f505b647745c1805d190601241458b850a920d1c1948b8c99072e2c5c48e3f184b20f46f24b07971e30941458b8d173e1cbc5cd918d0c9a1c445ce43298a520ca45834c25973246345c486390ca2193c5c58b9105b601940718247907a099a11fc247047d1fd60158027174d08fe05a823f18fe06145d98b95186a009c3fa8c0301c6188c3d8845712a205b47698057179a47a4609495188be10bc62247f58c621fd43fb423f816a06141e383bb059225441238bb3055e18c43fa8123004e10bc6228059184a18e462e86530cae01246348c1317be44ac0438bed0ee208fc3b4854b190530962178c450246009c33591d118d2191402c81fb03f2021c3b887750ed21f1c355883b19060b545f6854b061a06f40f384031849474639f8c6a97c70b543e3830c848f192c1234951830a02d443e8b9490ff32045ce487d8c9646323fac1fd03f641e421787f521662e523fac7f508be42cc62247f5a16630d20c2c0b5078e07ec1dd81fd0fee2f8c0c287f520f20b2463f47f5885e1a6c235846523e11a6e5c8845d171d061605a8be30cd61fdc1e381fb07760f142d281fd238e10743179079059206145c08b8917260ad4018861908c204ac3d68b910f06195430a9131170604fc2b4871310fa120c30884370d361b74367418587760f1c0fe81fb0fee471c83c82c917c607e42368465234a2ec43fa8085188608bc15a86190c2a44c43d487b1027e2f2c2b5845710fe2544050805317d6061404451c7a38e11ac2368c30a38f2e4c2338b8e97c72f8c3fb917f08da47428c4caf717b92f8e3fb80b523ea45fc235846517c62e9c5d68baf005618bc2538205086e416c5d1853f23122e845dc80532082071c0e591c697c70f1c1e0802723e6416c17c86b1180e30ec30c84a7040a1ec45f1845723c147d63fb917f03fa07ec83c846b0d6230ea82dc3c7078207f40fc810920b63ab28f9c6b1189147c62178c2e98ff18bc63f51efa0a20a528f5c53f086d479e16a91dca3a31ac462d51c7a29a2e928d2c13102462ec28c4c11702462e828bfc6b117311fce0508111099e1fca63fc4a70119306e63f86570ca6306a63fcc7f0cb6305a5e9cbd50e7e2f4a641c059089930b639f8c2c99031cfc5cf4c7d990231f4641873f190932063168c8118fe45fc6434c818c5a1b0c8c48c81183a1d963358764a2df17fc34b514d83f607e42b581bca22f0954164508383f607f430691169ff718bc7f5c4a708753346243845b122131ee25b869698bb07ec0fe91a491d30f1c1e081fd03f2192c32882f502111f76125804e888b092c34b4247a31a02d211fc1fb07820f140fc81bd038a079c1b8419b8f56020a05ac19b07760f1c16785a70b3611145da823f097a30e43ee8b97007e473447480b482bf04ac2438966816b311c05a8bcf101a3164243845b15e902d6623803f180a188c117803d17c2105401280a10222017c49c80b5012a1dfc3c3899f0eb61ec40af824691d310bc2228c6f20d223a23fbc1f910cd1f76222819b047e30e45da80250fba301402487f718c611ac63d8c5d0d6231ba62ed1dd05de317460a4c7b888a066c11f8c39004a2ed42cd85a7097a1f7460280490fee318c235807d179e3b4c3b99037137e31647fd8c7a8fef30e43fb845f20d2311a3fbcc390fba30145f08cd10ee2041c8a69083188e3fac0fe81f90c9221343fb5083a106))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffa0ecc1d9047e222219ac8ef11e108fe0ec902903b206143af83bb078e0b2419a823f0c2a1e662d385a10b3616945d782b5221d08fe04b8b7c83b30cd41e3875f03b2061405a83c105e6226411f91df14021e6401882b511fe18643d687b10f061fac48189bf2175240e31780410876120c3898bc90082220a47fcbcd05b2304a3cccbf705b22f0211fc3c1078e0bcc45481d9113204ac1e083c705e60cd40c285a703f6166c0fe88e9096e08fc3cc802291df025c4af48e983f607f420e8041004522661e083c705e60cd40ec8185175e2ea45d0811f05b21e64441cc5d20bd1e662d3859b008212dc04b897512ee137c4b9433583b206141e381fb078207f4441833505e61e645d48ba1023e130c16c890312ee025c011479987820f1c19a82f30b4e220c1dd875f059207640c2859b11d223bc25b8899090e1e6415a8af48f3304ac5fb87991782192426180a105b2472a477c3c1078e0bcc47481fb03fa010462e80230c1623fc35591de91d307ec0fe845b1132010462e80230c161aac8ef88ef12060ad4821489997f22f1c60682b509860b6456e433591060eec1e3875f059207640c280b5066a226447487f708c223e622d8c3491d307ec0fe804100461fdc1dd83c508c23f4c601853f0a820ad46338bdf06960cac4794899816a1894474866491130f1c1e08970866b11040fd83bb078a07f45d48ba711120cd402080230d762ecc3c9914710fa2e8c5dc834b120e0cac484488983f607f44448bad0c5e0104011860b0d2d222622d87f9176e475c442c6bb1765220e1dd83c70ebe0b2405a85a70b3610742fd860918f51dd615a8bf88ebf07640fe81fb20f2169c2cd84b7046a061401f8023047e07e43af8bad08b6219a3afc1fd03f608d401f802320f2334414483bb0782102460f8403117908fe20f8baf185e121c46341d9830a07ec0fe823f1886107c0ec8329846a00fc01141d98ebe2ec48148bcb0222076211fcbb1024e08fc0c281fb03fa1d7c83c8c3103f20ca23afcbb1030a0f1c0fd83bb03fa0b2404282b50bdf025c47c444585921a5a194c28d18aa1174433423fa05207666088bb1030a0f1c0fd83bb078207f41798bcb05b222144418023007e0b2404282b512bd06161e383c103fa07e411f83290bde2e4c62191a50eea316c0c282f51822042416d813f1796133c4bb4185847e17bc5c983291886016444491a51762061422281fb03fa08dc3af8085056a0a1461181d91242008c20e8c3108be2262490c0591242012c22f8c3083b3308c5ee81d903360b7a490c2b5010e05b43b9862320de30c416f8ec48ebf08fc0c28329050211122f7c75f1816222427185ee920f241c5d7488983f607f43fa90790da517be60583290bde2ebc231823f234a1d7c24180b5030a111431283bb0b36436431c86410c9219145db8ba9177619ac8ed82370e7e1a4c09f8889030117be0c2823f065211143af84870bde120c05a8625078e07ec1dd81fd0d6613dc61d8c3f0cd6475c34982c90ea208d449090588bdf302c013823f234a1d7c24181850652111405a83c703f60eec0fe90790592475c35984f3180e312402c90d90bde05b23afc75f181536461d08290981743943bac0b5030a08fc194887d08891d7e05a8185047e0ca422286250ebe118c35990b318911d7e11f8185065211143af8774920f13045db4775816a189435990b3176d1d7e3af877507760f1c11e82c9145d1dd611f81850652111405a85a70b42166c2d28775221e18946c891e88eeb1d7c013823f234a02d40c28329088a169c0fd859b03fa41e425b8c0b05020a2c6078c2100ae021c3b987710eea1e0408387c70e2637944834c0b847e009c8d2805921ae01642d3823f0b3607f40fd9079096e1d7c01391a5030a0ca422280b51816021c6c887730eea1e043e38713120f0a0411a81fb03fa4754335864b23ae1aac125824905aa008c48383890619302e0138c0aa3ab169c1e385a10782166c2d281fd03f20bd48ea4c0b80b20a041458c0b1d9619248ec8bc48ebf1d7c3b881070ee60ad411f91a5016a061419484450c4a47748f28d9123ce47a68598c06a3cf364481b82af004e169c0fd85a10b3616940fe9079096e475c61d90b70bde4364261907323b20a0460b51e5856a0abc2d381fb0b3607f45fd9079096e475c6248de50502303a8eec23f030a0ca48ee84448ebf0ad411f8185065211143af91dd80b2015c607828117f51d7e013823f234a021a222c5a703f6166c0fe8bb3172a315462291a508c611143af82b523b91d7e5d98b9518aa31148d2844508c6169c0fd859b03fa1d7c8eecc0320f212dc53f475f888a0164231802703fa07e46c8808702da31943b985ef0f021c4c5e691d902120bbc609444580b2118c01381fb03fa121c61a9079180605b42f784e321b10ca611f818520d2315419486b318c90ca611f818520d22e5462a8bb303fa07ec20f8329046e008c01280b50b4e166c8ee84b7186a1d7c601866b0c6211123afc4690ebd47760c29069176607f40fd823f078e0eec83c82c918060ad45ca91a50c2a04fc49c50e58d662e62855c08721ca3792762c04b17b907665ee81d9184534e602b8ec51bc90ca683483288ebf038c8178d38865308fc0c281fb03fa2ecc5ca8c55182642ac02b8123004e121c23480870ee61dc481b8107216e) (ReplayFast.packedGroup 6 0x3fc09f80791206311a2f8c5f1121b118c2368469188e318c3bd8c388be302840898053182a17c45f780271da6241e3b882d901d117c660a80530f123b4c3b887691d96311c483810704d20d3c2f849078c8e116463b478988c611b462387b518c517c63b8876903f607e47658c4700ee15ac0e2418d85c2190c262900c81d308c43c4810704ce098c07485f1031a1d6a482c57708a1240e26189469157042c082488588c62bf243fc00902110b7e0fc82df03f22212406cc5b1bca30423c3c1cf1a711dd60ec806d178e11745e445ef979a11845e44351860a13142618c48860b169c2d0859b0b4a2f2c83984c117910b7e49b821b1299090e0fd9162806303fc0188b8300e22e2c0378b8705be090c1458b8d06a22e041828b9705720eec1e382cf078a0f041b7815f12c203dc56c830108122ba2121c0ff00622e0c0388305172e2e042f7807317222e2c0378b871712090c3d481071d6e0d6443f45ef8d5e2e62182c2df01fe00c45c1807300e22e2c03783c7078217bc5cc82f505b60c14326918c8bdf21f416f43358e7e0602192c0f70d550b7e07f8031170601c45c5815f17020b7c16d8b9905aa2e540378b8700e6002419286b7172d0c965c883250cd62104355865317390b7e5c18071172a01cc037829905be03dc18286b119022e62192cb9108c21a6c7fd8b92860b2e1c5c58b910b420f041e285a5173a0de42b8855306b22c3a16fcb8300e22e2c02880731722192413386b7172e1edc8378619171218c40378b8700120b7c157825d07420ce45c281c912450b7e5c18071171601440398b910c92099c3dc87c703f20c3449c8249126e0dec109821b124625341cd893d0aee24fc188879f129500c607f8031172201dc5c3807917160b641e080d9078e0bcc19241858caa41ea018c0d902be0c140188b93027e17bc2618281172a11844c84031860a0cd416e8b990cae0b542208417170202840af80ff00120f1c1dd83c5006209f41408b95030a18dc7fd843d22ca0b3c2a0834704b906162208b8f0d360612018c65701fe01d45c38b8100a200242d383c70776166c1e282c917120ad401882df170a1dd45c6829b0f262e3c7f4887d17360d145cb84bd064e1234570477583f607ac1428179172a148c2a0869b1b122e3a16fc031056a08bc0a4875b0f52186416f8b95050a2e322f7cb8117120ad41dd83c7059203640af8b93027e130c4b4433581fe0c141368334888f1a6c5ca433581fe0c1403a8b87064b03640af81f9027a08044a9430581b20f1c1e08b8b05e60b640af813d1275061683d89f3172d057e07f812d024e046c5c08067174103fe05a818502be0f1c1dd83c1064a03fc164824d04961a2411a827f18ba420c3088335016a06140af81d907760f1c07f82c904963174126823521060c943448611083e0a2414683c1081217bc185890c81ff02d40c2815f03b207ec1e081fd01fe08d4318803f04fe0a3412e8023083e111c7ee83050bdf049c3af4305921a0c1447a444798ba0f1c1e0833590f604e4179907b23be22aa07fc325016a06140af83bb078207e407f8867024e0cd42f787750f0e026449b8923042a084c4a6844712811e1e0fc8867056a02d462e905f0f3211748c68c028eeb0ad409c80971782317482f80a10f32117402f8c03050e21f45fb8c070c923a4a2f7c1fb03fa17bc49c4335824e120c05a818502be07645fc8775101a00c41e383c1178e1c4c3c387b10c3230d414382f3181a0b6419a40ff82be06140fc8867120a03fc5d089070236240a483c18502be07e4433890501fe2e8405a81d907760f0404b8c5d20f6417c5db875f175e0b7414784cf175610242018b16920b02d40c2815f03b20f1c1e0890705f20bd482d8904920f02d40c2815f03b20f1c1e0880d085e0bcc482c2870ebd240e0c2815f07760f0407f8ba112760b645d48283113310244b14885a2f626323afcbad176611745d74325830a0c940af80970a150c960fd81fd064a11162fd85fd00450c9605a8185078e07ec1dd81fd064a008c304875f051a11123afc1fd03f60c940118609016a1a5c0fe81fb064a008c20f8c5d016a06140af81d9078e0eec1e082c904fe1d7c44c8c2f181a221417a8c3b01fe0b6c4818bc68ebf0f1c1e0875f083e311460983c707820bd463280ff05b62f34481c4cf1209226620f83c70782226417a80ff23be240422e91f291333174442c3c707821d7e40682f320f50c9605a83c7077608d4305844483b318bc0208fea82bf06140ec823711d2057c05a875f0cd6169c2cd84b7078e07ec1dd81fd050609fc1648899064a008c2fd8696864b021461183bb078a00f45ee8343064a28a20afc5a70b3606140ec823711d212dc1e381fb077607f4442812b050e09fc1648903083e008c04b894302be119c3ba893882bf30d460182b502bd240e35d8c35180631142438033056a188c6ad845b205e42da477c46108ce30ba442c18503b20a1c442475f8ebe23bc5d988f18d622eda477c18503b21d7c13f890711de169c0c281d90b3608dc47484b70ebe0eec1e3827f0592241c828812b016a23c404b890312d1241e62d86b118a9240e4838903090e2bd422d84671889240e61784c1187523c60fd81fd004617ec304869691df0ad43598c0691332ec415a80848eeb1dd45d6475f83b20a1c0c2423f82ca)) (q (ReplayFast.packedGroup 6 0x1da40838773206e0f041e382f300123b1c31e846521b2130c06f85a1078244ec7668c110cd61aac0868c1b0e961c3c60c872f1ff61a4c60684830c2e42da0b6c0ff00a200240af80df17662f340138991010e1dc4083816d17da01d460982758c9221320b6c0df179a2ecc07f800913221fcc632815f00a2009c04387710ed220ec8e88c68816f03a407f805102be037c1e383c10fea2144043877320de05b405b826d05e505b66228799105e2fea05bc0ff00fa0a5413a815f00a21fd406f80e910a2021c3b88769016e05b442789bb11e105b683d80de816f03fc03e829504ea01d40af80510fea037c0748851010e1dc43b4877320de005c6018bb3179a2fb4071816d0fe620ec61a862118ca31a405b8c6690a3214407f800912e211944c8c90308c631524b8cc4508da11ac6218c2f18fe47ca481c46508be3fec61a484f97823b1c6034185899e4362074c0ff00fa01e414a83c101fe01cc1e3807905e601dc028815f00fa037c14c80e9030a240c4278bd10d622f32427c9690ee2041c483884f1bd23192483cc130d62305a481c0df12c21b4c481890708d630345f391e1109e2f643de845715ed241e48186d317662fb460988ff120d240e5e6846b178d03a603e80ff00f20a64039807700a200240af890301d22f342368bca81d301f406f897108da471c5f58bb118223f4c01380a105b215040748bdd0ee22bda4b8cbb317da304c47f8027120f0284074877123c22bdc5ef490380e601dc03c8051120e2ecc5f68bcd182623fc481490780a201e403b80730d762f2c5f58bb1182225a401380a1120d25a60008ed31219258625387f092a7012c121490d839e2e92222c44518a923e645e821b11bd1e260fc88a1042e22f216fc1f922f20b7a31dc4ab21fd0b8609a80fe81d70b8426780eb1561111647c8c4485a7440c491424783f607f4222410d8ca61aaa06fc0df18b2091c004863b18721fdc0868bcf00e6019c0378c47172e2fbc2328c63098e18a43c99165176a10f45f08c710f12009c2918149039630140b3c6210656059a086c10d182a1fdc31d8c39048e002406f8c59078e0eec1e083c501b20b4c5f7806900ee2e5c623846518c6131c3c9916517c231c43c48c0505a20d2c19582f305b2473456b47898f26131c1e383bb078a0a2c16783471d450b4e31d8c3901be31643c481f905a6080449b42d3821a18ec61c82470012037c62c8091121a131c169863705292436123809101b204f23c4c10b0f12043c5da410d8fee18ec61c824700a2037c62c807100f201ac03a8bcf188e2e5c5f7846518c6131c3c99165176a2f846388027021a072c14090411809240e0138ed3014203a43b8463b83f2219c31d8b9708be00b4623824700e62f3c08b824700ee2fbc00c800912423054891800510e7191c439463b848e0024033806b00da01a45e78c15188e192422e8c63051a2fbc06f8c59182a0f1c1dd81fd0c762ed409d82cb019918ee10080a1021e218a123c24701690ca631991ea848f0ca463180df18b20f1c0fd83bb03fa07e4123813b172e219c2358c3920f2011c254890c848f0ca463180df18b207e43c48c39048e00ec5cb846b10cd091e1948c6301be31644818c47085e31bc31d841f0f1230e430b81fb03fa3174066892100463ab41578c15046a2f3c602805d05c200e41234909907a356a481c32918c607e448188668f13011c3c4490381be3164232845d172e30e401d8789895243fa262c3c7077607f406780d3008a0b2a194c0df18b207e48348329188e2e5c26280b48be3010c06644c5898e30e422f886686530f1c1dd81fd051a03fc165813b0076033206fc1f910ce0ca45e784c5188e130c2f8878901be30141dd83c503f2118463191470f2631c41a58be106562ae4484820111d201a45f744c58f1213145da80470be201b444145f1898a2ed43c48047083a0ca45e780df180a2e5c015811900a6240c4908c150be2021c5ad877b18c524860fd81fd046e01e4011478981be13742cd85a7096a0ca42628bb50f12050c1e383bb03fa00ec486c2cb01a91e2626e859b0b4e12d461c8329179e037c60284c5176a232487f82af00762e5c08c846900a6188c01c90dd1ab5091e1238d5a8653037c60284c5176a13741e381fb077607f416583291192042c09a8b97005624340398921004608dc60a87f70f1218545f7878718dd248606f84c5176a13741e383bb0596232409a8b9703f2011c61c846910cd243606f84c5176a13741e383bb0596232409a8903972e07e4623846310cd23262d3859b03fa034c066804709690ca62cd81fd002246c406a40df8fee0ca460a88c900a2240c5cb846308da11a43c48c4718c630e45f780730f262f3c5f0811900520a2c57b80df184d240e464806d188e11841468c62919313145da8045046a07ec0fe90791206008a194c1fb03fa1fdc4648b9700d60ca483c8903883e30e422d8c4691931fdc0fd81fd08c611a46238c3900f241e2262c7f7098a17c64868b96898b13145e780b100ce02d2194c1fb03fa0ca2262c5f1172e232426284c318de14dc62348c98be22e5c26e85a70b3602c425d88c900da311c4818c3900da311c0fc886712ae11846314903890e116c5b448c98be22e5c26e85a70b3602c425d88c91872121c54548c9919223a22f8c11301b21374058807d0be2) (q (ReplayFast.packedGroup 6 0x2ec43db902517b906160488ff312e500be0f88243005e037c0ec81850a9e03fc1a8806900d60cd46078baf17d218fc182435180ce07e43ba8866866b01a4035863d03f2219c22e875f181a0c145f34243805e000406f8b95188a07c412181850a9e03fc5d9806b00ce01a46098bcd17da1924182c0a10402218a121c02f188a00045ca80df078e0f0462a830500d6019c12185ef05e623fc08f84c3012225da182c1f901fe362c2228866848701ac0338c130ef22f320f8c009007603fa0c8c1fd058a033203ac039032100be06f86252302037c31290b3078e0f0417a807500120144017806723be07c4121809102be0f1c1dd895f051a0b22121c15f07760f041578091051e22620f8c0750012014401781fd03e20abc04880cc83e3037c03a800900a200bc0c28d8b00ce024412180df03fa033416281f08487169c2d0859b0b4a305c61d8c5b189234b483941f1a3be0f1c1e082f5060a07c4121813f0f52041c6f2880d023e2f0a121cc31023e2f1a0f8c085023e2f020c2c13b0c7500be00080df03fa00c45cc8b8b1b1637945c7802f0f6e12ac83780d5055e0b145c4813f8072188c6ad40758002037c07f8d8b00ea00ec0f8802e80eb037c3128c5d0cc900be5c88b9317322e3c5c5845b0ff1000606f80012316037c000887d01be01d43fb8185027e132416d802e827f303c22f8463181a3fec608402f81be01d43fb818509920f1c1e082f5000201f401782431b161e4c07f815f00a20c1409f806f06a21ef422b8335004e00a45d143519bca20342318c0e866b0cd42318bdb15ee2fa219ad18917d50c160fc810512ee0d4418284cf188500be06f80750fee0614264800103f63fec017854f066a117c60780571bca34e43db81c720de07540ed8bdb184221640bb828b18960c8c5fd861f0489153e085863b02bd0cd61e383c105ea153c444806f0669153e6178bc7099e291a264cc4908be118c61d8ffb18b511360e78bea866b303461d878717cd00be015802d03fa3fec3698bf9095600ba0c8d0b7205e356a0c2c00100f6037a03ac00100ea19448c680de810f086c4ce4075810e01d400480ff001e004406f80010c4a064400480ff008e3034607845f004a305c44486411786045c0c2408780ea002407f800f0022037c0008625089a07c404381918cd6192c30881910cd6003c00883bb0b360cd2043c25f004a0024444808717922f2c3fc8bd0810f015c12f8117010e1dc408387691bca20347658c4883e3002407f862503e1113600480ff008e189412181f1895646342ff8697018a07c2121c24308be11a46214243985e118c61841f18956142a0c8c69301961a520b6c6231c7502de49e8165124501ee327918c80eb0024834800180fa037c00087f71b1601ec232846d08d6471c03a8c2f016e002402291ee816f107c06f81fd124218ec06a8c0d026e0abc162863f178e2fe4426802b107a20ba03dc7f70002037c6c5807d03fa30d422f8469188a315420f84ab016e248403d40b788be311401683c70782002402180b712a22f7c632905b179a0be4029816d010634e43b88c130f2e1974822897917fa152c1a791ad17d905b60e381cb229a2fb2074c235008a008a05bc10b022e40a45e6407b81aa0b1414a4075895612c4618402f858a0352000c0ff00ea01c4000890701fe01d4038800101be03a403d80b7005e009c478402f81fe01440af80870ee2041c89c82db01fe014431f815f010e1dc408382690ed21dcc1e383c100e20bd403780d9001201f406f81f103f231245f88b7f082e436422685cb0a9e0644082814509ba3fec0178c3a816f03fc028815f1766304c6328027215501ee07f800910a201ec4c88c4480f7119403d400181d203fc00480df00021fdc428890300f63112000c0df0cd603fc03a806f00e203a405b816d000231146098bed10820434634400181d201d405b80ff00a200240af84c90f7a115c04380010da6009c01481c704862e8a264c0e900ea02dc0b680df0cd603fc0378071021a13246078be922863132264c0ff00ea01bc03886bb18222fac4208c5e82db03fc037807100a20b540b68c45181e132489c416d81fe01440af816d1766304c013864916b905b607f805102be1aec0b644c981fe01440af87bd08ae021c0008027121905b65d88c11004e474c89c40b7910a31542328c4280eb03a405b807502da311219ac3350b420f041e285a50d9e1cbc3a5416d97922ebc06f807b1da61dc4083913b181e03fc3f991f280f711b4621846b12c230ba03ac0df016e18c407480ff00a200240af816d08ca18f403d80750992009c04390d90ee61dc481b87690fea1e643588bd08f3301d45df869f0d761e623fac0ff00ea037c26184cf0f322fc43f9c66b0cae42e23ccc05110761e643f98c5b18be1cfc63047f38012037c7fd8c3b187a1cfc61f479984be006430b90b722d6120c29187f304fa1e623f9c0df0e2a31f23cccc29185a30aa264c63d08ca037c0f88b7b174225a43b98771206e1da4877844d099213342618bb11ff61b4c6b88bac80f7119407f800901be01ec369802717422ea43bc8ffb176101ee03e80ff00f618f4232805102be169c2d0859b0b4a07e40438771020e1da4226854b0f322f0c6f28eb720e60d3c0df8bd3010e1dc408390f703ce2f123ccc46501fe01440af80870ee2) (ReplayFast.packedGroup 6 0xf3c3954c478c42356a44bc8970e5926ee2cf89ba98871b5c393472d87a61cb25b9c3ed072e10324afc95f16e61a04582495f8cfa257a255c3e10955309e1258c26987f0f841e44c3d84d60e6c1b74c3b88f6043261cc5bf0a1e12ea61ac2c90cd618c43494c318dfa1c625adc3ff03f240545ad873a985f006c00a8102985b0dfc1ae4b5b8d0e2d6a3f9c7f3091d30ae2df85a9094215225bcc6d916f130a6126868f0331309e06582c896af1b3428f8320967b2d5c59e8b4296af0e241c08b56863b0c741b84c2384d60fd48104c21984204ac0988c92984335740918d148e2b3e9438a8fb6983f0c7c1e44c1b803600340674c1984960a5260bc6db0b6a05941974c1587da4222609c3d31075304611a82370525303e12580cb0331303601d80ce98170fc480b4413a02a104a5c1c3f91705301e35084d6967b0e1459e42e784d6074c17b83c305cd18ee0e983c30c750ba618d863a855b0ba41564c05872e1042012c0250ddd300e06b917d1fae0432583c62d160d2fee18d83c897f318ac0cc4bf7833e0c825f8c01d001e033a5f7c39f0f2d21f6353887c97db00240bc4beb802600240684be9803e00440664be787be1b9c2e0873c97c30fec20749fd8b7e12f42d1854890b32f8442c89fc97c321645ab4bdf8daa0af25eec5870ab12f6e315862706912f6630385ff0e19217e3e9885e84b7096c1a442e78e7e0b9a5e9c239046e0bd25e8c5d70e9d2f3e318869485cf0b9c1b84bcd8cc62a1a5e5c5ff0d2906ce0d981ad00452f262df9076978b002408142ad81520ab2209c5c308261a145ad4bc3911202721d9c6fd07652f0628f85a8977f21943514635868618d41a34bbb80ee07025c5c3f71715213618a884c977300f40bc4b4782de2d1a5dbc06f03752ed61f387d89767172c81f881109ae16442ac4bb18e1a220a5d7c3f11fc52eb62df84b49757176c8004ba98c9641225d3c2a305952e96033806b05e52e8e0d490a696b745f406b85db0ca62d6a5d0c45d19fd22260348888973b426c0378fe291df23bc1644b9b80d206ea5ccc3c305912e5e01d809c972b14842d4433386660f225c8c069038127f61c389fc8a73095c29c4b8f87e23f725c6c03d06912e2e0d98fce96f70ff45bd4b8987f63fe24c8c5db07fe26425c3c3c306952e161e7872897071c2c3a74b818792176c4fa4b7f82e60d225bec6a921192dee35486a712192d76331871c96b740040c04b47849e0d22168c3bf05a12bf60f3909a85c311dc22182e095f708ec4904af78b2a3e42229c1a308a52bd60fd83171ff125c607e897095d31d648be4add8ada15f2341d0df059a1a0a56ccfe3014a22fa56bc5db1fd927d67f180a9117d21661c6838513e91a0e2db868310b127ce8dc909a937f19ac16549bb88fa22fa4c8c86100e2078a4bcc5f5239125de021817892e70f2415386aa92e303ec011496982d6008a4b0d09b20060702367c3190d9d257e33f8afa92a316dc5484921862e008a486c3dd1ff2405418c8610920f0ff40f148638e12218a481c3c906620b2247fc319079123c62fc85f50e1923be1528102917f426c7f1806f0205226600d81c09113019c44545a18b423fe2442d17d021a035a441c5db07fe1d3a43ec6a90c21218e382861090b302cc428c4e50929213e3538674909b0fdc1e448418b4612d241dc67d21cd20a601a9040845b043c11646f78da61bda0c6c05d031920361f8840e888b17147fe4231842208c20c8c6210321057e0af844486e70fe41b9423f87a608fa3fcc093117d1fde07b916c8feb13848d5469b844646f2014c02915ed07c60f8869a8fe700e46c4436382aa0d8a3d9c05d22e50b7e2ee82de832b01940ca479980ee45323cbc3db2251028e03480a28f1315b45a34779883e448a3bac3f121151dc60fc8828875b18c41d6476987b643a203cc079208901360268ea284170fcc849820b0e951bde2ed80d722fa3fb4329870c8da70fc48c7426f87fa1aa413790208cbb1fc46c582c884e309c403382948c7f0f7c0b986e7068d18ee13591188387174c0e146178eb2035a2f7c3bf076a0b2a0e9c3f503a50dbe0d283f706dd16861e183b704920b2a2a7c2f505f202946c2453987ba1ecc1a244c9879e1a8a256c04b0a723f4a255c69108250eb602282c504b90d8624f84ad0b510d7e316876486a31bdc1c7433586c20eb41af430584f6426a170c5cb0a2a467c2ab41dd80d2053c0ee81c081d307ec0fe80e8848718b48a84231842a25320f8c46508d630ba0c8c32b04890616004905e80f7459482f407580de0422018c06705c100be3c4887a80030004017806d03e2220a000c00101be00bc018807b172900c60c287f7000200c406f8d8b171e00bc20f81fd238e12ac09b8b8300ea248406a8b8b055e0b1489d8b890f6e00e4837882e80eb000403a802e830b1fdc000803101be362c017807b172a471c31d8075801210bc8bf402f8002037c0fc8243005e00c46c5869b10cd00be12180df03f200bc03a80ff1b16219c0afc8ef188611746184075805e090c03a86bb188501d6121802f00ce07e403a8bcb08c2219a03ac243005e0f0403583c700ce0bcc034805103e2037c0fe81f904620614048815f023e362c06680cf032230c41578483010a185c03a4231882e037c22e8461186230445f5862f2192362c118913b0a82)))) (q (q (ReplayFast.packedGroup 6 0x20262f08809106547ee2df8548a3f30fe42ed909b22fa0da42084391872210328fbc3f307914206840871c9763182430185db07fe089c7f6909b01f21aac5d850c782ee152285dd0c7217633aa24ac4e3092942963a990a4a3eb2ebc45b4bdf97be13228f9c6ab1105466e010801906d2466a8f8c6030c1a47be38691ed87fe463a8f5c83b0cfa21b44038492a18f431c232846b1e2947a62e08548a27b17ec306841d084616fc2a4913d0dd9479e1ff88bea3c3231c46f88e523c2229c41b88cd23cb138441651e1916e203444988df044222f28efc8330bc1477645e82131125476e27d887aa3b3244430485fb0842108c48c86930cfa037c2d448d98b7a108421188d8a3ab16f48c450ff8032004487f80fe91b307e446c48f78cfa19fc47b506787e2419a3e2c2b50f8a038a868c3ef21a1474e43d82171141474615b813ea17b0adc8a6502f88060c3246cc5d50b51234e1fd918e916f437446f47c58f8a0c32173c3f905cd223601c902e9103223433f8880906f171c46646b58bb607e4800818311be1ad445b81a511ca23642e285ab11061a7c2be85bf118e474433e84f70bc220cc41b8fe1109642f438786bc8d6b239446c85c50b56180c306834f0dfa1c348e885bf11a6047c222881d206620447f0883510a642f42f086b50e2d474647286090bf6231c349867d00092ec6301860d034e2ec28e6c3fb1fc5472e27688cca36316ec8d851c98bd216a28e3c2b5229946f641e8d92a35b180c2fd8664974311ac5d04b8787ba09245c39006a357212c35e51a587f6426a8cfc249033146367ad85eb1ee9462e2f485e5200146262e99000975b168c5d6517f8a5210c2668c0370c463344218516f8bea45ba8bdc3d50cfe16c439547e98f061fa42184b6989ee13b45b451438c3a450a2c4c5d30a1d07de2de858883eb07d40fb875aa1234244118894ca2e7423c766894ca2db15dc443516b9d8e31344a65163810e26cc8a8ca23042629ea8a6c6490f6620f409f458987b616228a1c2b71ab544e60098480a253179c74f512386ce0c1288cc6810cfe2652887c64b0cae0a52489c5bf12261522885c5d507e2426a817c623205d25ce1ee8ff912e51c4e3d987130f061ee287ac03913e50c9e1938f5a9e5f0214797832b1be543061ab86aaa14f16fc25e50838fd610c2817d0c10861263e27e8503131d2fb60428fb7064e3cca5c2c01517d927ce8178430868b0f5c1a2840c8e930fc44f945898eae1ce22c3c3db0eae103a2c2c8571709104e1fd85db044e426c0cf89708417251c10585891281082e2d6894910ee21ec85390830b0e16142d583db21ca1d4c1f98e310956429439c84130d0a24e449e86d10dba24dc10585d71296442c3a486f510c624fc0c9838121e9442e43b887b10fa43de17f893aa1eb1c642ac90ef90462172874c64f08a1162620090e70b0e16142c48ec71d9a176c1ff82271fda426c8c780d9127e060c4a583850dfa156441088110eda214c26b86b10e35439e27689468ceb1a1433a50e58d161b8c39e452f98f21b6c297505b8c2a416a101c3e904050ba61cd82e8968f0e845a3484f8556213a4a8c5b112a1064601a8190901b0f6440650df878e000433b83bb059d2f4e01580848a9f2f4c2a74c1f83f6307a86ec8a1042a224a29cc6270a7143662ee88f89913004c00480d491f323e4450411f91a61b544724111822e044408f8c8e825704c40958c88a1af004c00480cca18f339422e8ce6a1773c6422f8f20a1730f7c39e4345877a0ed41a250b782a605e283cc23520f142ae1eb90f4a14f16c44a742318bba08c2841c5af128921360fc884ca0f308e416550738cee0002828c2b7056a35523b0c7f1086e1d843198348a09316bc2d68a8c8463424411885dd212224da118c231124541163b5871aa0870f7c8d4873c990304cc64050418b8612d27f9c2351fe540960638022a02f06fc0ad453b8b6216bc549444b8a76112a806ca710446250a749c88307fe116484d496987423a4c148823512d13ffe2d885ad15413fee1de815a92d3010c4b44ff3846e0a427f5ca730436286a3ebc3dd0fad021e0438feb142e021e11080869fd708544d34fcf8c5e10da382c31706950c761fc870506393e4607f85a89da702cc50d4843862a210a766c5dd0d36423c4a04ecb8c021482763d1791282086c49b4921a02a24841e44ec580da050a751c6010bea1baa6c8c2491b213a4e1d082990f6a07ba71dc5c9105937a61c2892a9b1317142aa4d85870e260244cc013113135c630686030e19080e2e681930405104e1ff84129a73026c0a14bdd97ba1f8a696c5c1213e1ce2668d02f02d92de61f98c4a96a31aa43864b4d969a2de45a84b4d8dae2d3263ec397073a0c8263bc06f037931c61b583c898cb0da41d2436b86d6319262dcc7d11b6237c626908f07fe176c84d819f1fda035c113838f231e45f43298c5b1fae1c3463b85f904962bf46384c81825a049c6474c7f98fe04a40978c8a98ff34fc0908ce898fb441462d4bc580162f12080c00b0012040263dd001218d31de4b8810c98e31994149441383f2104a637c3a30f2d319e2eb915698cb055462f4c638742093c04c829098bf1b2c1904c5b861228e262cc1f314450ba60d082e8989b29ec10b8a2298970e7488549f38bb227ca5a6c6d51699310e33f8c429893) (ReplayFast.packedGroup 6 0x445bd490d80222432431c01110c5153e008854e8ecb00443b2435f80220d7a48bc01123712446008904a920300448d448fd80223a5a47cc0111d4d23de00890f891eb004484f482b802220aa0c0c0110301184600886108047004401148e5a0be17fc24048df8a8215fa297c5150b6a14ba46cc04108712336466867f0cfa2b82466cb490d022b9a463c67f158522f600c8a38916f1b6412248b182762e5a453c011059e0b2c052905891430fcc5e8489387860ee41a1401f803e28e2440cd33010921ee00880c1204920de6e98cab039232fa301c0110c621d92074c01101d203fa2fdc00d226513c627e8b68863b004418e887c89671c447d440219fd62a4200fca0f043628b200cca0f042a267a008c0110c0617ec33284b30032007c0108866802312cc0088836803f12cc2bb801f09e120de00c88f88ebf205c40244f18ba620da20fc5d9023d10762e987468043107c20e85eb0bd20082259c4b309e2237a259c75f096520de3a6874707f235c2259c0110966224a3afd18b002207e4449467187f21d32278c01123fa22f2008c01f00220f641f9840909e2006444185db2336426a278c01107b20fcc20483a309e222da306c5db005d18261ec912e805f1d4c8494011805e137427888df114e20dc008842111c900463a984f111be004486e84b3803e035a211c3630791006600f88830bb647fa008c011005e13c428740118746026c2fd8011003243cc12e91ad0535006630185fb0cca0e8c04d86030bf60064008829b05320974338904e884316c40f8ccdb22f500be211802f1756219a017c42311ea07c421084f111be007c2ca84b30b86245c90c891909da219c33f8fa707e200bc35089008847108c8d686092415108e0f8921903e2108427888df026a026c86e90670b011086210841d096e108c25c460989e213f446f41f189e2237c0f891ad0c1217ec34b860d003e1ad67d386b11f3918368d686b7003e1abc7cf440b87de102a278c01f212912d6230846d19dd111e06484b6850316d428a81650a5d07c60f8891d09e2245a0f8c4e109ce24420afccfd088e342208fc0f9239900be07c8fe28043057c8c4401f803e137430486030042455401791b1023e43048ed88c6823f13748aa802f236217ec30681f1231646242dc88c711ca19f4375811f1fa107c630185fb083e1074332815f10cd00be30485fb0cee1a4c2dd80012311008646f91cb003f00840f8802f096a0a0447c86030bf6107c20e85d310f61994433801f0b76179c3af8f7b1eae11747ce401f8022007c35a85ed019a141406a487b8b7a47541dd873a850312d40f886090c060a04860912485030ffc2ed909b175607e414091e90b7e48048f044b5805e07c40108743096a17a446f88f9117a088c8fe8bb110f512d65d5900101be12d43af875111f112d65d58421083a12d42f588f8805f008430485fb0d2a108c5d5869703e223e48ea91550a0a00ba223c45d1a35108e30485fb242e1a5a0f8c447084607c41aa8582884707c40108881084618242e988cc9103182430189e70d551ad630485fb0d2a108420e9001097a1d7c06f44238c1217ec34a85bb0bce1d7c7d641f183e21d4c3a187550d6907c60f8875511be437401084470eaa1d0c39f86030bf6107c21186650af615c40f381e50c12180c2fd80110d5642ac12e829a888f0fcc01086090bf6108420e88b1088e1d543a98695110207c445090010776037c3af84b5097a04dc20491f503d644f2450c8df0b7e229c45088c71c762392440c021114e0c2443d475f91ee23f4340891e888f22c422391e90b8241cc71844479162008430486030bf6107c00c8011083a1a5446c8be918fa2b7446f85b90af247648c4809d0cca1d7c06f84470242220263ec421083a429a56ec5dd0d6923662fd860303e223642dc85bf0cca219c283921a91b322c430488cd8c06400435583bb08f122c630486030bf6183420e84230b2a1d0c35588b1228a43cc20886ed03d61522458c5d311be176c86e4281a2fa176c9008adc804322c43048603242600820f8c6090c06484a010c1f10502237c30486030d560ff486c82a3004218341ec83c918fa1022140c6090c061aac1dd81f911be436489788b683e322c43048603083e006420e85d30d560ff41518357119a17ac2f3850523120eec07f8001027604dc33b82f30e760b2c8ec828103e231aa466c6030bf6107c20e866510ce057c8c5921a9127477445046b587e621ec46f821f242a224c84d86d31fda47c435a48b18c12180c008801f0d5621ec458921d019e43fc45e88cd0446237a466c8d923a522c643d88cd0c12180c35588b111be25b4892c5d310f622f401791d3043a462c9008892916323941fe85b10b8e17844198fe10fc622c41118fdd117943fe15183fd0c1217ec010860d07b243fc16783c90d2631f4892521f8ea612aa90ec5c309562eac3a8875311f1486e20f841d1ebe3e0c22e8fa4a3d3108420e84230f1a112c8f4512587b6449290cc6090bf6108420e8be9096e12e490bc5c30d29485643d82191141484e355921181f2089a907c3cf1075263e27b898ea417107c20e920b22ea1174906c46519e1482e20f841d1e8e2e847bc5209976620c42f0520787121b5c37a8584a40b202c2f0520387c21cea900d17d23ff3fb48f851fd8442224a5d5c1f91755)) (q (ReplayFast.packedGroup 6 0xc76007831c8023003c0084413801e104a3a4c00f0e9123d60078adc91e7003c63d48e9801e247a0d9c00f0365114e007845290fb003c43e48b9801e2472431c00f10c5228e00788e890ef003c48b482b801e2442308c00f1201183e00788fc8c17003c47c4605801e23d22fec00f1055060600781808687003c3084023801e008a030c061230908e601a8ea6846f16c42e384e7101108d63c6857e834f14148aa400f834e22e400783d90471069e2009065034e10042fe8d6f046e08d41a145fd834e100411b82350bfa427c8c482948bfb069c20088a307be176c1ff88f30c1618143078c110d560e948f7874e834f21dc2fe81a68687427c86783429adf176c8b48fed1ade40541b48c10a14f16e42bf509f81360d0a83cc5b119b631e2421c3dd10851d061fe8740a0cb069c45c505b87f630fa7f9c24d174d25c62e1873c84ab09544b84f43853200fc149405b8292016c3ad4f3f8e5e090a772c31b226d180e0f286029dbf17d421d4ea78292059a74bc00920c13a4e053849d0add215e2d886d710ae1f8a748c6270c4a1cda728c43b087a1296252849921b5359e006800903812fee2f58580892f07ec47e90de84ef0fd415182f304ee0f8424b88fd03f62fea24bc3e107ea0a8c86f907f092d2e260fc8b88997b00dc8bf4ba188ce2e82365c0571bc908ee11d86ca989b170c8724c4380e6416a178c4a305e125865ce896097e30f4462143b3870e0eca5adc5db1d2514e63128538921345e462648e187c22d6a46dc5d7211a19d471d48d58bae38ec3a548cf8bae22ce1ed83f3005f1d4c753802e915b1d644c348a9a2ce3a5c113489d8ea22422447c3e10d2232f200ec01d1b9e0b647894239a0f219dc0008239047647da1a1c343117117f68a285fd11b6088c45c47418ba61d322fec741111e17f486c488f847208d41ed82c9001d17f68aa888f021641942f5917d0ada17f487c488f83f244923a0c10b0ea22fc2376c0e70d42138c6dd45fd8c0a183c575870d22f9048e1c9812286df175484d434386de223a0d3c1a7111e0d0c1b7c21311390d0e0d3888f08020c0486e88a911e621da161c0c90331069e1b788b311c210042fe82370c1e0e1416183430e821bb445688cf0dd61b5477283591ca2069c84f90aa8e830b0c1b788b3070a23842fe82370472183c45688cf0dd61b547728f450e821cfc79f82f505b622a2456c57506851bb61a182c306de22cc1c2857511c217f430788cf0dd63b7a1a1c36f11660e1416186050c1e1c3446a86fd0dda08d411d8ff302e63a441a146ed8bfa183c37688ad1ace3d0a748c3dd227a429c00242c391c20dbc45983851d22235437e8585119e15e446d85b105860e8445645858b6a1b542c250158c1618141ab91f29d2315dc46d821b23da22721b7c8e1046e08ec748889d06de2bac0d283f7072a236c1bc88ad0b62481a748c39b0802427c7484ff39166235446788e10c0a17f430786eb0e1a0e1437e8edf8daa3d0a6b7d119111d305e1888c16914707e445148f3846e08e41fd8d6e91470ffc80a401d85ba0b6c6ce400f87e6003a00bc5312339003e451823904760f6c1e4859b000219dc39e86051fd2228c007801d002e08e411d83db079203fc06a9133046e08d414a800107b6166c33b873d002e03fc2d3813b228e4102451d0a70002405445188f3080e3fca6b7c0f905e523ce1eb85fd0c1e1bb44568d670c1617f434a8fd09147000480a83d711e630442038877115a17f430786ed114635bc6b382351dbd35be6b385fd0c1e1bb411b8239056a35bc09a82f305fe22a2608cc11231318142fe866491e7000480a83d711e544f630585fd0d2923ce007801d021603344794d678dae2382479c60b0bfa1a5430786ed024e0c244798d66a267003c00b801d019a03fa892c3f107b6405288cc8db044222e287fc1d7194941962ea8017003a419484d83fb020543e644790dd843a22e286cc10b21573a4444e50a791c219fc451509f81363fca849d093213e381c2348dfaa13f117c2318dfca12732bc656845b196123ee0f985cf11f52fc6007801d019a12ac5f84e919172085c43b48fb88ee3a42479c8f30dae23ea616c3111859421643190849b93138c6e44d2f8132092c148412b923a089a091c26b20f90446088812b1936048c697496fa232259c33e896e940713b427b8a02a117209c3e8476585f21d9417940cf802600240674fef87e2161a1f4c19307021bf41f48feea04b004c0049024a0e717545bd505987f6422a33ac2ab0ce9081e1fd80f9040d412e2ed91e6a0870fec65f50258baa114c07a8208a0030fbc7ee4ea797621d2a74bc0f1002138ee38387030c21180e5c8800d20a5125e151849705e6404c30182c89c63174c3aa83f30e9535c62ea87709a67109c2474d2d8bae1d1a65fc5d52116004484d4cab87be1ce2484c5d30b7a1d2c5d8874c85871b5c1c4858484d300ac02b890904d10afe15f82c307911b2e32686cb0c2131f6029811503b6020a5f4c2b901712f46052804300212ec6329873b0cd606025d5c07320c12dee2dd85050bd92da60d081a910f52bee421870c85e319b405384808023004417844138022104a3a4c0110e912b76008904292e3004457d4969802225a2490c0111241247e0088d2c836700440d944538022114a43ec01110f9247600889709233) (q (ReplayFast.packedGroup 6 0x8744a547db8fb629e240fc81f037922a635b8c6a914b198c38d489f861228da3edc7db12961d541849105146d227631290d891371094295489587ce30b2448c863110520862e38a968fb71f6c551481d8b8e28223edc9b1043e252a3b6c38b10ad1ca647f8afa8def171c56746cf87fe07e41ed860d0ea61bdc15691af22f9177e1fd90592136067c45c45ab87c222722aac00d0a41136e8aa85052005106e32c841a897f170430287368837411c22c841980e6222a20bc90b1fc510562e087390e6e0edc345868510c6247487e887c8763147436743af8e7e24020fbc3ff1151064e2e391e481df03bc46b81f711ba105420d84170832175c0c9889f03e617241d788bb07e60ec425f88e30ea623043a588d1042a224426d8593102e14ac88886d9115d136e2b48c50897f03bc46b81f711ba064c44f85c903e612fc46882150aea22421d8c1f711ba16ac2d888b311c50ebe0c98915113d064e07788d7032622ec0fb88dd044247b4448419381de235c0fb88dd20ce45a41d7875311c6232c2d885c703250ebe2b6917c832703bc46b81930ada22821d5c4ed0bc1064e06c81f711ba1a7c46584170832136c276920481df07dc20d84170aaa23742e280ef0bbe22ec0c9889f07e2176c8b48fed030622d42ab876d103a20941d783ab07623f843e986fd06ba1ca41bd879711c51ca639486d71fb622ba0c9c5df11760fcc0f980ef03ee23742e28555083610643b68183032622d41cc879711c61c7c44d87db0dea219469d87e3115d1db62ef88bb01de07dc46e85c50aaa225438f88e30ea61e5c0f38bf48bbf07dc46e821b113e07dc46e85c50836105c20c9169044e232c0c180d90aae20843b684ed09a503be0fb88dd0b8a106c20b80ef117622940c1855710421db410d889f03ee237420b8419044e232c06c85df09a5229646288a4922b07dc10d88dc918b07dc46e80ef043622ea077c1f711ba155420d8417118a03bc6c448c583ee23742d888e307b615542d788c5104a1f4c1f987530ff644440a6889f115e0fa445a40ef83ee23742d888e307b61bf445a83f30ea603ba487c80323bd242e07a80f1004515562aa889091db03d48c148a5a2d2227a2aac5550312134444f45558aaa085445282211175229620b841b0b8a155c8198835114a178427688ca9183170445948a5913e16bc2d888c511c61fee2ed802e8aab07dc46e44d1830645a20fbc1f711ae1fec84a869f0aaa38c437a84d11195155646084dd0ff608342dd88c509be232a268c41b082e10642e584d1232e155244dc41b082e23b243cd10b103315b471841f783ee437446044718b7608320fbc57308e2234446081f7121620644008415082e42aa238c4711032200420a841721562302238c4710ff615cc2e888c511a2242c43c875716f511c645288c50ae6234444d81f708e22064485c91511c511c6460889b0aee2004238889083ef16cc3fd8415083610643b481f70cee1b443af489b914a242c44d890e9217229427a84eb123522962b988d10ff615dc44888c1121611c43fe8815122a238c3ab84ab0612229248ac41508364092485c8c109d6232a3fdc7fb1175226e2728914912b106c20b8e3c8ff71fec62088c48ff71fec44a87fb219a230433185d3082a105c1ff8b5b202a3fb48c7857903ce226c48583851e2a433c7905015a0ca238c0d388788ff7410c460866307fe2d6c3fd80d7202a437627488caa1b32ea433250158ba6105420b85eb1e8e433c7bc47fb9182089c06c869f1196105c20c84e9202a135481f87fa96b7089c30a8b5aa19f2ea437950cda2d2433c821d0cd0af2410a867d169112b2254866857711c6226e4608663082a105c8aa87510c663d4c8748f68912b15e444d875109560c1c44a50cda19a227a80ac415082e198c274846ea0130324348919e91cf114483085f5001210ea44ac8950426239a476d015201111c620a8417010211c244dc89b042623b2866c2131121427e0208c6d80da02723afc48f0ebe14aa620d09f090607cc20a841b082e106446084f3219a22442bc857711a2235c2d985cd097e198c471846f0ea21fec3ed8c6d17fe3102866c213213d42ae331846ea13f427c44f848320071d448aa80d722fa194c28590c10cd6400a84fc8e3082a106433e85b7079e20ec4368807213e123a801c0d70cde181c1ff916922fa17540fc85bd237e1cdc801856d0a66148274bce970871427e27984e3122942161fe889ca0cb0874448437985de0de2821d04311a138f680a881d0aad124671e8490977f1f6c5df5043882a106c36a85b5219a132225fc5b5097d409636a85b50a5512fe20a841b08321c7c36a84bf0b2509a61ac8268a04340847b4845f1f15408623584651ea5405620c841b0ef9065e1fa81969d4f0e141c3838113c938ee0398ece9adf16f439e4cbf8baa06cc84d46338b7a31ec39d8737076a0f7c319910d0e8931ee2538fce98231a7c633402f87e60f6c2e1802e97a30aa40574bb187fa40825b4d1ab10d909de16c805d04c5003e0078276892f003c24b402f801e00ba459c00f1165233e00788ce91ab003c46a48db801e236a454c00f11512b760078bd0923f003c812491d801e421248bc00f16d124460078e3a9203003c5d848fd801e410a47cc00f197d2276007889c8257003c09548a7801e229a43dc00f10f5) (ReplayFast.packedGroup 6 0xf8444f8ff28df31be4043492f87c20ff41518af5125e166c00090df0cee03147ec873d0a9e095c36f887c925f0ff41518c511c6a3f64062825713c51be649782150df124be0d785dd125e1c842d78215143a13dc33e85c70bc220cc4018fe10fea4464058890292cf13dc416492f842a22f40c98a1c83eb05040a1803b01a906be0fa81af02c2259c4978309139d259e10f897505fe259a567c2bd0fc506be0fa8adb10c245140d78a4505fe28c2430c9ab042a286a0facadb03ea218489989a090c30584430899f05fa248a430c21f228a05842c7c939129e064c4a341f58b1e2b6c0fa9145035e293c5238193144d163e56d914515b607d40db906701b20fcc0d787f31fba163a3f9c2ff1475163e38f84f70fe60a7c1ea917b105a064c4328a6714b20c442c78bb48fe716bc5148a3305431f8c3508acf10c906be83383f30bae426c0d7890b036e2e7443083d92156025c12582a083eb07d44d08215142107d656d914503ea2b6c4ce84f707e63f744da85c90b5e20244d141f595b6451456d82150bba422450a91c5070e289433e84f70b5e284c888911903ea0c4436b886b10da21bc3e5876b100e209c196871d0bc2198c2c682ff0fe542261f982ff117a0f648445133843e24ea892c09705292b3e81f8acea23328946ddd111107536666dd82dd05b63662339c6730901096e374817504b544461e98a12a21b322409e51098cfa1a044e94aaf8cfa1a045574aed8cfa1a045764ea78b5e3a9a12cc60f113e0b3c0cc82a711ee09641a146738ce60f226ddceff05b236ea87cc753220920a618588289bd31ae46f44b658a06439a19fc56b16c90cce19f833296970f745a54cbf87ee32fa65ec2a303a5048e1fa81228c3f187c65e50d1873a1a72481cde705460fbc86f83d91205059e01a816692cf05844b34adb95b6434411089aa95b713dc56d50e587be184439c50dd89da29d2868cadb219f13b427b8b5e989319f462450cd854a0a9c2404ac58b8e172456250ab818a02fc620506590ee426a4f6c6d70daa27b256dcadb0442416e18089a098bf183c8034adb94e6021c4dfc5af148229d411385c701b223462f086a111a120a6181830915b5131600084c521bd0e461f683908563317c158465d80aa072c414465787b2305213ec7f10cba0b2a134c64704d1030e1ec82a3184e40741f7910921a2030c32b827d183e26fc1a150439a2a39dc0e58e1aa0831adc7d650259b560b6c6cb502391ee0b22227c649089d40863878fb6937f0a9c4df501587b2441c1655003907a450a17dc10d05f52cee2eb873f0ae11cce15183d916750ace39986870565030e868826d0185131633b84c495a31b645684bf98c4a2fe22cac59522b12e0e2eb8b829b7b045c6de4f9f854a02ba772c29917523022753ca4f0fc628f2449c249112538968a58e249c7b0b3c6c28692836306c47724e259812193c14c4c0985323024148443f853210fc1484b3ba0562cec1654ac78bea2b1a5abc5a516ad1ad635a8de98d5e1adc7cf4d898b6216bc5034d85859e18c41644d3ba0fe1a225abcb5707911cb6811872c98a3175c343868d1232244484648418b2e21025a0cb4122f9310643b9168987f170c47a4c2d90fa236a60bc5b114f9302e2d68a7697eb0efc45f4bc18b4641025b8d1a31fd12d962b489f0968b0a8c82d4b418ada45a259dc04522012cd602090a095f70a340cc487583f62f02061c8750186008a05bc0b71291022e151808a95f337a44964af1871a3612567c5c71b912826323862304d127c644186151115278e48c854e8cdf19bc48ac0ab0901243e48a8ea7121d246e086874c922b3a9c48a41b9837206c40114915871a0e244f1490f93e20e2c59d490196ca2d1436a8b408d131a3c344834290eb21d401144ad896e12b425d48e3a2ea2e849068f4691433c74676845f1e4d057e810815e90eb23dc8a048518036147c159482f87420924049915e8fb30c6c61f4771813a414c03382088ebb0efc5ce88f68df717641fd8fe3213606bc45c46f9a28a28920b0c1610bba45ac71b90908cc31a7c37a88a0865f198c38b42b191ee0f22150c2950592066431282b083eb0dfc60b41618bb205841fd8771231e3f8c84d80fb035e21dc2ee917303ea087c4d683d905464004453824b134619dc16480b1019626ac2d78851100e21b43f18261a28a26d20fac5dd22e60f6415189470b8e082c453824b0cee0b2405880cb128a138448787f482c306dc2ec88e30da60f641f8909b1fba10240c1837b02c2087c18189a082c30abc105893b10ea24fc491893d07ce0c448a2894f0e3e1f8c36b83d310ae2194435832f0df61be43e687cb0ed605841ad832d0e3a0984330882f0f5207d43ae82a10fb1238e8f68ecc9127224c712834891bb0054004817c91af1d4425548d190163722465c32b0e39227e346868706851f6e3508dc88c13252c3ed8609113e41ac18488ca913f18244b688d08c13252c44f88d10fb6252c46b83030c122cd246bc94b0fb623444618219144123464a5830b14f1232e1858af0918b17ac25c48c387b2302a45dc5b50b6e2dc245ac60706411bde2e486f69167230c2d446078c02181c8f948af8cfa19fc57c47db8fb626c22aac75b0f5103be2aa843c80b703bc02d41f581de07d23adc0ef0eb517ce07785f28ebb03bc3ae47db8fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac722491187d2217c61848db8b6a2efa43fc3b712b5071600680090389218e1f183c8855b0ab4638476f801621fa25fc1c722c512ae0048176801f12fc87c84ab001e48448a846e3a19a16a2255cbcd14f5003e00786e3097e12ac3a98a7a801f12fc87c800e8dc71b8c25f83e101921a448098bcc8dc7100400746dd81e646d2367c87510f51a2e43d83c4897f451425f468581360e6c2a181ee897f27b453d44158d9e089a1d4c3a90edd09e625f84150d0a1a2c36e887d1239048e2e1839504f2048c85c427987be0ff43728278897f213c20a84bf0dc61aa448e46758dce2d1a1e2c4b9097610d423e802287630f14342868b185a244436f83b0878b170c85c884f187e1b9435488da84f31b7c431887d20fa19d413c8610875f31342e186a70d520ebc43e88e90c0a146487e874312e215241e2836092eb0ee40e948638b860ebc33a8862925f02c4502412382461a143458862923313cc69947f98ff20a944e7454f877a0bb61e183190ec90966078809b139e07ba12bc1a30f35003e0078a9082d70e84176816b1695081e3ed90551825003e0078a7a84070f8415182cb20260ff457a82570a9e1aa435389190b3623d2007c0b3001e0964101867d154d068e10380f9033e068c3078a049047026c411479b8eb20bea101cbcd2422288c04d88230eb22a9c1e785b710762194436879b207e201c5368a990b9e12540588a0501b2080c6e48c111545208e137839b04d6302212cc82304b120be2018f3c811f023c0114823a4220fd6183801e85f7176c1ff8c0284b30c041838ade801f27b40598bcd2422288c1fe800f105e09641fe800f105e24bc52f800f14da0f8415183fd16ae25d42eb83f5047a0bec36c8575153d0bee18883cd05f60cb21fac3e120ea2e9c05f867700020aca17dc7c910aa281a12cc3fd1546096452f8af505db0a8c17d4259801e29b41fe82a307c20c441f4879f0fa203644118e8505e61f3c35486a7153e278c30285c1124e0bb43b2873c801f0ff415183e1001e03dc24b83f520fe096413c86a917612f361808a4c967b039c3ed4a07979a1c72502c09b027927b61838a38939f05ac0b78022905f0a8c59e8af505f720bc62f40b39366419417d89ab0bfa1d544da867d220a1a6406980b31ad511e62de87570bd90bee8389065136625b44f689cf0bfa42541f98e310eaa1a6450387030ae619fc50286d51fa21a7437583d70bee11e417d49ed8bfa1a6488487550e6215cc1eb869d136a27b47e851078cba3432838d065136625b483289b320e2433e1ab90951c621d543298de123f21c32838d065136626ac8388e310eaa1c8434c9109135a219c4c28f93088626c2838c5fd13692efe28a8bbe82bf057c4335065934e41941858922a0cb26cc7629065134e41c44d585d3079e20ec436884b10d61dac33e83011342219c33190890d3e100c84686f50e3541c683889a6a11313cc33186bca0e326d41f0908520b5419e6dd89d6a0cb0d5c82d4ec5934e3a9e183899e9b770c0417f89cc983f1d343a58de10ca604343868561237d17662ec906496ab48448b14b5382022daa3ecc7d908a127d6431874e85db0a8c13682ed183e183a4b1c3e10d1a189c39e4955a16e16a2493c3e1124d24b682f8ead1d89249e3468ff28fb32eac32d43f585460fd43ec465b8caa452c17b435f86be196c20e48c19182275c185892691830c04181892c8167248c059899e883f0f7420f486182aa088453991c50af9215e37e88568afb21840aa8221151615f4539486182aa21822bec155035e2a3c2e285db0afa295c29d8a93229221bc41383aa8afb06bc2ee88c10af9225652b81651519210e2f0880d90363ff2150c80d054120a65aa844316a50cd61c183348c1b20a44b14155844205522c7c5db07fe27d2130c8bf054a210c44c419383161bf444a4155843e16bc0d785dd02aa098411380d90326433c8b98a792422171452088d114e9064e0c981af0542163c1ff8fdd242217140d782a1044e03642d78dba832706bc15081931549098604391c5035e45141304423831606244aa42a18bb60ffc5ce9169044e07e41ed860d0f2e0ab4211415582aa06bc2d785dd22e6021c53c9211044e171453a8a4101b213844684155835e195c8e283d907e608542d782a1129624f449b85c509ee07e42ed9169173a17840e0883302aa3f841e48c13129e1d4c88342a18b5e45141309211044e036415085c51b7741c44188833207e3f8475387db14b2304c54d42a18b5e29745258a9705422a92130c2150b5e098451285c509ee336c6dd4e359216222a18dc60f092e0c6c0454c51818a02fc0d991688df30f0c1dc8346883f092483a4261842a28820c9ca97032628da0d7c1af04c226aa0d7c261035e218420f821f1289098637c8c5120ce26b471a86830bba09848b94e3598a21be44d690671d9a451471a8934a0cf05844cf4e358d06248a628c6f90bba31448a2917298a31be40b0821f0b1d20b63e68334855719bc15584808df31be42ec811f035d1be641686f9133920b60d7882d010e0f6c3a98478905b021c37c8a030b9217744da8c51105a22f2628c1af136a19f450185af135a477c2d788031fc21fd43f180b11206268a205c39d08150aae15582f4976b03cc56dc0f70045278e283814092eb0ff42eb91570d4e23543a587030d52) (ReplayFast.packedGroup 6 0x28d428181f08ec305cc8b4818323da2b5c3b0860916ca1082222d0f7127110862e281230bc220c441988111fc21114406842120f21bf45374761a2d2060c09187fb0df218242e283170dfa111441290330fa620d41be85e10a06250237cc93d0446294a372ca7d0446253a36fc381186105ce0b986d30dbb17742bd46758b8a281a14bc38110ad05ce908815505fa29020b7c5c51041055618081548247048c2d7816f052e05cc33a86dd147a08544c046dd8bba42948b146758b5a1ca410a89ae852f21844d5417382de048c2d88173052e082c10f87fb13690a5e191816f0ce905ce191816f15624844766416f824616b42d8832302e6082c10c816f005e3b1c51290a5143d05be800816f02e70c8c4e5812321e60a5c6058173182d0a5e09192110b5a16c410d8a2502e6287a091d1c502460a5c7664675a4222ac214bc32302462ac48e285dd16a9048e091829706460ec6908802e82470c8c4e585dd238a007c14b81230bba219c33a8a1d0b8e1c0c51283b102e615ea33ac86709fa177433a8a210af617140b98703144919d604d83a107fa175c2ba8e250a0e1d8469c87f711c603cc4e78ba9112518fe1118a76862f298c111893e852f471419187bf238a05be2ee8ec715ae104c1fe918f168e05bc3ac8ae901ae08ee3618b5082df104c04c83a1049e2d1c0b791690bb60ff436f86e510fa220c7eb823b0f120a5a091c1ff238a048c2ee801f043629f48bd886f104e17241a641238bba07fc18b801f0646048c17f8674824707fc18b821b0bba458c0918a7702e63b1a091c323024619d42ee81ff062e0bfc00f434da1ba1782091c5dd03fe0c5c00f834d0436458c2e4863f1fd6048c53190dd0f9e206c84b463f83fe3b1c2ee91630436172427b90971062094440887cf14c50d360ff8317043617748b185c9064614e453c8575076229dc7f5868109ee425c419880314ea11dc48c8866862f0c8c3cb8753073e279c55842a989fa44b2128c3a1062a09ac1748ba318c6008c07982a903a505ce1d081730dce2f9c31f834d16fe1be41de8319062e094443e87650dba2b6a5e6d17b14dd2c0e33b800106c122be4578b02977f1b5453b4bb38a620d821a3c1e522d108ee1ef85db07f62ea411d834685db0ff457a83dd01920bb486f808a85db0f7415180c917622b841678d8505da008a5d8c2a901e611f406080ae85db03dc17646f78b8a1bda5d7d0d318ed2eb633e8494971f2eb42a44b8d8b2e3db25c5c24f17192d2673b8f33039a386a308cd6722d10d1e1fd81f9230e18441a34ae78bb62eba205c3d708152b8615183dd222d01de03b84d0956300bc55849ed89ee27b2558d1c5010d28f62d889b487230f5c1c84a05944208544d84a0385fe28da4f5c4fd10cd27a6515870314c9023e04a808e9397471429c498b814a008a4c0c5b1144923460a08d2102891ca62d68a1e8a731ca401787bf0602021c17e83a1013640c4124829b0a72460245ac66310cd224e5ed86648f7f00bc7634729947a19d68e286748e0716c48bd84fd19b519d60178a11043629022bec5ad14910a8618389ca82ab0c1c513410d89da2ac2017c02f0cea28f45c78a40805f19d40868155005e294c17d87531186089c06c8a5905420bfc57342a189da171c2d882ff11a22b820aac10d0f7e089c06c802f035e15f40aa8753054115f60d785b10afa27ac40e89e914062342017c7030f7e45a40c1822701b2176c086802f0e520f643478a5914c229742e386a109da16c42f08831182a2ecc37e8a508d1f089c07885db07fe06dc2ec8991181e025c125868f21b20a523dfc10d0cea294a381c7290e06043433a8a5307b22b5c8b4819f07fe176c5ce822703f2163c5e283c9056222d2394c10d0e5110862e28a2914c2140c210472985fe28a2366c6cd064117ce3df85f28e07043412c46bf85323d0c8294261978a2daa12cc9a3043e24f2086c26104b20432268c41b2262220a12cc259044e26448b480f118c6114a086c3ff1fba1c0c33a826107ba13440b991ed0bba043435f83a111251afe1ee8759021913468f686090b8a0f7435f8303130226244c586fd09da425c418881109a21112381c2610e060ffc7ed47038cea0bf2130c3ff0cea09847ee89a70e521c0c1ee85dd021a1d6480488608e070ffc7ee870293df0bfc4cf4729971e0bf2381c5dd035e40243ac870285fb0bfc51642618bb60ffc0fc82fd02c2098217ec2fd05fe24e217ec21f05fa267a086c3ff03f2035c8be810d0ca60a9c3944813904e204c7ef85e0901b253c8bd893889cf171c27385e08ceb19d41808a3c8d370e1450242ad87c60ab20aacb4902aa27ba33ac69b06022e2c12c8a3f148e171c8f6822722d2292c078818308a61bf45d884ed0cea29244069096976310042ee879a971708844d04b4b89da2a52381c0c922fa035c32987030d12467a54fc097028909668d08395034a23b412c44e1935626b42d784e10bc120762e2881c8d7f0c541ca86be8d37088c34d893a8d7f21340d28b8b0d7e222a502c6fd0b091a6e111869b041628140b086090b8a251c56b9169044e24fc0c180d9140f13b435086fd24112816200860c84c309848b449ed99b631224f1c043007a04f2196c32d047a0a6c32f871c855b07e41ff80d722fa089c156916892b71b5c38c885310aa20447f08bdc923b)) (q (ReplayFast.packedGroup 6 0xb9c00f80d10bba0cb427f87530af6233c2e1851101a6357410c8ed2865b007c2d682e701a2048c36e83f30ea6233c2eb85c30e96263c37a89370b92178441a876b127a1b6419742e786d60f5400f83f305d20d3406883a3013610241db837305ce1b5c8a4886b0f961dac19683990b9227a21ccd14910da212c435876b0dae0fcc20483b706e6231c1cc886685cf0dac09183d10b920b9a1e8c36b0b620344091917b10de209c1908ab88733198c27e87170cc21af21b5c34d003e0dac068801f05d2048c5308a251ffe0e8c04d839907a220cc41a87c9082a1dac19684218db22a8220acfe117990e662e489eb0bc10dae1cc8373076e3052196c38106220cb2129caa51542094c537434d85d20d3424186990b5e0344091836b082a07cc2e48681084213dc4b385e1154a20cc28a869d0db231cc3be8477153510864b38aa0882b10542e28a20882b259c512436b86d617244b38a6086d72af42e28967157d0d3606882e902460d341b585c91ffe10545508b4b1011105606882e902460d341b585c9082a2a9483c84ed152d1056068801f05d2048c1a6836b04a6105460a839906aa438c04d85c91ffe1084404852f09ba05740a281ef122e0bfc5224421982a0e641aa90e305fe293a20acfff14de1d84276878886d7288451285c50e0628621a6cfff14c2296c1ea86a310de209c1908a5885d331bc00f42e78e062952129c6d907022442117c037045e15540b641a590de209c190401f803e06920cbcf9d1eaa12346a9401f85ce28b400f836a82e7026c1cd826b18121aa40cb401f85ce007c07b80f302e6298c04d839b05d209ac011829104a6302418e819682e70b9c00f90dd01a2285c2e4812314a6036418883810f3e05cc2ba8a770db2425c41a876b116a1c720cbc709032d0b9e10d80d1060e283a13cca6f18f229a20d5c09b2381007e068801f1d8d06960688ec6803f0d3417380d10bba007c0d28feb0b9213dc2d785e11066200c34081ab14e906961a685dd01a2007c1b5834d05ce048c06881710bba007c2e481a510ce1c0c53e857502e609e41f4c3e910be1b7a13cc27914c50b9e068834d142d09e6173827887eb13b451943e3a08a21221d7c21b07570c04508434d81a217741fa42e787360b9a190c5c7075506ae49787f4834b0c842e481a518160d340d285dd01a2007c0d5836b85fe29020d5c1a501a220d43b5812302e229dc36c85dd10ce15ec331871d0e2e0dec1c086f514c606ac8b0432181a2285c0d2c0d104361ca450f80d1024605c410d86d90712219c50e86632102139a0b8c17114a505ce510821b14f105c610d8a1281fb34c41958d5881a310842ed817101a21054369860907fe05cc2ee850d131e2b5c01780fd0a76034c1a38afd18fe0e043b0417381a21084369860902e2034c20a85dd082614344c780fd0132320207ec1230ec90346210817102e6176c1ff8afd01fa0d1c11385dd0a12176c0fc8123131e1a643ac860d1f5a035c07d896f119a19bc610844b01a201145f640fd834a05cc0b88347044e176c1ff8afd0aea0dac07d85c103f203f4298853f0b5212045ec866d0e7a0edc61e40fd82e615d411380fd09a205c4210898f0aea2b5c478832082e345a40b985bf07fe176c21081f90bba07840b889bb15b216a422585310a1e244a0b8c17122d207842ed83ff15fa05cc1a386d30842089c56b84150b7e048c2ee84130a1e10d41b58fd711e2447434a8b8e86d7220c177843e82e305cc2ba81710a060daa0b8c171034b10843064171824605c41b584210c1217140b985dd044e03ec07e8ae910560ebc0d28830875f17841118c1686d710845b28559075e048c0b883e3084245a41ff81f906d62e022acc123084218240b883af041617140b982270bc203ec07e88311056069640891690dea16fc0c181a508a6156447884350a2644742a443af82e20eba20dc1a517ed0ebe862917c82e310845b29169084205c420d8173024617740d2836b17b223c41d785bf07fe176c0fc89bb117e23cc329868301ad0ebe2098435064317741a3900d0a1e407c471417182e6108409185dd22fa220c1ff85db22d22b5c0cf8171117e3784190868282e345f444185bf08261aa43538171086a18141d785490e6a143c5e04789852e299a3b2c20b0b8a24f4404894e8dbf0e0437e88a48d0711f40fc8fe315b202a48a78c388ceb0adc795442182e610842ba8a0302e610842ba9211149510869088421005e2b5c33a86df0d06105429d84f10ec317144048a6e8dbf19d49088ad7147d19d6908822722d21084017818301b21b7c3b084150a760a5c33a8a9a8ec3055417e46dfa42200bc36f8415052e293a36fc155148110862e29169044e03c4229809507fe176c5ce9211005e067c43d84210b62051426e8808884310849088ad7147e29bc3fd86838602298a210d211005e0a5c908822701b200bc0aa85c508420bf420a8a9b15120aa41c086fd0d422294409885c8843293c3fd8a40862f2d643e841f18db21b7a0b9c173062e28d40f88a8d12922a5431f8683082a2a8218bd169030647b456b817303e2412418b84150c1213c42104317a3da05bc56b83170c1245a40c186fd09e2210a2bec5e121160d720f8c1f10b5a3ffc51a857d0416105431f457da4220bfc2be41f182e647b43b08949153a18fc2e284151542) (q (ReplayFast.packedGroup 6 0x2d5400f801920cd021e00f8ecd0033039c10a8021010e484400c82ed035e00640738215010e032415183d9059e19dc90f9211004205641ea85b107a61cac81a81a482b3039c10a8087003203240ac90df07b20fcc15183c9061e0b2411e82cf0cee487c0108a3d136a26941c083d30dae1cb20acc3f302b100668a28018835f06bc4d14019842a039c908802100320f548bd886f104e087c0d2c5b10642069210fc0e7042a484401083d522f621bc41385b10461085610f816101ce08541ec81f90116176c1f99169173a0aa46f3421f803e048c12c80e707e608540fc85db22d22e7410f83d902c2379c04582a991860d8a10fd1450552087c19742a9803e45144da914910de209c51e8231864226b210ac0e70bba08546f383a32121085600f823082b309bc0ac420384d60c720c9c663215d056615183d92056437c69d40e7a28a039c0e38159032600bc0d7c2151425064e0c985b101ce0e2c8a486d710d621bc3b588270e3a0c843318a80834b085450e41938326039c05e81a5154a293c0d7868f0fe5064e0c982a90b62080a0c9c0e7149e06bc54d84ed0d42171411380d910261f440c98a6f182a0f643f941a581ce087c07381c702b20694304816108890696873876481cf0f6c073843f034a021c1b9868f136106961ed8161087e039c0d28503147a18242e2836b005d069621f80e7005e0f6c49a81610c120f6414b8c15125505368b4819f0bb62e7411381f90b1e2f141e482b10c0e106a073c43f1342114c21f8a3d07b6069411880870192437c8a4886510de40fc41384d7140a175c073899d0b9226bc0a6886681cf08c40438bc908ea039c1908a1c81cf17244d680e709da301a26bc5c513d62022229c3d5087f38dc1edc01f07b51056328837487eb01a40de43eb8cde16a21edc9ef13410f560d789b487a3269c1d8c3b114a50f1622982088763059453b43af910e41841d5c07302790e668cb84d886e70ec41b985b10e42171401089ad09da0daa1b9c373004226d21b9c021010e1fec159d21104fb268418089a6835f085451241a582b2268a043c1af0566021c01080bd04fa06942e489ab09ee0dac80089a28567008405e8159134609f40438021017a17244d089b51356304c432903f167a26b213ed145035f00842ee916324220dca043c021017a021c908899c810f00840d780bd04fa0dcc4e089c50b5e171427b8087228a0aca043c021010e0dce010822701b202f44d080bd035e26ac40e89ad0fb6202c270436b901226d2159c809139109f60ac802f1371095e18a8634812b183c04a814484370acc39e42038b8a20220d1c403217500860108e37003d034636886d90e7a170453b40218406068c52080d1142e00847f585c909ee16bc12b41a3843603441018a170b9200847f584f70b5e068c4048a7c843703441018a170b9200847f584f70b5e086c52082578bc220c481f8b3d14e9086e1018a5302d6007a101c0d104360eac06880211fd6086c50e85c703460dac51241a381a2008400f82a307c23fac27b85dd0136249c13788670a0e09f4332892d11c505be1fe82e315ea080c5da86770d1a153c0008ff881a3007c0d1802109e203444df8a7281a3007c8f6916903062b5c01084f10346034412b816f06e60df61808a4a86e716bc1808a3f062f1bf418b837c829b13f483c4021829a0dcc2418021073229d45628a1721ba290435080e7075e16c4409886f0fc50ebe1cc814d0a72294a1ccc14d06e60eba0a6c3730906007c01082ed029a219c1cc823714e90e66433821b046e28721b9c48304af007c01087210bba095a1b5c5b713d90d7e2df83c486ab16fc345432d8c020d7a174c5b51f550b8e0628ae0843307e45a241a59b1202ca0acc323156104360ac86cc817b071c43040bb83f6214203ac7510c65000e05e80030175008600f85dd021a01d40108a7303460c045224075803e01d453e821b144a068c07ac301149d01d600f80c90d220f843f790130da203d40d285c90436290453a90dd07d61a84073821910261f0442e809b027a223c433829d0152198c1718075204e1a145314219981629dc1908831106640fc40a84d708ea164444d902c834b007c07a869101920f8480983ab142d03d600f869101920f8480987ef034a089c8b480f101ea114c4158435012a1f720d2cfcb07fe468c8f68ad70bb61aac836874e829b03440b8410d803e0c8c0688feb201229f410d8a2481a3068c017401f803e0ba408680d1024628a45188a331476069460940d18b5e28c200fc10d003e28ec0918a29145e08dc519401f821a007c10c81231452034450785bf145e0f6c4678753146e05341f48a2a85cf4144042410d81a2219c00f82e9021a172410c812305ce1c0c2ba835507460fcc2048aa507d20bfc53790e3149d0b9e3818a60821b0cb400f821901a20d543a9898105ce0dac17f857515661714086880886d70cb400f83550ea6034417f8ab4865b007c1aa83f307461024871821901a21d4c4c082e710ce0cb42ba86f70e050cb65618867065a15d4569432d89fa171484386de85cf03440918a128433086451a8219065a0ba417385c9043228ec1fa9078865b048c51442e781a2283c10cc0d1065a287c10c82e7065a25221a6c67f15990cb6184832d05ce0cbe4a18123127a253c11b8946865b0cb40688866865b) (ReplayFast.packedGroup 6 0x137c3af40198a0a0d52007c019001d02ce00c80b289b700645a644d780323162229c01912bd111e00c8858845b006411644458032271a21fc01915bd0fae00c8b3887d3006455343db803226321eac019154508a600c82288457006411543cd8032288a1bec01916cd0de600c8ae486e700645a1436b803228321aec01913650d0e00c8b04865f0064556431d80322bca18dc01914710c5e00c8a7a85d3006454342df80322a42160c01912990a5e00c8b7684f3006454c427180322c72101c019141506c600c8ad482e33a8c7f440fd85d2066207cc171184603e45fc827903320a2c10140f982e2437c151900701fa03e205bc97d016d03f665e8c230cde09ac283850b104604e414a824b0fe22ed40d885e30bce146c225878d0a9103e60b88c2305be0f6465e826b01fa093407c82710c2a1fc414b88e2832737f4708845d1c0d03e60c980f910cd064e1db81931fe103ee07d8cbe852f0a2418e4193987a219a07ec01902e2308c16f83d90546401c65e826b03320a4c293862d073618bc05980fd01f20c3c433819304e313cc2748a8a832709c41098193142509c652981938dae0a5a07ec01904d60a4c1cd80b3052a09c48b982c101f645a40db8cbf00ee182401e8ff111020bf40c9821d14a6049c07e41938326251a05bc0b71c550bf617e8943062e251217ec2fd14fe13ac54542fd89ea139454041b182f606c42bf42c1820202720d9c1b3201505c665e80a5184619bc13582fd07b20b0418c829107360c6c07b8137018a183c07c83b7065e06e40b8432f87760cbc3ac873f0e8621fc0ab91c8865f458c190c5d3214e17b218dccbd18460bf41ec83dd058209ac18c829505220c6c1cd837b0cbe00640598321043a253a190c32f0dae0c8400c80b30cfa08744a2432f861624f2190c3cb057a1c9a18dc65f0d3e29f4539894114a616dc33e84fb16d21f8a18cc0a5026a303218bc4f509be251a187ca7d0426289217ecc23197a09ac15182fd01ee0c6a17ec0a5019e306c8808c0d114e092c174c5270c4a0a5216fc2a3186a404a158c5570dea144c1f5888285531c1c5be42978cc63e8213cc6250a4d09be1ab888484b30ff43a2425384920f7480387f9159108de1da8d788447006453642218b9614542218556843f0064526421ba3da24220d1c1a310cd082e59283571595069e00c8a5e82e70c1c04a40f580e644c204ac019012a2a8c0d3820b012a03d41ab837c81eb2a9436b8389079a28dc51083011496208c54b8a6b01ea1414547821f150903d604d871f0af2051479d8a9d01622a3c45d82e90cfa138c47d852523d5025600c81a7012a2a9c04a81a702e60d5c07a4173812a082c0d38a3b144a15e412983011046293a04ac20b034e025410d801914460064543801907d229b418081731499025610586d70712069c1118aeb06ae15e411880950a0a088204ad169033e247c1138095121508c651a869b145508861808220844715e41118a0f143e1a6c50a830110462842111c8670dae0e2433183e90e3a21547f08c7904f20c040b98a48805f00bc43542219486291410fc663057a483a10dd2110f35085623388668417069c5308a5d0032297c514820b14262bac528869b0af2296a105c3cf0af2296c36a85b50d4604344358475102e082c2828a5908ee295a105c5150a5610941058a57084e2952105c5bb088d069e0d38019001e15e40d7c01907c2003c84283e10b7a1d4439d87390d0e468c0c0907b0839069e5148019001e069c0d741f38032136c00741af8032003c2bc8019001e45543a8807509ba28d451786d90cc606bc2138a30835f46345b88f68834b00645728b0518f22bfa0bec17d15761b5455f417d8dae2b420b8c3fd17061c2c1bc4161918e2aa20acc381167d053625490048247006462d411f8baa177a086c5cd03e61c7c46d40d188863e62017c76b16b9008633f867d15dd007e80884308033007c00c85dd023e048c01081f9005e2e24908883f06320584086811f0246008400f80d1005d008600c85dd029a00848b1414d80323b1a08fc01f0032047c01792110df1047e00f801902e1034615183dd07fa0342086c75915d22d4406b40d183f223fc1ee824904de227c5d340bd91fe0f74124826f0d122e9a043c26f0685007e00c85dd010e007c0e380bd04423b348b185db023e089c86e838b148229d406c85c70d42204c42e80d105f9007e00c85dd003e00848b185db023e26841808019003e00844d3401f80321774766916b15ae47b48b486090306171400f82230712082c49f831107ca1bf418b835d0f9a214c35d871a803f00642ee916b1d9a47b430485c522d2067c0c18087003e0f8411383ff0bb62b5c1918a6306221bf41c0815902fa1704470810d0fde1b1c10c814c821b298c766801f07c217748b582df034a03ec10c86c7021a086a0d2c94114e6290427c85af07ce15f20bec63f1291056637e8ffd21de07c2068c3e10d22034438e866314e1039e0a9817c810f039c04380190bba1db437a8ae901ce45244378827034a021a073c0870442006453e408781ce021c00c85dd1d9a458c90889a1060227e411b89f6810f0084043816101ce182400c80210bba45ac56b815904460a5c49f4159852e298a073c9b50032008437240878032177400f808701ce2d5400f905a81cf021c00f80190bba)))) (q (q (ReplayFast.packedGroup 6 0x172c23f420787e23f7429c822701e2036400783e904f2069c16f89510d421f8c103867d09c614ec43685cb10960f5435e87490cbe092c892453b85fe01d229cd211043d14be908852585fe087a28ad20f05bd143673f8d1b0396388a284c6410c7a3f0a281c4ff0d4228441098a4087130e2450d44ff943a084c53a44fd82aa219a269ce4f039237d2264c01b090112d62a0919488ff1bf44ad440d8ae610f2205c9ff13ca1b6c4fd43eb87f227d2168c3b505a10f7e2de896287070e0c4718ba109690ea63cc8bd6873332b4658846719650e261098a7281df1804077438391c60e0c234845b1a010e0e67984631e910df63bc8ec908390d561e386e2865f16644c142fb82e6240210acfb71f8a08547ba40af854a02fc057847f1c790a9e2e983bf05460a9c48d874485c31d544c342b18b7a32aa128c139044d08c61be830107d50886180821e8417016404141f3868e2bf4772415585d2036c53882e9060200ba06dd10b1032433a068c6b91f61023e09b8139009e0a2c2f58410805f00bc3aa80d1005e15cc1ab91f9011d03461ab8a4903e600bc1ab910b1032292a047d0950a8e38c2017c0d1005e0d5c2ea822722d201dc0c1808f01b62c6458b8b1b0b722c4c33184e9088605542e580d903f22c5423b84d3101e40cc158855c82ab17548b4822707fe07e42828154811f03448b48077044e0ffc017808f06ae17540fc80b313be27744ed850513b2198c274844302ab3de45d486f31fd2199431284b910822b7461540db86ae290c06880db071a17542dc916900ee089c1ff835703f205543a6917d110a17b46f086530e1a46fc09c83690a6222820aac35701a2292c0688663071a17548b4807707fe00bc11085eb041613a42218f1f1ef22ea43798fe90cca0a2c7a38f7f0c4a021436b8155060e19f444642218ea20d5c52740db805e0d5c52440d1805e0d5c2b98a48805f07cc11080db07fe023c1ab85d503f206dc068823113c227544ec838509921b540174231836e036c1ab8231148628fc331838317bd08c60fc85d506ae0ffc0db80d1149d08861ab8a4a84170d5c52341f38a96148c047857e833f372482a920e81b70d5c52040d18b7a1d4460f408f86ae023c0688579163d0346047835703e62c8c1ab82fb0eaa03440478aeb16261a6c58440d1811e47b41ab8b20811f45a40cf822701e2023c8f6891f01a2036c105850510f60512105c35703fe082c2218b2881b703448b48183044e03648f6835703fe036c839857901ae082c5948b270d3e13a42e583990441036e068835722d207cc8f6807715d61d542bc80db09d22c5c5858b2d165e1a6c59540db95d60d5c06d8b1b16522c3c282838503ce3c7a06dcaeb06ae293c5248a3f0d362902068c1f306ae034406d85791665036e06884f3090645a41ab81f323da01dc57585d50cfa0bec06d81550af22cc42218b2a82ab17ac7bd40db87fe2b1c83d88831fae23c434940d186ae47b411380d922d2060c27981f301a219f42138aeb05f61d5406d8b1b162e1b5428a847709bd036e33e85b3241e21b44038f0f16161a6c59640d1966e0b8459740959f7e0ea44294075812a283c18d80750eaa0ffc068837b081a0f5c5148095141e0c6c1c58381133e2bac51540d180ea0344197893881a328bc04a8a0f063601d43ba80d90bfa28ec71886f5212a1a7c3aa83ff0cc6140438d885310aa40fc7f08c4b14521f8c7fa8a3280eb28b403a899f01a2087449c40d1812a283c18d8a2d06ae055203ac095141e0ffc18d85d5173a2bac515918f070a034451d875122aa15e406b8afd068e01d489888a1145d034604a8a0f07fe0c6c8c78a3715d615e411840958636025406889390eaa102a068ca2f012a0c6c3a88a3b0eaa28b406d899f0cc615e451a84c90daa21ac3b5871d07120e145148a2b04a2055204ac09501b6267c2bb831a812b034451680db133e0c6c51b84fd127202542e9857916f628d4518851506aa28ec34c82310cfa0e5441743558636174c5bd8a310b7a0f7c39d8739146619dc3688355145d13f6068840b842e28b2068c0db133e0c6c2fe8a3b0e420c6c5198a2f1c62454c51485790aee1de436b869d01a228da06dc31b042628b484a85fd0eaa1a7c51d8a2f0cc60cbc49c850109fa214c42a903f1fc20c0c513840b146628a42e780db1fbe1f8a27ec31b0bfa28ec71886f50eaa1c5c36b8b7914510cbe517831b0bfa28ec84a869f0eaa174c5bd8a310b6e19f484488471fc22de43f18a2883630cbc33f81b089f71d4c09144f98bea2f2a27bce6d1e52073470844f59c4639fc0e68f3689e320dc6e990fe89db28c433f8a92869b2abc1a68aaa888f111c27683bb03f21cc484844ed888e07ec1dd81f9176a03dc01880ff182a010c43d8bb717ae02ca25fc8f11c6103a607f80e9078e0eec000867705962322223c3bb225d0f6e1bf83110db6225a15ec2bd0e490dce0908d54863b1b541a14129992204a4686431586ba12fc0e38447071a0e2c1b984ed07b6003c3ac917d0e12003c30b81f914fa0fe418a81db22d2089c9088973035a41ec18e890b0cfe025c69144ed838e423a1edc38d07b513ae007875884ab0f741e4892104aa031427244879f4635842438f6689cf37a435a86b30d763eea272c3b71731138606484b902960b0a26fc5b30ebd0d5623b85b3084e) (ReplayFast.packedGroup 6 0x15ec85c45758392075c72644ab802a12aa28ac5fb0ddd136628a83e889ab13642c684d489a71dbc2ce817887c3052c1c1436f86de36dc08a8d0a86df04bc8754355816615e45ff4087909e021a19dc6730b510206040815485db12745e442a19b760a82152c2c50d2d07c60fc81efa2060bb44a040498092026c1f085750b8a003c2f587390bc6012409d850503e2150c0f741f187c215d400785c50a0a012409d85e30bd61ce439d86870b7e02cc86f813903e214cc225857306aa12042e4801b035e171c11284d283e30f842ba800f0b8a1414024813b0bc617ac39c873b0d0e16fc0aa857f03e2198c0598225054907c600785c50a0a15d41f085eb0e761a1c2f180bb009207c43058b9a854b02ec05984d30b920a94196c0970122008a112c1d703a2376a0f8c5c504a201220f7c03d0b6106be0348b91213206f2024c049035e003c2e285050aea0f842f585e30e761ce433b868700020cb42d4844b21523a54290815303de07c40594049835e003c2e285050aea0f842e885eb0aee15cc39d8739016619dc343800101760cb429c81f1044a05e4062804905920efc1b741af801e15d41f081af1db10126024858b13c506be00785c50a0a15d41f085eb0bc61cec33b868700020cb40d785a8865b0bc424080ab027906be00785c50bd615d41f0873b0a661b140d7889f06760cb46c8857f0ac2443c69645cd889642a474a45c9827625fa2e3c66302a917168aa800e8b87183c81145c1815605020c9d1470a86055444381928b7f437c146809701220b2447b90cd0176112c2bf45b182f642dc1aa90068b5f1ae43598f3889c7138c0aa459d80360054084458b818a41d43b744f389e605522c3c51b0a910ba60aa82e91d9e424a10dc00f043515ee2ba85bd0435110e22181548abb157469b82b71a9d157615a82b91d75145e2ea8afc89f7145c8fd44e389c6432c67284631e29104e5788af8873f0d8485043838706055210dc2c1043613ec847421b8aba086c1cf821f08262d1c373857a8abb0c0c160439f97de45aa10dc2c1043647b43cb916a84370e7c10d4427884e05522adc55d0b16156a27ec5f1185513c629888408733153c05943418ac215fa174c39905d237f42368dfe85d311ac2348e1083e320dc0e884f08327064c0f88e0908b637fa0f8c46108ce37ea0aac86705d207c454485bd02aa3fbc538834111c23fda1a0c2e903e21d4454441f189fa29c417481f114aa0f5c39841f189fa29c4174859d1432442c0c18587150a38c437a81f113520e2c54085cb12b507c617483d30b3a28642c38a8515d615e45328a830d460d040f8459d83fe219a04ac3870daa025438c458790ce0ba427e887914e113f620084fd0b0e219c8f68ff08b0f161c54241c18ba60f741ff83c922d20bd444c81c115ea22fa2c3c40109fa3fc417488670baa3fb4532869b1fc9153e2dd85050419125e1f885d503f216ec3aa8be1183d02f615183dd01790bb6109893685c71aec7e0426d8ae610e212ac3fd215905be09681331a2502be1ee82e307fa0bb4151816f15ea2ed417980af04da0952166c5b7175a0b349074255892e09521e4d16900de089a1abc28705ed0be605683c88247048c16042f587ee213484d81ad0eb90aae32d8454833b1d54026415f812e0672079cbb10fee21ec54f802281a3001435780d0811f0a6c8c08290809b10441d183ef081e0edc1ab857d05f23a6c026808f0b7614145bd90c3065e16740df84b702b621ea047c3ef081e0ee420880f3011e0a0c09c82f2811f0fbc20783b90afa3a6c079854f1ba201341dd841106ae023c0df91350376006c06a813d02be0a141558538811f0fbc07982f9081e0ee41db84110bce178c2c38285011e0bd41798bb50cde3a9443a857e8b0f0fbc20783b91d36153c026835702bd153e82e905e811f01341f782f9081e0ee42088285011e0bca079c0b3009a0fbc207857d1d360be41dc84111ba20d5c2a780f30b0e051406a9135008a16bc142906905ea475c43390930392075403a8cc9056e32ea2d7c1450a9e03cc06a804506ae44948a5838310cd161e1f78411081e0ee42be854f05f20edc1ab8097176a161c2b981bf1d49161e1f7840f076e10442bf913721aa38c22a7c2f30506050a026c3ef081e15f474d82f9076e0d5c026854f176216ec2828b7b0046430c2ce90168a9f01342be843b087217e42fa85730e1a38c2026c57d07de0be420783bb082237442c383570016025c89a8047028a04f428280b30d32179c2f1804d0ae614c43ec85a90cde0aac142854e809b15f41f78097008e051417c8357226a14140598dd10b0e1a6409e8c4b009a2ffc892838f2296153e28688670a9e11940e781d51bad16b60c4818b15810be61f78c4b02f616e420783bb077210443a085d3041a2dec2c7866f05e60be41418e930279108636b84208b23073c65a458f8f1a05ea2bec397182a438c20845758b7a003a2acc643239d155e0ea81cf1bbd155665c81c91995153e69186ad1a4d151e5cb8d8c8a73179c2b340b78d3a05ec05b452f851e0a1c77144e39e2e3c7c22f8ce887b716d40b283da840f138c103831689c74844110447f87264132103d2110a72081c4c883d5982a0f6429d4207840e0f54297807487ab0fc47ee81a704f2003c1f49169030648441ec90190d1e30541bd83d50446)) (q (ReplayFast.packedGroup 6 0x22e0438307062d021e1018223238a069c095835d06fe030c8a283e90622021c10f83e7040e05440ba807507b21b5c045829d030e42c443287cd05ae0d6a045c203044647140d3812b06ba021c10f914507d2030c1038151079a135c1e983110e3e0f9c3b1879d011505d6061820709ae45141f491c5034e0f4c101822306221c7c043821f07ce0a7c3ef887117e104ae043821f1c6e14ea061c2c1010e05d2045c91d04f1021e10182232002069c04580c3010e21ac3b583810dae032e2e3871c8187022c1e9825a811745141f44087859e01d41518de71c6e0f6441d82df0196069c36b901d184e030c85884470cee061c045808721220c7c09540cb9c6e0fbc057890315ea4244065812a859f2fc412dd001034d08ee7948f1708ba3c7a101c3d50afa087a0d9c47d11a1061e33b867d059e032416f41758606087a0a8c223030e0f3203bc0770832134207dc17501f602cc1ae85bb0bb60ffc5ce9169036622745d4901b21b210cc2b98123040612e44fe84bd0bd646640a889bb22fa09ac6328c08840745a411385db07fe2e742dd81f915ba02946158587004613c406585eb055906ce1ae80b3044e45a40ba80fb0ae6048c0d985eb22fa035c31e8c6505de1afa0d9c35d0ae6048c0ba85db016618345ad822722d203ec2dd81f904060e0c21a85310b5211f40d9890f074a171c79442038bb602cc1ae85bb0bda15cc113916907fe2e745cb8bc323320984301800d086a0d7c4898b07041e308a0bac35d0166153c15940fb86ba03ec10182b281f707e42ed80b306ba16ec07d85a90a3614642b983ff08961e342988b9d22d2089c5ad896102ea17ac8be80d70c7a0da443e825b117105d6489836b023903ee059835d0b760ffc2d1847d02ea03ec21986e911f215220e0cd1508be3e0a07dc0b306ba15cc0ba81c108f61a5423e904b07fe176c86c860d019a18240fc8b5b01f623f411d89fd094a17144d6423b8a7e231411d417588f611f42d185730b7610d40ba85490dd21b84825887d11221842101c0b3024606dc101436b913a2e5c1c1420387ae125a0c7c2d30247048c0c183091245060e1cc835c82470d74059854f06ba048c88587550c6a01d2091c18306d6048c1014183830602cc2a786088307048c4d640db837e22641f880db0baa22fa091c1230eaa1602091c18309d2110c09181bf031e13a420080b309063e0c2c08505175e18d41c88db50bba14546a8822d1c1d048e06d81230eea036484a8e310d3e1bd426a91970ab50b8e35c82e2854336ec15089d68c7b174c2dd81f907fe41cc06b917d0ca630ec2d486c90ac230bc83d85210a622b6425e4635a20a0b4a319c56111e1185e1da91ba8c1b140420dc4e912610eb653b842714e50c6e00b917685cb36cc6e1845d1b5909c607a82711c6e0c2418d4271a0d603d608f810b04e20b942bb8609025a04cc3068617075a34343578d0f01ea106a1d6cc81014a362c319838300f201cc4b483ad052918ce08586091c76106e20d8cfe8c2f09c417285770c1a17ac08f812d021618241998bab08863422306c133023604b464d85eb1945182e67d845b1a0d181e7ae8f8108be344a24ec0a7093910fe682845b1a2104c60988dbc87c323c480f438f85320a6c03c83e085cb047c484423b84b208ec3a042578c161a7481e83dd04ad09c608f810b04e245aa0b6c83d02d909c613882e5021615dc304811f083645b41c7441b88860cca1c7c11b0bd636d2199ca1d042e29d2172c271021615dc304809303da418408d81331b3e0b946d742718aee07b41388093023e04cc093810b0c12418487d8d4b1a7e0b96221840314e909c608f80930af215dc455810b0bce17ac2f183fd0e8a418c81490d31165092e3038b6282ff0ccc0bf411f84962bac08f899103e70ffc2ea81f2849f0c0c520424b823e092c71b830b060609c2125c11f06060c2421f411f823e0566184830b062e38dc03a411f87f6463c0ac811f049602642ea8aeb049e23c457e808e849f05641fd811f0baa41645758883071e2bf4697416f861624020accd7111a6175430690610b760fec84d811f20b22bac0998127025a185c835809903ce05440ac808f05360b9447886270bd605ba0acc24f008a323464584430806056441442e587f607e4148808f05360b942fc8e9117b6106c431416f82de33a43888d108c2f042c304460d8216034c2ea83fb213607942858c808c0f109c5af449d893a1202302c5d1179117f623380848be3002421e45e1910e2eac0a145df89e6065a16cc5df05ba0b6472545df9af60b6c6c045dd8bf6435c40f45c99d1a3f547168ee1029207240b345c58886171c7bc45bf8aee05ca2c5ca77143e085c4a445598ab2085c5df8a7c8ab3252436a894e8aaf118422e8f5a8aab1a044574021804229f2239cbb517a10556239815488df11bc0aa446b88d60552215c42b02a910a6214815489d313a40aa45018a020552234c46902a9119e233815480ff01fc0aa446588ca0552231c46302a91186230815488bf117c0aa445d88ba055222dc45b02a91126224815488db11b40aa41018b16040225ac5570aa9094e1d0825282e710040b940fb81f641620f8c1c703e1017602e855883c3078425a457b8af643922d8c57b11e90ac631490c881b7036c103421b8562086a017c02f040d0aa62eb82a88b1b) (q (ReplayFast.packedGroup 6 0x4760ca80cd85aa25e2021c6290c4a12e40f58583023a029c153862b021a0a3c1018085050a184c021810b09c205ec191839d048a36ec3d487b1020e115c0418cff032a3372021c0430c4a03340bd839d066e3fcc46042a783d60a3c08686290c4a1ed415385990a7a0f3408e8582854f1ed40f5862b021a0a3c3148203010a0a142fa82a7090643a482f8779089a07ac2fa86130b06148c2298309125a0b02229cd5b0f621fac2188cf11dd2395c1348f5c889b15cc5c242a783d61ed405982a7021a0a3c2268b92879b07ac059853d0b0617a41e644198a52072c11c43e98f1e0f7e238850e872343a42b2855f0ef22db414282970c2e141c1c883fd0e961d641d1839d0b0612ac8fd4391801e25c428842978bd61de412c4111839639ca067c23109060a14147810d0c561894285808502220abc2628bf9027e1ea408383df052e0a9c137897907fa3fcc07c83d907ba185c1d280cf0a2e43ea153c5f70bea43a482f91391d3d0a5e086828f046204441ef85b9090608c428586270c520a3c2fa8bf9019e417c0d3862b021a0214157813f0f52041c142862504de25e47f983dd0c2e25f4399816e84df09bc67f8cdd1bc6343a137c45f063e1b2c77941118c56120c28584270c4a189c2fa826f07de1234241850b12de044406984be82233ab482f8beb022109be686844721d23ab482f85731b722fac08b82e712d508c61378231052e1894213810d0bea135c33e85d307420e4c31386250b1a0a3c086862b0c520a9c2f78bf90fae02bc4bc874f11e215cc8558a1f16ea2ccc26986ec854f1a0433e84830bea17e45808aed0ae6155438684510dfa181a137c231052e0fa42f586250c56189c2c6839d0cfa29f424183a1016617dc2c6826f07220a9c7ec43e98462120c14785eb0c4a037c31485f70bea0934874905f002612048944231852e0e7431386250b1a120c086862b0eb2141c2418fad18c219f422982310bde168214bc297010d0dfe2fa892c852f18ac0868419010a0fa4213828f0c5218943138573052e111c0d3867d0d0213b41bf857702f513b65a7804915c50dfe1bf832b08be32c214bc419051e17d414b441987d2120c14785f508322db427684d917f2141c31280df0bee127489444ed851e120c20c84fd09da0fa227ecb6d0bea012426cd10d20bd106631286270832120c1f484d909db19f421385070ae62a8226cc28f0c52189426a850688e3003c2f5878e87d311c41f444d7851e24b422344718c4e189420cc3ef001d0fa6238828f021a18a431283e9083243a422384d58bd60932223cf7b08be343220cc471088e0e9424180b307d20fe420c84d18cfa0c3a25fcc8f08be352a1c8c4830721111e23883e9051e043431586290c4a189c2fa85f9073643a438684470cfa05cc53e44478216079c0f58447092e384c0429107034d125e2f583e687d3120c08686250eb243c433e83e888e30e8c2c08397097d111e664845f1ccd10fe73781cf1a1910ce36b8ace8833174c2fb85f5218245a4632874e87cf107412c8978868f3afc22f8cd6852f3ab40a1410d810e18ac0868625052e0b0c1a384e914ea0f261838074868f04342a7829789d213cc545410d89d213cc28089930a020b0414b84e909ba18a431286270bea165442084b9023a11d42d383e713120f3c086860d068e084c4ac43478792089c5ad9169172e2b740d38c2b0daa265a086c2c10af215dc48289970c121b5408681a7068e25621f3c50109ba11c4160429789d214041f382c1001e0a5a1f3c4e909e6140426e86290c4a189c2fa83e708321654420811d0972169c23e89990fde163406690d709fa25ec01d905f132e1b640d344198c4a189c1f7899487cf13a427984dd0c52189431384190f1e0f9a20cc75112650fc635c83d687df1d443c743e796de16545bd43d787ae116c2318cf487af3d2c2348d0287ab141446843d3884e3d7a1e6ce77039e34521ccca79042628821c8c21306990e161c4868100e90e066598461195d0dfe703832b1efd0dae1bf836b08d2119c675437f9e2e33a42358f2886d733942368f1886bf117c7c5435d89e60e221adc4e909fd0c7e22f84691ef90c5e22f8e6286231d4412c42d785ae369a17cc2011c5e1e8411542d7993a117c6d842cf859e116c2318cfc859f34242348f52834f069c7bf8d1108be3d6a151cf9d053f11a468b429d88ce11ac6864279874205ca12dcec9130a1d3a129c979216509366918f9308be3dba075cf111b963f347c980eb1d0d088e17c85a8844318743118f56840702145e9803919e1069e0d38f4f08c633e20d3c469087d067e1e8817b120237e200cc5d507ee23b4575909b0afe06b400c41878bee10cc240417580ea1a04276416b82d607540e48cc882d716446ee415184da411a095cf7b17fa39ba07eca1f042629da061d00511b20512045c45f19d9021e043815122c603f4061808b00ea05d412940c3810e04ac00780fd02a20f340d388ad018503f6043812b001e1d6404383170442021c18b812b001e0fa4111827902a20f342e7821306ba026c1c2808b00ea05ac0b983fd0bae319c3a5869f0d4e05d437a88d51852093416f84d901fa067c432825f040220b20bac2790256003c1f4808b00ea021c18b80b101920b3416f4151840e04ae160808702b245ca061c323010e0c5c0b9821306b9) (ReplayFast.packedGroup 6 0x15475040cf8d5e00943da85f520be0144015801f16da18ac31486250c4e1de41c889791b1e36046e682b714110146015801f004a2db4142828f0c5618a431286270bea326464b8c9f194247443d487b1020e1fac82f811100a2187c6f28c950722033a01bc01f004a2db4147810b0fc235a2015c0f5025a03d40128b6d050a18ac31486250056361c6d48d9700ae05640e787b51af900ae07a8025050a043431586290c4a00dc7588eed0056110432f846f0ffe1ed44248e5b0f0e1af201bc0f500a600dc012801f050a18ac31485f502ce00ac0ac9143038e073c3d4810717fa390c3d98bfb0c8e15a472f41678bd61ed41608e33001e081c0e782010eb20e8c22241598056066c8a140f5803e009414786290c4a189c67a86af01ea33da01bc037003e009431486250c4e1abc7b980f5a0d20e444bc40378c5218947b7402581ea18a4012828f19de189c312862b003e00dc7a58eab0056450c3d481070d963d340ac812a81eb1894314828f004a03d467a86270256007c357815919ed03d6095801f01ea17ac287812b003e17ac31280df004a003c103875907462fec2c185d702ce0bb428341678c5218943158eb117f2352415a88bc81eb04ac00f85eb003e189431383df0d5e04ac31386250c5218ac00f8025006e0a14147837b0eb20e7407a81591d6503d635786290c4e197c01582b722861ea43d8810708ae065413a82d5060603d4160820b09b6059c09b8bf906860de4391843282cf40945e3813d0e860754749878d1ae504ae012828f0c5233f47a986250c5200947b780250c5618a475a86270c4a18a400f8025006e00ac8a187a9020e065436582d512f23dca07ac9791ee100de1428eed1de20a1435781591ddd009600f82850c521894313802508be00dc77a86af1dee056477c4037804a117c00f812b006e03d42f586af1f2900de0958111004a00b422f801f0c5618a431286270c2625e416a815907d2059c12c8057005a17d42fc80370f521ec4096810708ae098c041834f039e1c342b68e6a82cf143c2838ec31f3200dc16182b70f620c7484141598bd61d0c39f850f0a0e003c103875907460e741cb8bfb0b0646dc89a86ef09f504ae0128057005a117c00f8625025603d42878f9312f21cfc00782d5000a1d6432383a304ce404408b412b8c4a007c147862909a903d60128057005a117c315862502b21dcc3db86cb1f1a04ac3d887eb022e071c1d180f501050566012802d08be18ac3128627206e41bc0958f8f1d76045c0c881eb1c1504ae8e886af1d7900de76191d11f250096147862b004a333c3128d0323a21ec43f58039006e007c0f581170bd6342208bc01f0c2604aa012c037003e0a14147862b0c4a184c0128117199a337c0f5803923a21ec43f5812b02630a3c142801f0bd6338a095c5830a46143c1188430804b1f943d48037003e18ac31286130222009401c824508620c8c2918e38804b1f941478cd303d61abc66a812b0a1e160c2c08cd9001e148c29a875908622cec1ce8024825717ac66c41178c560a3c0328037020e06546f282d512f23354067c039003e0a3c312861312f234740f591d10f621fac08884310a46160c2f58d26806f0a14147862b0c4a189c08b8037019e0d1c6828ce11a3e450c87687a9020e06546f282d512f2349208bccaf1952329c65a80650072450c3d48107032a379416a8979196d033e08b8529003e0a3c3158625199e340c19582b7019e223208bc529006e0a14147862b0c26044421887e50fda041c3b38191199a01940ca8de505aa25e466a4111803e033e24182310a150336032844e803f0a14147810d0c5618a431280850406044403f91430f52041c19b8629021a0a3c142862b010a007c0888627034e080c312807f22861ea408380cd0f621fac22f8e070a52187c1e68483019e056404080b2819b33c47748f470d9606540668f588223007c315810d010a0a1414786290c4a189c30987b502223d5c6788ee91eb637f472b82b7029209a432e81cb02ce3d7413885230ad215fa088c7b50882007c315810d010a189431385f502d204447d4812b0832384a088c10d050a1ed40b48131003e18ac147862904060214313861322860adc3d884570fd6045c04181c7019e10c4291857f0ad20a9c2948110854f37b46ec82691c31033e11880cf058104c602b80551c8d045e2fa861304e2020408b80b3090610c47568d750a5204c20b4c01f0c56043414786290406021431286271a1a34446588cc522860cac294814900871ebc3ca8168803f07ac153801f00850f36315810d010a0a3c31482030c4a01fc8a187b10fd6184c0678430808718ac0868085051e18a4101862500fe450c3d48107008602ca03fc4471ead010e142828f021a18a419b810d051e18a4142807f089a1b2c18f897905aa099c32383cd0c0d007e15381eb0c56043414786290406021414286250972007c021814f12ed007e24186130a46007c22684530f6e1b2c18f897905aa06547bd8f4713e6450a229d03720de10c48a18f56803f184c678801f066d010e14282a7051e018c3128629108216540f5862b021a080c042857f0ae2010c2298d0d20060cda229c453088e117c3578f7d0e7e3e0a229c1cf1cad1136774845f1de50f36365831f12f21cfc16a81951f050c7e18f8f58866f33c467f8cdd04de))))) (q (q (q (ReplayFast.packedGroup 6 0x47e10e8a728207040c08ec64b022f003c332410d8bd6021a081c5c701eb021c2f58fc0819f12bc367401f803e033c7c2845b1f39033e233845d1ef5007e7b08f4b08c23d5a008cf731f2a117c693400f821a003c314801122960a1c312807f019e007c303873f0d5e017618f8d0e803f043400786270c5200448a58287034e007c388802a8023033c315810d001e021400f86290c4a189c2fa80111e563d5c7d48efd0072364c3d4810701ea11547568d0d1b72464402e873f000903d600f810d001e18940088f2b0c4e3ea431580850c523d5c01c8d930f52041c77e8f7b00ca06546f2810280bb01746878f2d23221de47d84053889a3372008c0cf0c5604340078085003e18a431286270bea184c15b829108aa014c3d481070022042c07a811705aa3664082811f04c1045e15b80530f52041c09840f58bea11544bc873f05aa045c7718f010e223c0a008c6130c4e1894314810d003e003c3158085056e014c3d687c70f52041c2fa829108aa033c00886af023a04c47be8eff1e5a0b546cc883904c2079473840118c26189c3128629021a007c007862b010a0adc02987ad0f8e1e0c3d481070bea0a4422a80cf0136025c08e81311b3204d425c80b3002203d4297401183a2075c3578d571ce238547ac8033091a2fa404f801082631abc7be81951dfd04764bc873f05aa0c3408b84031dc5045e0ca8f811e3e1c447bf405380a609041938f16819f18ac086800f010a007c31486250c4e17d4067829108aa3eb47af8f051f06014c3d486af020e04747d9410385aa25e47d340f585b63cb2067c10d001e18a4143914b00ab07047af4053807204fc33a8d93056e3ea2015cf171e3e117c67440258d5e3e547898edd1ee642f46e7400f804a00ac14380cf0582040c00785f508aa007c31586290c4a189c2e9805507ce014c11381170aee261c20980f48207009406785eb0581033e0678103025b1d540434103819e17ac27540f59e3a040c79340cf805604ec5fc8139001e17d422a82870c5618a431280cf01ea04b474e8d3d1b2a192424682b900661c4a096c2b700e9040e7738ea9217a368207ac55d00e9033e09d8075056e0ae469a400f80560a1c012801f0c561894313800f019e17ac7e840cf8c4a18ac00f802500560a1c00780cf0bd63cf2067c6250c56007c012802b050e003c2f580cf1e220b5416d89791f99033e31286290c5600ac14385f508aa3c447b78f931db604c40ca400f8582003c04d80cf0eb20c5479e40cf8a0e0b0c04d8139040e0fcc2048617043e0bfc45e402b8056021a038d0f523a100ae067914b004a007c31586290c4e17ac03880f5229600dc35781030056117c7ca82ef12f1040e6768cd91a4e100c15b91d112f22f8c3d640f59e3a3ad467e81db02b201647a940718bd618948a58629049900de0aa8d28805700b422f8db51e4e3b0c6c987ab18f90096012802b006e046c6b440378056009407a828702363672012c10b0a1e17ac00f86290c4a189c0128411006d00960b785f51d5a03d40128ef908be338a012c10b0a1e1894314850b0b76059c2fa85f700e240a401281030baa09ec135811f060a049c0968c93093a14e44b0416f81ea18a40158ef1050e04b467e40f58216143c2f580f482d31d9c6c941678156029425e41559eea117c7cc4131807246f207ac10b0a1e1894313825f003e18ac314858900aa03d409880538a1e142c2dd878f00ce00948cc81f317860d24029413187ce042c02a8227022e15dc8814117803e23c433889790c760794088c5fb20a503d612f80cf803e17d46044089807210c202ac01f0821014e2a382ac806f042c287878f0a1616ec0338025023e2dac4588669171627f42bf816f036e243c7a2402b82161f82012d0fb20c612f200fc0370236014c01287b50bea417c312801f006e00ac142828f0c56189c3098cdf1c923c3474c802d083237bc0f584ab0646022412240538c4e1894315828f004a00ac00f87b50222184c029802d00aa03d474140558056184c31386250c560a3c012801f0f6a044401b8053005a015421887e5020e1ecc32380ce80ab1894012802b003e1ed42fa905f0a4614a402a81171bb9015601585290a46184c31386250c560a3c012801f0f6a044401b85f520be014c016808900aa37ac08bc1eb170902263d88457039e022202ac02d0c2622da029ccd31992347c01c8779000a01843db903720de22dc218405181661414492401f806e046c015801f004a1ed4028802d00a601548e881590f62071c3f58117039e17ac14b86af12f23a2202ac025003e18ac02a85eb052e1abc4bc8edc80ab00ac028802d004a1ed401b811b050a18ac02a8e9d1c8221cc3bc8ee080ab007c012803702360b04103800f0c5618a431286270bea141c3ac82c30746417c45e83910a49014601287b5006e046c00f828f0c5618940288cd9197617ac283820105820b0c00782070361014632f8025088204340aa880110b61ff47f087b50056007c147837b23a21ea408380510bd604c466580610e35014601591d10f621fac15b8039006e046c31586250c260b0400782310862148c2c183a105be0b0c0d24037805601440168037004a2db4142862500aa366c3da8d7f01eb21cc067c779000901560158051005a00dc0128b6d050a18ac0678d8323a21ed43d88d7b08ae) (ReplayFast.packedGroup 6 0x14c400584088153004c16882a1021a110421983830202036443a82c303962ee406c81cb01660b0c168810d088202a4104812d01fa0d741c484271bfa072472b40a981b20a84168810d020221d4219801308820e0c1968433002604342208383026a03640e580b305863cfc15082d1020221d433b80010b52095400580f108e602a483d823505521a645c383d90cae2d5c2028447089a114c6ff84611bf508d605980fd06ba0e2428184271eb1036608681010866004c22083830cee000416880d903d208d2080c2f10b8245c206cc10d01b20c1434c40d9a2d2012416c843300260434220838305a20a8423c809b016615fc22384710512050427280d91d4a04041e58407061e13fc1c48399107611dc2e5844320ad040608085c288f310cc009810d08820e0c096835d013602ca238c67700020bc48d3860e85b310cc009810d088202441c1408783120b642748a4680270434043810d00261144237c305158d004e15082d106da0b0c0e580b308de004c03691711d3e2e145eb446f8396417c56382a903dd0db60fc888b213601cc5d583fb06da3a7a229c4f31129047e08f8944836b0954756845120be06d4445444f92760c2c520444d88b6119c1128f20888f13dc2ba84459c0e11746fe444180ae4282219c255022d10762448e3b028507be0f782d28833048449143338666251a20ac12d0821104e3278116881b09d40fe900e881345c42d441558ab205542c5408784aa24b2016c02d010d0fbe1f7808686230c44043415182a2021a028c051010d006600c808687e7125c04343e787ce021a1f4d039010d0f7e3c7808687ab0f5404343d78b7e021a12bc257010d0f36302808681b7036c04343ab8c7a021a1c8c8d7010d0d561aa8086835f06bc043437da076021a1bdc54f010d09b61368086833b0674043404d809a021a1bcc37d010d0d7e861808685c30b84043432f865e021a190c321010d0d1e23c8086868716ac043433b92da021a19bc41d010d0c9e6b78086864b38c4043431f96f6021a18ed10b010d0c5689480868387070c043430d920a021a182d155010d0c0e3b48086841b083404342ffa2ba021a176d11b010d0b8e84a808685bf174404342d18bca021a167c5e3010d0b0e2b98086858315e404342b38b72021a156c751010d0aae2ea808685531d5c04342a78a0a021a152c5ed010d0a862f48086852f179c043427b8b7a021a13ac5bb010d09568b78049158d08be17190411f49060e2e9808681e7095404340e5810e174c07940af810e02cc28280af028a031c0a185bb01ca17440c180730abe10bc4968c5d20d216a417884e68307021c05980e50a0a02bc0a280cf022e04ac71882a904e9033e04385d10a0a051406381430706103425884a10bea17dc2738325019d039604380b30a0a02bc0a280c91a82048c2f082a10b8e03940438f791f061794079c3fd036102be2e380ae81c32ecc7e940af810e02bc44381231a8202cc28280e10cee03947bc828f051a3c7c04282c308060adc4e640e59362110c4d640e1815e048c1598087000202bc4438d41016614144d889ad08863de47bd80e1134228043508f7c81c3021c0578887016614146a089b1135a110c7bc85bb01c2015c25882b1093e05045da851b0ba616a2070c0870c4a02bc4d889ad0886221c6a080b30a0a16ec7a380e1026a12dc2cf901f023a4232070c087024635040598505028236bc064828d1d4e02144de809101e60a3c07080e50402051c78f822f1cc613bc70340af810e350405985050b761744057813504f60aac4d685c701e621d40c182f11b723e747bd84cf023a3e9a0c1c08701661414057818301923a9c4e6867f22aa29f213dc087016602bc2dd8505041a09d2057c087016614140a0803100ce02bc14285a308fa09ec46880970046176443b8ffa84f7021c05982850306141413d4285810e14142b985bb207612ec02b8fd284f7021c05985c70ae611ec8aa83fd0552269c4d789b508060c1c2da8075086630a448689a2815f021c05985050282019c01885bb0ba215cc01e90a3216e12b404380b30a0a455404380b308f614142b9817b028217442dd90c31a82042c8b484d30b8e0b541fe82a9015e06c482f8d53167615c435a86f5093e2f3c7aa80850f8a0ad420189d10b0a274a13ac0b301920a82138c27104ea344c2338d1884eb11ac2348fa284e33d9c67d846d1eb9099e23084651a25098e02b838281cf16a43c680e684c3395c731845d1cd9097e487819a84b31d0404342538caa090682f806d075508c60e48e128447348c7d684631f25087e8bb8057812e015a105c45b1985081e66581d119d907ce039906283d70e6c007814c839715dc043414d82561054332412b801e407a02ac2cf00a9020e1c5843280af011c0a2402d9a1200b47c182cf08da3e2c31486f3203e192c20e402d8af234242f1802d029a3d4a016c1c708d600b40958f8b1e4e003c80f86651f36194477c805723221ef422b8271010504ae0f58e0f03ce39ac2bc846b1f160a2c761812b0742106433291a31f3105362e38f8b029a31ec0a58ec31aa23e4c15d807505a21e143a641c18362003c1fe901f04a61d1a0d8c00f21b106960f780b283373cdc78e845d1e4d022e793808b1e3905be111833a82cf3da41af8d1a82ab1b544ae407f87ae01fa098c6310549)) (q (ReplayFast.packedGroup 6 0x2b4179827f050603f4057897924220a9c26e81df061e0e2408185b7084e18b42478349100e243c436920f033d06b618786d501f9068e0c1802d054e10e400580090ade03fc0d182970b51068e1538439001a17e4290856107e505e6016825282cf0aac14a829b2246413a09dc02d048104de01682c3075e0434058413185be0acc83b40c5859e0a5c005800909023e4205fc13906ad00b61678297054e00b424e80a70bfe043405f8c0111ca1144186801500120b0c057813b02f212d205fc02d021a12742ff813b057e045c058c0bf1f163d4c2358d0881173eec7c6845d1ed500b6016810d038100b608680b10116169415f813b005a0c540b3824c805b043401680af0162022c09b81a302ae04c439b81ad018a089c0ef401d803a00ba0efc2a7036b13441c441ad826e0a9c208804d15ce036c1b281bd081e0f6464441318b4a04c2062c13b021a02c415f80c50499068e062810d005a02bc058808b0276059c0b585350afd059e09d82bf01ab1adc0b340c5821a00b4057808b0b4a04ec600845120c2180400a85210f1a12d2016c08b057e04ec08680c50c020c3401640c583960b0408682bf0276148400a9061005b00b405fc29f08ba119467e40b1854e004c12a80bf0162013483d82e2817f0a9c21940b1854e004c04585a5057e04dc06a8049058e0b1406280bf03be02c410481e3036a06b41e28e95077a112c3c6834b074a097a058c0d500920a9c33b808b0a2602c426e81a304360b0405784ff061e0e24166871f0b6e23ec50b421b854e0954228804903be0b1416380130cee144c2908153048604ec15f804901621c1410d82fb006d086e02482a709ba02bc27f830f01fa0e241cc82cd0e3e16d411f88fb156d068e06a80c5054e004c04585a50276072c1618567015e42dc25a40d5854e004c04581370d3203542d282ed0412173439c41318a66151206ac13b054e3224009808b0b4a035416182c10f1a146c05781bd096903560458677054e004c34c82551912417c09d82bf0a2603540e58131075a068c1eb8395043615ec836866b066d05de221802c826304ec15f82a702ee04c453b8279034505de03a830716c22d7c22185c71e9104c605884dd092616cc40288170a561b4410d817314ea04ec15f81370162137423b85c7186e0b5c7a48c33099a124206ac0b1054e137405784ff01fa0e242d98427092a11dc40284df102e1b44296821b00ea0c1c1d8408b8b52000433b85a900020eec153810d0e76022c0628174811716a41dd83c703fa0a9c06a82cb0492043404582c10b5207f40fd802307761cec15f82e902ee406c164408b8b520eec1e381fd054e035416581fb0046043439d83c1081e0afc09d8363015e05e40988bd705920a2c124857f0372243c045436387760f04086840f0396092417d869d19090b262d480af059242d2174c2c1218d0afe15384cb200a1fc40238d8b0bee0acc24e82cf0a6216a41dd83c7057e091a164c6b7000216a215fc2cb19110a7e68d845f1ed109ce16082c3064109be730845b1ced098e1cc844309fd081627983d280fb01f4821846d0a1907c6233829e82a33b7c0a84131875202ca080ce6708b6396a027c3f100ba1abc03f402b8a3615fa009c677021a0a841688013009e42840158255086600045fe83830202047e0f285a90ace055c0ee402b80263004027801320a60bf4850810d0706047443481170ca2017415785ff158e014c39781a705b6034c3db87b920de1f1c239813105163204817802a81a7014c02e826f0d9633c2027c12d0026043402782c103ca3f3c069404f8026043408f804f04aa10cc5fe8262809f047c009810d009e0814069cc010795013e08f80b30012004c0868405009e034c1c1836b0ad6075c17440d385420b4405981f100163f3c2988408809f02cc0f8800d03de034c0278009001a1fc41c18bfd0ad62eec8b7836307ee0afa027c04f1f9e0b0c6b383670529034e6c580d3058a0e0c5fe856b04e62eea10cc1d71961047e00582d1007600fc08f843310d2045c0f78ac709ca1cd410c8bf50591047e0098c01023d0fd670881d71e51047e01d803d007e2cd40598013054204341fa82c31ace025c17e8609023e171c042911f090e315c7088f791aa63d5462980a903ae15442a681270916121423f8593127a1dac46543f58cee0004005857f22e2159a0eec1af12160fd2051c0a303ba00f40d6c3f7035a105a031c063088a119c22d8f86888b3d3c2308f64846b17841c1422b888a384209fc4611cb103667aa80850706042c6db82a904020a0c794813f03a2100c3d687a5045502a62e38d53056a01d2031cfa10aae3dfa009c01305a20a8408680a905fa08d422680d90c4a407c08e8869022e19441578ac700c61cbc39a84710c0e017402981a70e2200ac1458c2508e7080c623808488e31fc48508d8b20ea2f1206cc0d9070602cc1608fce889b08d418c801301521134033919905fa04342e38e6d1ef238446a981c9024e02cc4a3846f8396110c30444539f023e8c22e8f5c889b019c4348117051a2b1c18c873520ea23ba1e5c3cb070508d6086801301520bf41688209046a02cc0e58609080a04b4223c5c50665101608683cb88de045a16ccef308ba3ba2154cf551ef23bec8a68db6846b071c05482d1041204b40f740d9870625947e790a117ae) (q (ReplayFast.packedGroup 6 0x16e02d846b08ba340a06bc0c50a820b0c06b801f110e10fc0f880ec81af03142a082c301ae43a403f40ed9cb6073c67a40d7818a150407580d71cb607441478f1a81d739bc0e8828f1e55035e161848908b6399c0e8828f1e4503160b580d7058603ac06280ed1c3a12244ab8e0b08b63802076c46708c2380406a8e0a81d7043471340d7858605ac0e480eb018a035c73c848912ae0402075c10d1d0d035e23384611cb6035473340c5846239ba05fc0b303a2076c65280bf1bae031406b40bf8166074405f80d79bb204346ef40bf816607440ed8ca501aa02fc23386ff04490356036804102a10316230845b044a255c6ea40bf83a23752056c0ad08c2119c6fd40ad9c12116c6ff408d870232c2021c08d008602b4229846708c23d42056c043011a04347bb845d1f35010e056804100863f4c00286b70119010e04680bf0a8203141618523015a451c02081c70392075c06a84611f2e39a47929053051207740218ec081ab451c0208f311f6a39d41449053010a0774021c32b006a06440a38042818b38342308e18817f02b48a380410022043482980bf038e0104008809d002a2ee471681c91d1902fe08682cf0a46150464385c90c6e3942056c08d015a099c683846d1f0102b60868f9b021a1194695408d9f12023468c845f1ece073c0ea8e7d03c23882046cf8918d202b404680111f46116c7b38041166a3f4c07080b985a209ca046c0ad1f1202e47b3845b011a114a05cc0411fa6414c2a08e7d03923882056c08d1f461ae4002408d821a3f1a02fc49b11c901367bb8f9b08be34aa019c607005b182c23484631ea100962328461196100867c5846d1a1100760fd851b23390046010802d00220b0c1d74011802204e4010802d054e00744ab804103b210ec2fc85f5021a0b0c062897907ce1c34012808b17a207ec1964025854e010421d81390042061c05681d2803b04340088139004a00cc02680c5022e194400e8021018a004414780bf0122025c08b85ff059e0b0400082c302720acc153805f037a132408f405f822e19442fa814d01d501361538255022e009400080210586004409c82b3054e0b0402682ab03c60fdc1048d67113245c408f404d8066013401082c1015e0b0c1718262809b3e2c3588f948067009401082c3054e040c12a808d0cd641ec2fc83e70e1a00cc07c869880670084008813912ea23a2012c011027200cc08e8024806719dc0108523005a042c0b78d631b8a3da405082b9091a00cc30d87e9017100960088139009a045c146865100490046016813d00be0354076810d01ae1abc00840d7854e0354016813d01da035c08b825501ef043412640ed804200b4153813b075e310c2ff89150261035e06a81370041035602f80d50c5218bc08680c481ab017c016813d00420a9c21d800b001203fc045891522e217fc0868117018b035c02680f681170acc16790da80bf04740bc802d027a0a9c04582ef052a1fc402f86310119022e0bc802d027a0a9c4bc808d00be1fc421d910f0012059c3b7405f82de043402f405b9f0a117c68b402180b6047401082a704aa045c02d4021821a022c1538021086e016c01680c50d5e00446b68f73051e0ae424684111e82100c57d8aee818b022c1538021086e016c062824d1f263dbc09c828f1b96104441784cf0495031604582a7004210dc02d802d1f1a3dac6b2845f1a3a04e46e38287051a3c2c8e38ed68117016c01686ff16da04f202dc08b01da016c086817901ad016e076808b054e008421b810d01ae016c02fc0d51a2e3d8422f8f8480b704e408682cf052e0a9c010843701da022c016810b020609444548d631ed23e2c6e282b9091a00cc050805f01721dfc0ab85a9237e15bc062801b015a05cc73f820111d62aac02d8199046e05fc7114157805a04346b1810b0272371405080b90efe0a9c2d181571cfe08044758aab0eb63e7c0a3832c82e7006c08682a703ca2e6c0578c050711055e0f2856302ae06ba076c2a704aa04ec1538021086e0234009808b005a042c7e18d6301623e2c09c85091b8a028426782dd00be03b43c587910f0221140b986970cce1a920b9c02d01160a9c0098d63027237140508021086e3da4019810b0fcd022e1538021086e05bc0098255011a04ec358808a811b0a9c2938049011905be0b786b7020505be0b7810d009905be08680f78d623f3206bc04d1f81022e7b9845d1f29013635b86af1f8500862fb85f50306008408683e70e9a0ed4026827b030101360168183004204343a683b5054e0f9c00783bf1b0a1a64026867104b2035c17185f711e218cc0e580c5015e10e428181df011501362fa82a71d5a115426c4021821a0a5c4bc802101ee0a9c1f3801507fa060c2fc802d027a2e941e183b9078e05bc2b08520804325e401083110bea0ab42fb857b04f63a448a285f90b8e01340e581ab0e190136057857f02f6261c2b683a509e90086217810d03460474058811d12f210bc086804d07e6068c16a85f50bf200b409c819f038e072c0f681e903ca1c341a785c7004205cc31881031ed2358c711819b1b8a100c246822c80430474153909d04ae3cdc0818403004105ce0e3810b069205cc17d82e505f239ea0cfc13912f2043402683f3052e00b407f83fd2422060c2fb82a7015e15fc05d89870ac216a45dc84750902) (ReplayFast.packedGroup 6 0x15fa015c51f005506ae16188d883533eb47c9845b1edd068e00882728343322489a91930375067e008822e830f16dc2d9899a830b110c1994125839604c4092407f9f363ee42318d2a804b00940e4807e83033e0c7c584671ea5037e09f81c9015901fe06f807e82ff33f42368f688053254c014417d9eea3e6422d8fb682f332bc0b9c45b195905be0b3814f03b905ae44381d10089053673b84671cfd04fe130814d027e395205fc0b303ae02fa0b3c1d7015901fe03f8cc281bf037c732846d1cc5055e020877082a7082484d83fb178904de09b8e57062e331209bc13708c611a472a415184de39aa0a6c46708b639920a3cdfd1962117c703413f827e098209ec3d9051a0a3c3bb8013082102362108a5b0daa298203fccc708c23312012c08d004a38242318e1080b7016c03f4025811a00942368e06808f011c21e85f91d2a40140a1806f048e060c8ce40ad815a08aa09dcc01070504de1058cc0825f06244ac41298b8e346a092d0e9130a09c206fc46308ca39b2068c175004d008606f802101a2118c68d40df9f4a3e0c2328d1481a311840104045808a08ea067cf5308c23da205cc2c30bc1012e00880b8808b037c22d84671e4100b600881cb00961074160821f008a03441f081170136033c0168711034e0c1475141218d72007a081c011071d03b600880570879037e78c84611e2901160688011009607ac007809b035206840478145028601144c5404b81a20b0400880df00ae3f4c02582c10022015c7e98fe7029607a41a4800481bf034404d81cb00220e0c03c829881a30b0400880d1018607b40e583a1046a0b04068811704aa0012068c01103da051406481cb01a2362c11a8011022e0c1427c40d183da012a067c0cf08b611a467340cf99ca118c78a404b8d72009a002c0050022012c27381430c2a0e0c0a580cf052a0a6c068857e819f004406740d180220e6c89f40cf8286030c30a80ce80970014008811d022e193c10f804e800b004402580d101be03b4147812b022e3cac00291a3096503b600880ec81bf0344025801101be03b600f853709cd037e025828f0256047408b800523461acc2d787111f91034600882b1045e004415884e7008210f42fb85f5228e012c355812d060a484406886bb01be3ea2068c2b1228e3ef4480817d0806084c0688f3480971adc02540df920205f404d8213015d012e35c801100960ac42738041087a17dc2fa914701be08bc355812d060a4844480817d0806084c79480d183da02ba025c6b900961a74068809b00221adc27380af01da00441448085056e14dc7aa810b05060aa48e881350f5a354c0cb80f78f06000a076c3f5007a03da068c011051e04ac08e80d10d721abc79687111f5d012e181804901da072c081828f050e04ac08e811723460c9c1db83b502f60dc448786af009637da081c6b70d720044273830301da072c04b80af1eaa03dc1448283074a021477d834f23a21ea40838eb704ee3de430a8db681ef3ca41fa81d1222a39b2076c09b0afd037e00886b91f4101fe10c8ce880b707540ed8df280970f241e840278142009c02d807f01ee2ffc13a9177008e2bdc152805b0142009c03f80f722ee011c02580ed01be03bc08184631a9e049408cc4e9128d040e7bd8d551c260754090894708de248a07bc0ed0142009c02d807f01be040c23180f702320b4407a83728233016c013822281ef040c07b805b01da118c16186090886009c03f80a10f26384c16081d51261040e07b80ed0142009c02d807f1ef61e4c1608e0b025e075420d40f78142009c02d807f01be03bc13940ed8142009c02d807f01be03b40778273043d03d6023892922ee13c48ce40ef85a2087c0a280570a62467449440ed804e016c03f80a11a06343407687851a3a13044a340ed81da348c013805b014201fc06f82d10252011c18d40ed80b60bf468640a180b6009c0508d031a1a118468b40a1814211b42318f8481433e742328f7a80b7009c00880a101da016c28580ef002212a407a80f708ca10646af40f58396182407a80f78b8e3e1207ac4650886357c090894680530a5c16789650096150424c8e510b5217e4014815303961482077c297059e037c0e381d501de25942a08499005216a2077ce1d08ca382a076c02701ee18a406f82cf052e03b40e381cb05820d5424c811701de16a2076c793021a028407680111c4e048487040ed898e04346b540a1821a348a014c04b216d009e013841300520434691846b01e900a62098027053a0a8a013c0ed0b8e028409b813b22963c1c06f813118021de473c800506b201843db87bb20de449c014854b05be157c16191e3233a052c70e8d5f1da242fc01386130bea091482f832311b900a63bc800522963c1c6008e7900c21ef422b80df01163e740818bab0a82370470e8119005104ee3bd81378b8e104c7b040ed8b8e04dc7b090e90f6a03b209cc0110a1504de473826d0012417c2fa82c3086d03b60e580ed0165044e41e81908143171c67a8d170c52193c050818508750286327862901be43a4834914b1d5a002466f8c9f087a0f3424c84a11a1a324408987850142063468e4103a0c2040c228413183960b041869061020717d42f8410181660b040e58e9681170a5c1678499011616a42af906108a20054765405b80b63d8467a84651e95)))) (q (q (ReplayFast.packedGroup 6 0xb4167800b1cd611742328e611996451c02084a71ca212940ab8e8b07be07bc31b808d073a0d12005c02d015239dc0088bf3011614dc0368c6d110e3a24005831500be028a05ac0a9027239da054c0a91cc202d406c8e6b08c6332c8a38e8b051e04ac72987111d19036605a80a90ef6398205ac0a91cc239fc2368461199639ac8a3842d1d161c3c74640a98152109426e814d0dfe0542054c4691995022e6658bf308d63984054808b096a0402054c02d005211ac73040a38d5a3a1a034c041178500fe34f82e303dd0036016857f007e012c00680090a62015c0348001073e171c0328f9c80d300fc032802d015e003413181c480cf0e1402481b480cb00b41ad80ae807f00b40f7400d805a00440f7400980760024008802d03de00fc00483f700ca078c08680110019019616783f721360434008826b0d7e0da40e1403f80760024016801103de45a4004810d0022180c058403b80120434208839d072e00b414b857f00220c9417f803b037615242558669016100ee36182fe802b381422e8e22801b0eac2854009800606cc0168383001a13a40998931001219a406f8167037a180c022840718290026001800d09d200b409989310c120e0c0048069002a04bc09f400d8366000c168802d0afe0e0c01f801f000200345cb803b05e201a400a878d00cd003601680030c1201941c19113001a00240348015027e028c0168009002a12ac0f78123073a05aa051c003005a019e06f818e801b000c01683830cd2027400681af01be248a032c02d0706019c5cb81590b8e049c7bc8443128d00fe001802d070619dc032806716d62e5c01f854701520212032c6770366000c304802d07060364032811b09ce071435b84430892028c25c873f12622e5c02180690aa604fa051c02d070602cc4a285df172e01ac0348efb027e0624890406582ee11746db400383660e0c0018013003e028c0228289016a021403280d98d6e3d5205ac1b30006004c09040a3805a02bc1c18097026101960d980030026007c1c1802d0afe0b4403281350d72071422e80af047a0adc15480d9050604fc05183f480cb007c1c181e7012202d40a0861b005a02bc04b82b30a46117422d819700e21ad4042866f05121e3408f84f680070e0c04881b305a200b42bf852309060264092828902de0794001845b0c4601c401c8431003e1fb40e5876701c60562001c383024a0a240b781e5012202640d982d1005a15fc001846100ca1edc83786191a8a072c35b801e80cb05bc0018383024a0a0c23082d900ca00b404b81b30afe0acc89d81951bca369416a8f59026a026c25c80e903ee083c2c3400387060494144816f03ca0a0c01680af012e024408581b305a215fc77586490326057401a80df03ba000c3d187b7032a1ecc16a8da70b3a07fc180822880070264241810b0f0241bc8a1801f0396351c15a800283270e0c0928f55051205bc0f28091013206cc168802d0afe02b40c980a30f1a018c09f862103d21edc8378e3f1a8e128c09041e982de0e0c09282831dd6019401680af036637940308f630e7e010a0f2c08508b61184757416f87060494144816f1d5617f475c416f870600b42bf81b305a2024404c81e9039605bc241810b056a079407bc0f70f5907a600f81e78d7207120f2c0e30c323d22092c02d015e0e0c04b804502d604920e5c2b310f6128c8d341c58d6e3de20acc15902dd05c60168170836700b419041779b6236bc2338da282e3243c1d2804482df352c6a684671a8505666a9845d1a8905560d1857e819b3adc8ad80cc8277044c75b413183a204960b7813e8207116c26084c31b5503fe0b2899c81d3077471a409b83660df204cc1fb01fe21ec074405d970a19a202cc14708d2118c6fd40539b6e369422e8dae805b00b4156805280670ab40f0402d805a0b040e580590066017408e812b22ee220c0e2405d805a0b0409281e702b200ce0168053021a04940f382c100ba04ac20981710066138c38881a680bb00b4029810d024a04ea02cc053021a0b4401681e7024a0b040e58ad707f206c4081809a80a700b40f38125058207840ac81e100a604940584053980200b602c81170ca2104c007812b023a07ac09282c103c203948b482ad021a3a8c04c802d01da04dc0198053034e01741ac82db161a1b545884099824a0b040e581df0c12041419984e908863dfc6d78cff022a055202cc059002204948b4809880b3171c02c802d22d2026a02cc1cb00b21de42f089f1013501660e580590c123de416081311f46154c73681e503ce0e0c0acc14b053504c602c82c10396049404d838315ae052c478916903ce023a02ccf790582071c08581251a160e0c0a280590296362c0428159004d04960f280928137077c160858b039618242e3833303d213a44438079175604c460081251cda342c77d836f1eaa10ac4394099821a077c0e5860906660de40bb4093813645a40c281cb0582043416882a10c12221c0f681170132024c3008c5d03e2418c8698b9483e3026c0e58887030a04348b481df0c1207b4143811d05ee0ccc2748d99089d07b60ef81e9888e13a419941858136072c44391690396077c30481850b8e3e2c0f0c12b023a0cda0efc3a3082907562d687a683a709d41af41bd94ea08744a3401585562dac04e8209002a06ba0ddc51d0a32) (ReplayFast.packedGroup 6 0x2bc09f81d1008a037c00182c302f60e7419e8063003a484418281ac803b012c006801100060e0c010802d015e037c04b82c3216e15c439f8bb900360244273801922d2234200cc2a10096004c25186ce802f138c0ed81d103ae04dc56e8caf02e6051a006c00d002e0044220400d802e1fc41948965007a00b400c82c3004a0a5414d801d00f21f5c19d8199074a31440064025803214c416182b3002e00f4025802100820354048812d0876228c00685f70b522454113401d802e0ca41f780d08033005c00880c2802f012c016801100ae005c00c85a5005603845c680c106590066025801100ae103401680190afe310401e804b0022005c8a38b03003203b41bd802d015e17dc2fa80050b6201940d685c71f4100660258b03007a0044273804b081a005c196801d05862c0c028803d003248440ce800c803300440a0804b063e00b42ce8019025a1cfc0578043004a2a5c37e8a66804b0094221802f060229e2012c01109d23de435b8f7a802f00b40578011028a012c028803d00ae00b40268017233a011c85b8024809b00440a1802d12a6013404c404b805a0b7c025857e80a3004405c801106fe03b2026c06f17ad00f6008821f002200f402b8928807b012c01e83c1036100f60258531081a045c01e801101ea078408e812b002203bc0a0809111060394084403d9606095201bc08d006e07247018e1708ce387a01bce7b1cba119c73940318022023403140298c9219147814021805a055400a856d00620084014845b084a00440c0828d1d860b0c7cd845b084a00440c08015005a045c147811d0c72194402880971f2a3be485182db06a609940b68e0e8053008400a8031005200dc0674029806e0084359811d1ee500860088021006e3d7a010c011002a00c47c1845d1f4a00a40088015006200840168483034602cc04b81d72146386a018c02d0ad60552014c28f1e6500860088f8308ba3e9414680850c46109401680211aba04d41398dbf050e15fc78282df229a42f418f82af10d206a2010c10b056a03dc71f40158042024c010803103c200542e3800b0052222c5b582ab02a500a65a98dc50402046c492401583c200c401480210016071c01e80150a6e072471186b11c5100560e480151c1d00f601e8c6d00990146793845b1e39013600482c300b900c601680110042013419782730afe04d4142805100623a7c13d8413033e2b1c22a404d80a200b4008802904e6222c2bf82df063e02cc209804d002200b4139857f06be09ec2088b7921a2023410a405580220502028c02d02aa0b7c00882c3005a00a4005835f065e0c7c2cb859b04f602cc0e481d10ae204ac056819b18ea163c1ce817d22d206b2026c389040a03f2014c021005200de01b82df05860c7c46c4037805a0552014c021030a00dc01080290082427c04e8b6b00d60134147805500a225940e991c280ab00840209165013901460288ec31c1e3be46da8f9900aa3e2a028c05108c236fc70d8f051f6e021402ac113227501467e28dc51e123b5471181910c923a3a026c021008202740358037009a0b0c1588292809b01340108041013a01ac5b5909f006e00a40058007228e15fc304852300a22d240c5818900aa35dc7078df1088611241754055839a3c9c7a2813b1dcd01463068e1b04723eda026c965005209d41af88de806f00840a582890a8200dc010828d213e00a48a3804d0e2a3cca026c00b0c1a13d42308e0f039a3c9a01bc185004100a601081d90082002c0169147059e427c01483df02ae00dc0d580b312521fc421c8609001a03140c49015069900de0108041005a0274035802916d6427c00584a9006e00fc5de8be517aa07240878922807f126414b82cf005a12941a085a8806f0b3c0168029006e0f9c7284037989e2f9460e8c87029207243ea4021805a008403685f5006e00a426584b50b8e0784016801100aa346a01bc021052e0b3c008802d001600dc01f865f01620db40288bab188607cc18a403f804200b40368297059e00440f080b10caa0db401f8fc2806f01b42fa86010c72002c25a807d00f6104c0958651009a073c1038d0919c646cc2a9835900c200dc3dd86c10e0101f625a806d0bea1804005865f039e02c41038659236601f4695406d80420b3c016800b022e01b40588ead0412014425a845120be0b0c5c2407b839e346a028c5c71a36371408a820100a101b60108117002200b401484b5016612a409480558b8e10646b1402180aa197c010806d00f634542338cfd0cbe0084016807f0afe15a4695905f22ca01f203dc46b08da3d7c3bc8fb90e1e01ec7db407f85861142036c0550cbe008432c807f08d611b47af8c611f7201b4810407f8cbe008432c8d15173e34ac2338cfd00da01f63878d2880db17d4300802d0a7e468c375857f086e09ec1f4849f1d3d015600580551a2a346c0368055022e346a036c6510c96193c3268ce31a4e342403f83590982154c0664055801601b47d280550f26386c3bd8f8302563ee4379865122563c12036c06d00fa0156209805480fb00b46a08793096901b6234802d02fe01b4059896500f901b6234817f0042002c1bc8c6b00420b7c16185690abe46740a58fc706c2358c76a914b01423c2430e82bb04d1017e0ef81228017002c73f80a91cee0b3c0e0400b815239dc05a801117e6)) (q (ReplayFast.packedGroup 6 0x4e00089410002004c49f800100320c1c03a83011276001c07c401380260066390801a80270004003802d0166084c49b8183000200643048013000e00b40598027128a061c00d830700ea008c1c686d5057a197c18083cf07b600947df86f51276107c37d80f3120e469418c83511831009e000801905861822009c001000e251434080750cee004c0008007128a19f44a74013855a004a012c001127900661808018804700044a4401b805a006a00cc001000e00b40598213004a0c1c03a86fd071a251401186b10e36006442a40258002001c01680b303161bf41f2838d128a19ec33c86b70e36214c3e6881107660cd42ad8233062619242f9819480333f849078001003224da011c007005a02cc37e838d0046171c1f186bc8047000408c40098586002200dc0010036001c20081a480370004183807500330ffc1a1894e800f000400d80070802008c00c800b004200944a740198002001c0118401037a006c1ff8018804b001c1e78023071a1b54351886b0ed6032a011c001005a248a010c2ad003f2d04006401183060b0c0fc80770066002421a801101c20fba00dc001005a001c20081ee80330b0c00d894a800f000400380191281006e0c185c70362096c22184e9001231142528f788033060c192870905c204b41f68275041a11440d88b7300120eec01f4007803204b400d8007064a04b400ec56d0029006e19281df04ea07e418e820d08b215b406d803f01ca00ea00cc0011281003e1c3800e802f0ff405e401384f6480a008c02d0f85003e04a83a71f7d0036016857e801700044a4821d14ed001e00081df037e017c4a5842300150016000810480071a7470b4001800600841508091012e000402580110bc224b42af8c5d0b52001419680ab005d001600880030042000449685ff0bc2024421782a1085a012c00d80bb000a032419f80f307a900160088001125a17fc00285f5060a1a52002c00301220004217801120d2139a001c001001a00b400881450286029403980030bc23004496914b0586157c30085f5052a0a640af8023000a05ec12e86f1009200dc057400586620ce40ad4003800200445b681428003000c019800d0006047408b800104aa0044002828f009d00160018117000209542ff802d015e00340258011000a104464182a1000e025c09e801300aa24542d4811f005605d400780d7177202fa009c00100060014003813d012e10441508c830022045c12a8651023a00b4057800d0096042c09a817503ea003c04f80a703a2047c6bf8e491cde0634740400f9e563c6c22d8f22800f00b4057800d0022004c0a240058006045c00082550bfe0474095800f005a02bc02581b111060fac0da8027051a17bc0028003022e000412a8027005a02bc008835d034203aa002c003022e000412a802d015e004403a835d05cd0006001811d02560034008800101ca220c04d4001800a005c06380c1000609d424181170ca204ac006804b005a004400c80010522024409a832d18ba00ac2d484a3003a053c2b8857f000e148c2a1801f08b6188c01c808900e23e3c3f681691e45007e00b8003022e19440008291026a04ac025802d01820cb4015800d000a0064063809118ba09d42d484a3003a053c2b883750192007c35c8f4a803f012c1048003022e194408e82f7025600b4057800d0022040c13181d5152e0d1c72d8e5f0dfa021c0b0401d803a116c35c8e00803b1ae4705400180320014001800d00220a3c000805902f10006006801900060a3c1f880c704ea012c0168677094600043c689548033000c08e8005002e031c13a81170ca21804007800d009600b400880850032023c10180d3028e46cc3db81a720de18848a182450002009c19184a301cd006600b8011010a000c0608005018e09d424181170ca20034025802d012204d41968c5d005616a42518019029e381c6fe8ded1c2642f46ba4019801a00441108003023a04ac01680af009615c42bf852301d61abc0388f58800b031c06082750006045c08e802d015e012c0028019051e02441968c5d005616a425181d70b5d006600280c704ea000c08b802d015e003402580110286072409b806f18ba21ec01585a909460fc200bc003005a02bc0068011051a0a2c009c017028500160ae8003005a02bc0088005051a0a2c02d4005802202140648003022e003403a82b7000a3d5c01984f8800b00040088085006a05742418003022e194408e800d0096188c002808919a21f943f681070ece034c122828f01220c8c7978f2b0396468a002c0350006045c328811d005a02bc00680110a4605942bf82450f52041c0698021012204d400c8d991ef6065477e4003805a02bc00680110216000c1c182c30042025c150801d0ada428c0b380ad008a0a241418025000a0c8c1c9803110ee03f42e381630026120c27f84e91ef202147aa8efb005210a400f824502b21ea409a81070f66014a00fc0e3056a03da009c00d0022000c00e8383012e0084150802d015e0b0c8518167008a00141c9803110ee00940098067003d00c604b804b005a004400d81fd1736047c078802f814e0502002c025001a004400182c3003a0e0c04b85630042012c0b88005037210340094025801a00441c1802d015e000c161801d012e428c0b3804500960d1c1ce869d00610076008800d005a) (q (ReplayFast.packedGroup 4 0xe01680350b8e001462a800700020024059827d1d8a004c1c8801701f6102c1e8817b0005001e0048001005a00e2002c001004600b4095811d01ca220c4e18005000d0026000801c800f009c4db40018b8e00cc0038001025a078468d4001838e00240038001058600ec09680148003001c8a280230012001c00091c51425000601181c70002002450f8323071603fc36c869d1bf20a3c2e38e1e8013001c18e81c7064a15b4004800c800f002c1ff8007038e00cc01b800f0012171c01a8d0b021a346a004c3ff006e00f4444800922620ddc441400f8586001e003800b838e00a2003c0190036001c015800f00160fdc0f183dd03f220fc0178030800f29dc0108a7d0daa16d40db85c70106298c529838707ba0af41248677174e001a007c02114ee29f453186fd0316003a005c0210036002c529828114f900860e380210051006600c80748047008c012802d134e00760968325003a017a003c013000d0006000805c807b0004034403b8002044201cc00105a500de0c181b0800f093c00340358a02001a019c081000d00c60c182f4805f00045e2402b80021822014d103000d009e06e8006804b08440034023842e001a00dc21d000d0066184800680270c2c003c007002600648e280010026451409681df016d006615981390419) (ReplayFast.packedGroup 1 0xb400180010165000e0038005000600440064003800e000c0868b40800b00b4003800101f6001c001810d003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36000 : (runProg 6 (evenMask 217) (s36000,get4 s36000 0) p36000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h64 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z729 16),(R (R Z5013 u100 100) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1606,Z6371,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z7252,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z3992,Z159,Z159⟩,⟨(R u84 Z1019 84),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1920 u103 103),(R Z6698 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2750 56),Z7388,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4384 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5492,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2049 56),Z6850,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3025 u63 63),Z7609,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z511 u78 78),Z4838,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1417 60),Z5954,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z7064,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,⟨Z3373,Z7774,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z796 16),(R (R Z5067 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z7281,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4124 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1957,Z6745,Z1957,Z1957⟩,⟨(R u56 Z2797 56),Z7513,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4632 u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1304,(R Z5545 u100 100),Z1304,Z1304⟩,⟨Z2133,Z6876,Z2133,Z2133⟩,⟨Z3158,Z7699,Z3158,Z3158⟩⟩,⟨⟨Z541,(R (R Z4907 u14 14) u78 78),Z541,Z541⟩,⟨(R u84 Z1453 84),Z6030,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2321 109),(R Z7127 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3469,Z7805,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),(R (R Z5104 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,(R Z6567 u64 64),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z7319 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,(R (R (R Z4151 u14 14) u78 78) u100 100),Z277,Z277⟩,⟨Z1138,(R Z5250 u103 103),Z1138,Z1138⟩,⟨Z1983,Z6769,Z1983,Z1983⟩,⟨(R u49 Z2895 49),Z7537,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4757 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1353,Z5601,Z1353,Z1353⟩,⟨(R u108 Z2177 108),Z6986,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3244 127),(R Z7729 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z562,Z4928,Z562,Z562⟩,⟨(R u93 Z1491 93),Z6114,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z7158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3542,(R Z7836 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z953,(R (R Z5125 u14 14) u78 78),Z953,Z953⟩,⟨Z1824,(R Z6626 u64 64),Z1824,Z1824⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7361 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z315,(R (R Z4182 u14 14) u78 78),Z315,Z315⟩,⟨Z1167,Z5434,Z1167,Z1167⟩,⟨Z2032,Z6815,Z2032,Z2032⟩,⟨Z2982,(R Z7566 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z473,Z4801,Z473,Z473⟩,⟨Z1385,Z5719,Z1385,Z1385⟩,⟨(R u108 Z2218 108),Z7025,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z595 108),Z4977,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1535 93),Z6214,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7202,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z772 u80 80),(R Z5030 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6390,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z7259,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4020 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1940,Z6713,Z1940,Z1940⟩,⟨Z2770,(R Z7394 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z352 u103 103),(R Z4438 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5522 u100 100),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6855 u64 64),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u127 Z3043 127),(R Z7622 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z519,(R Z4851 u103 103),Z519,Z519⟩,⟨(R u60 Z1426 60),Z5974,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z7086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,Z7785,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 (R Z801 u14 14) 16),(R (R Z5089 u14 14) u78 78),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1726,Z6518,Z1726,Z1726⟩,⟨(R u113 Z2551 113),(R Z7289 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4134 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5210,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,Z6751,Z1963,Z1963⟩,⟨(R u127 Z2831 127),(R Z7521 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z368 16),Z4738,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1323,Z5553,Z1323,Z1323⟩,⟨Z2156,(R Z6882 u64 64),Z2156,Z2156⟩,⟨(R Z3181 u64 64),Z7706,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4911 u14 14) u78 78) u100 100),Z546,Z546⟩,⟨(R u29 Z1469 29),Z6050,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7132,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3488,Z7809,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z920 84),(R (R Z5108 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1773,Z6586,Z1773,Z1773⟩,⟨(R u49 Z2591 49),Z7327,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,(R (R (R Z4158 u14 14) u78 78) u103 103),Z289,Z289⟩,⟨(R Z1142 u88 88),(R Z5271 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1990,Z6774,Z1990,Z1990⟩,⟨(R u113 Z2933 113),Z7542,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4761 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5623,Z1357,Z1357⟩,⟨Z2187,Z6996,Z2187,Z2187⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7735,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u16 Z566 16),Z4935,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6134,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2386 45),Z7165,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3564,Z7843,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u20 20),(R (R Z5131 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,Z6666,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z7368,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,Z4196,Z321,Z321⟩,⟨Z1190,Z5443,Z1190,Z1190⟩,⟨(R u56 Z2036 56),Z6831,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2992,Z7589,Z2992,Z2992⟩⟩,⟨⟨(R Z484 u14 14),(R Z4805 u103 103),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1396,(R (R Z5753 u100 100) u103 103),Z1396,Z1396⟩,⟨(R u108 Z2223 108),Z7029,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3331,(R Z7758 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z606 108),Z4982,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1565 29),Z6258,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2473 108),Z7209,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z782 16),(R (R Z5059 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6418,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z7266,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4051 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5160 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1946,Z6726,Z1946,Z1946⟩,⟨Z2780,Z7491,Z2780,Z2780⟩⟩,⟨⟨(R u24 Z356 24),(R Z4556 u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),Z5530,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6860,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u60 Z3056 60),(R Z7626 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z528,(R (R Z4860 u100 100) u103 103),Z528,Z528⟩,⟨Z1440,Z5994,Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z7092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,Z7789,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5093 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6538,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z7309,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R (R Z4140 u14 14) u78 78),Z247,Z247⟩,⟨(R u24 Z1096 24),(R Z5227 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1969,Z6756,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7526,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4743 u103 103),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1335,Z5566,Z1335,Z1335⟩,⟨(R u108 Z2164 108),Z6909,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3197,Z7710,Z3197,Z3197⟩⟩,⟨⟨Z554,(R (R Z4915 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1478 29),Z6070,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2332 45),Z7139,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3495,Z7813,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3855,Z88,Z88⟩,⟨(R u84 Z924 84),(R (R Z5115 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6599 u64 64),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),Z7350,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,(R (R Z4163 u14 14) u78 78),Z296,Z296⟩,⟨Z1146,Z5296,Z1146,Z1146⟩,⟨Z1998,Z6798,Z1998,Z1998⟩,⟨Z2946,Z7552,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨Z2206,(R Z7008 u64 64),Z2206,Z2206⟩,⟨(R u127 Z3293 127),Z7739,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4959,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),Z6154,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z7174,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3578,(R Z7847 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1840 u44 44),Z6678,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2720 113),Z7373,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4316,Z328,Z328⟩,⟨Z1194,Z5458,Z1194,Z1194⟩,⟨Z2041,Z6840,Z2041,Z2041⟩,⟨(R Z2996 u124 124),(R Z7596 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z500,Z4815,Z500,Z500⟩,⟨Z1408,Z5796,Z1408,Z1408⟩,⟨Z2241,Z7039,Z2241,Z2241⟩,⟨Z3351,Z7763,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4991,Z618,Z618⟩,⟨(R u93 Z1582 93),Z6278,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z7226 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z786 16),(R (R (R Z5063 u14 14) u78 78) u100 100),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7270,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4084 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z5167 u14 14) u78 78) u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1951,Z6735,Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z7496,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z360,(R Z4584 u100 100),Z360,Z360⟩,⟨(R u93 Z1287 93),Z5535,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6872,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7691,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4881 u103 103),Z536,Z536⟩,⟨Z1445,Z6014,Z1445,Z1445⟩,⟨(R u109 Z2315 109),Z7099,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R Z7795 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5097 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u100 100),Z6550,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,Z7314,Z2575,Z2575⟩⟩,⟨⟨Z270,(R (R Z4146 u14 14) u78 78),Z270,Z270⟩,⟨(R u24 Z1111 24),(R Z5239 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1973,(R Z6763 u64 64),Z1973,Z1973⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7533,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z386,(R (R Z4753 u14 14) u78 78),Z386,Z386⟩,⟨Z1347,Z5579,Z1347,Z1347⟩,⟨Z2171,Z6951,Z2171,Z2171⟩,⟨(R Z3207 u125 125),Z7723,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z558,Z4924,Z558,Z558⟩,⟨(R u93 Z1486 93),Z6090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7147,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3501,(R Z7817 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z928,(R (R (R Z5119 u14 14) u78 78) u103 103),Z928,Z928⟩,⟨(R Z1817 u103 103),Z6610,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z7356,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R (R Z4168 u14 14) u78 78),Z300,Z300⟩,⟨(R u24 Z1154 24),Z5419,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2002,(R Z6805 u64 64),Z2002,Z2002⟩,⟨(R u60 Z2962 60),Z7559,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4776 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z5664 u100 100) u103 103),Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z7013,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7744,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z579,(R Z4969 u100 100),Z579,Z579⟩,⟨(R u93 Z1528 93),Z6194,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z7180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3979 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R (R Z5142 u14 14) u78 78),Z980,Z980⟩,⟨(R u45 Z1886 45),Z6683,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2737 56),Z7383,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z334,(R Z4340 u103 103),Z334,Z334⟩,⟨(R Z1198 u88 88),Z5475,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2045,Z6845,Z2045,Z2045⟩,⟨(R u60 Z3003 60),(R Z7604 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4828 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,Z5845,Z1412,Z1412⟩,⟨(R u108 Z2281 108),Z7054,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3357,Z7770,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5004 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6362,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2508 113),Z7245,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z750,(R Z5021 u103 103),Z750,Z750⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6378,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2513 113),Z7254,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3994,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1023 84),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1924,Z6702,Z1924,Z1924⟩,⟨Z2754,Z7389,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u103 103),(R Z4390 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5497,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 Z2050 56),Z6851,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u127 Z3037 127),Z7610,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z512,(R Z4839 u100 100),Z512,Z512⟩,⟨Z1419,Z5958,Z1419,Z1419⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z7082,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,⟨Z3375,(R Z7775 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u16 Z797 16),(R (R Z5068 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6502,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7282 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,(R (R Z4130 u14 14) u78 78),Z218,Z218⟩,⟨(R u93 Z1070 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z6747 u64 64),Z1960,Z1960⟩,⟨Z2803,Z7514,Z2803,Z2803⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4733 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1307,(R Z5549 u100 100),Z1307,Z1307⟩,⟨Z2136,(R Z6877 u64 64),Z2136,Z2136⟩,⟨Z3175,Z7700,Z3175,Z3175⟩⟩,⟨⟨Z543,(R (R Z4908 u14 14) u78 78),Z543,Z543⟩,⟨(R u84 Z1456 84),Z6034,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),Z7128,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3470,Z7806,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),(R (R (R Z5105 u14 14) u78 78) u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,Z6570,Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z7322,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,(R (R (R Z4152 u14 14) u78 78) u100 100),Z283,Z283⟩,⟨Z1139,Z5256,Z1139,Z1139⟩,⟨Z1984,Z6770,Z1984,Z1984⟩,⟨(R u113 Z2921 113),(R Z7538 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4758 u14 14) u78 78) u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1354,Z5603,Z1354,Z1354⟩,⟨(R u108 Z2178 108),Z6992,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3245 127),Z7730,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z563,(R Z4929 u103 103),Z563,Z563⟩,⟨(R u93 Z1493 93),Z6118,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z7160,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3545,(R Z7839 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z957 u20 20),(R (R Z5127 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1825,Z6654,Z1825,Z1825⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7362,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z316,(R (R Z4183 u14 14) u78 78),Z316,Z316⟩,⟨Z1174,Z5436,Z1174,Z1174⟩,⟨(R u56 Z2033 56),(R Z6817 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2989,Z7580,Z2989,Z2989⟩⟩,⟨⟨Z474,Z4802,Z474,Z474⟩,⟨Z1389,(R Z5725 u103 103),Z1389,Z1389⟩,⟨(R u108 Z2219 108),(R Z7026 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z7755,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4979,Z599,Z599⟩,⟨(R Z1552 u78 78),Z6218,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 Z2466 108),Z7205,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u80 80),(R Z5031 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z6406,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z7260,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4030,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1030 84),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1942,Z6720,Z1942,Z1942⟩,⟨Z2777,(R Z7396 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z353,Z4507,Z353,Z353⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5524 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6857,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3044 127),Z7623,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z522,Z4852,Z522,Z522⟩,⟨(R u60 Z1429 60),Z5978,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z7087,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3384,(R Z7786 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z802 16),(R (R Z5090 u14 14) u78 78),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1727,Z6526,Z1727,Z1727⟩,⟨(R u113 Z2552 113),(R Z7291 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4136 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5213,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6753,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z7522,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4739,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R Z5559 u103 103),Z1327,Z1327⟩,⟨(R Z2157 u44 44),(R Z6883 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3182 u64 64),Z7707,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4912 u14 14) u78 78),Z548,Z548⟩,⟨(R u29 Z1471 29),Z6058,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,Z7133,Z2329,Z2329⟩,⟨Z3489,Z7810,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),(R (R Z5109 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,Z6590,Z1788,Z1788⟩,⟨(R u113 Z2602 113),Z7328,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,(R (R (R Z4159 u14 14) u78 78) u103 103),Z292,Z292⟩,⟨(R Z1143 u88 88),(R Z5277 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1994,(R Z6778 u64 64),Z1994,Z1994⟩,⟨(R u113 Z2934 113),Z7543,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4762 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R Z5627 u103 103),Z1358,Z1358⟩,⟨Z2189,Z7001,Z2189,Z2189⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7736,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z567,Z4952,Z567,Z567⟩,⟨Z1500,Z6138,Z1500,Z1500⟩,⟨(R u45 Z2393 45),(R Z7166 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7844,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),(R (R Z5132 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R Z6670 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z7369 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z322,Z4217,Z322,Z322⟩,⟨Z1191,Z5445,Z1191,Z1191⟩,⟨Z2037,Z6833,Z2037,Z2037⟩,⟨(R Z2993 u124 124),Z7591,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z488,Z4806,Z488,Z488⟩,⟨Z1402,(R (R Z5762 u100 100) u103 103),Z1402,Z1402⟩,⟨(R u108 Z2224 108),(R Z7030 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,Z7759,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z607 108),(R Z4983 u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1567 29),Z6262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 Z2478 108),Z7210,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z783 16),(R (R Z5060 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6426,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z7267,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4052 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5163 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1947,(R Z6730 u64 64),Z1947,Z1947⟩,⟨(R Z2781 u120 120),Z7492,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4558 u100 100) u103 103),Z357,Z357⟩,⟨(R u29 Z1267 29),(R Z5532 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z6861,Z2083,Z2083⟩,⟨(R u60 Z3061 60),(R Z7629 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z531,(R Z4868 u103 103),Z531,Z531⟩,⟨(R u84 Z1441 84),Z5998,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),Z7093,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3413,(R Z7790 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6545,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7310,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,(R (R Z4142 u14 14) u78 78),Z263,Z263⟩,⟨(R u24 Z1106 24),Z5229,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1970,Z6758,Z1970,Z1970⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7527,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4745,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1341,Z5570,Z1341,Z1341⟩,⟨(R u108 Z2165 108),Z6948,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3198,(R Z7711 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z555,(R (R Z4916 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1483 29),Z6078,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z7142,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R Z7814 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z925 84),(R (R Z5116 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6605,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z7352 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4164 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u88 88),Z5301,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z6801,Z1999,Z1999⟩,⟨Z2952,Z7554,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z441 65),Z4770,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5653 u100 100),Z1369,Z1369⟩,⟨Z2209,Z7010,Z2209,Z2209⟩,⟨(R u127 Z3294 127),(R Z7740 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z573,Z4964,Z573,Z573⟩,⟨(R u29 Z1507 29),Z6162,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7177,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3579,(R Z7848 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),(R (R Z5139 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1843 u44 44),Z6679,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2726 113),Z7374,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨(R Z1195 u88 88),Z5459,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2042 56),Z6842,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2998 u124 124),Z7597,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z501,(R Z4816 u100 100),Z501,Z501⟩,⟨Z1409,Z5809,Z1409,Z1409⟩,⟨(R u108 Z2269 108),Z7043,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,(R Z7765 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4992 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6290 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2505 49),Z7240,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z787 16),(R (R Z5064 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7271 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4115,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1953,Z6740,Z1953,Z1953⟩,⟨Z2785,Z7498,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R Z4591 u103 103),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u93 Z1292 93),Z5536,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z6873 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7692,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z537,Z4887,Z537,Z537⟩,⟨(R u84 Z1447 84),Z6018,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),Z7102,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7796 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),Z6554,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2576 49),Z7315,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4147 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z1974,Z6765,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7534,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z392,(R (R Z4754 u14 14) u78 78),Z392,Z392⟩,⟨Z1348,Z5587,Z1348,Z1348⟩,⟨(R u108 Z2174 108),Z6953,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3208 u125 125),Z7725,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z559,Z4925,Z559,Z559⟩,⟨(R u93 Z1487 93),Z6094,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z7148,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3503,Z7833,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z929,(R (R Z5120 u14 14) u78 78),Z929,Z929⟩,⟨Z1819,Z6614,Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z7357,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,(R (R Z4170 u14 14) u78 78),Z309,Z309⟩,⟨(R u24 Z1155 24),Z5420,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2003,Z6809,Z2003,Z2003⟩,⟨Z2965,(R Z7560 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4779,Z455,Z455⟩,⟨Z1381,(R Z5681 u103 103),Z1381,Z1381⟩,⟨(R Z2213 u44 44),Z7014,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,Z7745,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z582 16),(R Z4971 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1530 93),Z6198,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7182,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3591⟩⟩,⟨⟨⟨Z139,(R (R Z3980 u14 14) u78 78),Z139,Z139⟩,⟨Z988,(R (R Z5143 u14 14) u78 78),Z988,Z988⟩,⟨(R u109 Z1905 109),(R Z6686 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2746 56),Z7385,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z340,Z4362,Z340,Z340⟩,⟨(R Z1199 u88 88),Z5476,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2046 56),Z6846,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3008 60),Z7606,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4830 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1413,Z5879,Z1413,Z1413⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7055,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3359,Z7771,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5005,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z6366,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z7248,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,Z5022,Z768,Z768⟩,⟨Z1639,Z6382,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z7256 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z3996,Z163,Z163⟩,⟨(R u84 Z1024 84),(R (R (R Z5151 u14 14) u78 78) u100 100),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1931,(R Z6706 u64 64),Z1931,Z1931⟩,⟨Z2768,Z7390,Z2768,Z2768⟩⟩,⟨⟨(R Z350 u103 103),(R Z4392 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1215 24),Z5501,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2071,Z6853,Z2071,Z2071⟩,⟨(R u127 Z3038 127),(R Z7611 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z513,(R Z4841 u103 103),Z513,Z513⟩,⟨(R u60 Z1420 60),Z5962,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z7084,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨(R u16 (R Z798 u14 14) 16),(R (R Z5071 u14 14) u78 78),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1712,Z6510,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7285,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4131 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,Z6748,Z1961,Z1961⟩,⟨(R Z2813 u63 63),Z7516,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z366,Z4734,Z366,Z366⟩,⟨Z1321,(R Z5551 u103 103),Z1321,Z1321⟩,⟨Z2145,Z6878,Z2145,Z2145⟩,⟨(R Z3179 u64 64),Z7703,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4909 u14 14) u78 78),Z544,Z544⟩,⟨(R Z1462 u124 124),Z6038,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z7129,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3471,(R Z7807 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R (R Z5106 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1771,Z6578,Z1771,Z1771⟩,⟨(R u49 Z2589 49),Z7323,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,(R (R Z4155 u14 14) u78 78),Z285,Z285⟩,⟨Z1140,(R Z5260 u103 103),Z1140,Z1140⟩,⟨Z1987,Z6771,Z1987,Z1987⟩,⟨(R u113 Z2927 113),Z7540,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4759 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨Z2180,Z6993,Z2180,Z2180⟩,⟨(R u127 Z3246 127),(R Z7731 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z564,Z4931,Z564,Z564⟩,⟨(R u93 Z1494 93),Z6126,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z7162 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3546,(R Z7841 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z958 u20 20),(R (R (R Z5128 u14 14) u78 78) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,Z6658,Z1828,Z1828⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7364,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z318,(R (R Z4184 u14 14) u78 78),Z318,Z318⟩,⟨Z1186,Z5438,Z1186,Z1186⟩,⟨Z2034,Z6829,Z2034,Z2034⟩,⟨Z2990,Z7585,Z2990,Z2990⟩⟩,⟨⟨Z475,(R Z4803 u100 100),Z475,Z475⟩,⟨Z1392,Z5736,Z1392,Z1392⟩,⟨(R u108 Z2220 108),Z7027,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3324,Z7756,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z600 108),Z4980,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1554 29),(R Z6230 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2467 108),Z7206,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z5042,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z6410,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z7263,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4044,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z5158 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1943,Z6722,Z1943,Z1943⟩,⟨Z2778,(R Z7397 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z354,(R Z4516 u100 100),Z354,Z354⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5525,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6858,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),Z7624,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z524,Z4854,Z524,Z524⟩,⟨(R u60 Z1432 60),Z5986,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),Z7089,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 (R Z803 u14 14) 16),(R (R Z5091 u14 14) u78 78),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1735,(R Z6530 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z7292 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4138 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1091,Z5217,Z1091,Z1091⟩,⟨Z1967,Z6754,Z1967,Z1967⟩,⟨(R u56 Z2841 56),Z7523,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4740,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1329,(R Z5560 u103 103),Z1329,Z1329⟩,⟨(R Z2158 u44 44),Z6887,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3183,Z7708,Z3183,Z3183⟩⟩,⟨⟨Z550,(R (R (R Z4913 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨(R u29 Z1473 29),Z6062,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z7134,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R Z7811 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),(R (R Z5110 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,Z6594,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z7345,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),Z5283,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1995,Z6793,Z1995,Z1995⟩,⟨(R u113 Z2939 113),Z7544,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4763 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,Z5633,Z1359,Z1359⟩,⟨Z2203,Z7003,Z2203,Z2203⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7737,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z568,Z4955,Z568,Z568⟩,⟨(R u29 Z1501 29),Z6146,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z7168,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,(R Z7845 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),(R (R Z5133 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,(R Z6671 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7371,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z323,Z4247,Z323,Z323⟩,⟨Z1192,Z5452,Z1192,Z1192⟩,⟨(R u56 Z2038 56),(R Z6838 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2994 u124 124),Z7592,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z489,Z4808,Z489,Z489⟩,⟨Z1406,(R (R Z5763 u100 100) u103 103),Z1406,Z1406⟩,⟨(R u108 Z2225 108),(R Z7033 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,Z7761,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z611 108),Z4984,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1580 93),Z6270,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),Z7219,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z784 16),(R (R Z5061 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z7268,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z4063,Z178,Z178⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1948,Z6731,Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z7493,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4559 u100 100) u103 103),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1281 93),Z5533,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6862 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3067 60),Z7688,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z533,Z4874,Z533,Z533⟩,⟨Z1442,Z6006,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R Z7094 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R Z7793 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5095 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6546,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7311,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4143 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1107 24),Z5233,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1971,Z6759,Z1971,Z1971⟩,⟨(R u56 Z2852 56),(R Z7530 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z380,Z4749,Z380,Z380⟩,⟨Z1342,Z5572,Z1342,Z1342⟩,⟨(R u108 Z2166 108),Z6949,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3199,Z7718,Z3199,Z3199⟩⟩,⟨⟨Z556,(R (R Z4919 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),(R Z7144 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3498,Z7815,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R (R (R Z5117 u14 14) u78 78) u100 100),Z926,Z926⟩,⟨(R (R Z1814 u100 100) u103 103),Z6606,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z7353,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4166 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z2000,Z6802,Z2000,Z2000⟩,⟨(R u60 Z2958 60),(R Z7556 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,(R Z5655 u103 103),Z1374,Z1374⟩,⟨(R Z2210 u44 44),Z7011,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3300 127),Z7742,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4967,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1509 29),(R Z6166 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),Z7178,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3581,(R Z7852 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3977 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z972 84),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1871,Z6681,Z1871,Z1871⟩,⟨(R Z2731 u125 125),Z7375,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z331,(R Z4332 u100 100),Z331,Z331⟩,⟨(R Z1196 u88 88),(R Z5464 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2043,Z6843,Z2043,Z2043⟩,⟨Z2999,Z7600,Z2999,Z2999⟩⟩,⟨⟨Z505,Z4817,Z505,Z505⟩,⟨Z1410,(R Z5821 u103 103),Z1410,Z1410⟩,⟨(R u108 Z2272 108),Z7045,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3353,(R Z7767 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4997,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R Z6291 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z7242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z794 16),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6446 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z7278,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4122 u14 14) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1042,(R (R Z5172 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1954,Z6742,Z1954,Z1954⟩,⟨(R Z2786 u120 120),(R Z7500 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4592 u103 103),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1293 93),Z5537,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6874,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7696 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4904 u14 14) u78 78),Z538,Z538⟩,⟨(R u84 Z1450 84),Z6022,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),(R Z7106 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,Z7803,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z5102 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1762 u100 100),Z6562,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2578 49),Z7317,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4148 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨Z1975,Z6766,Z1975,Z1975⟩,⟨(R (R u56 Z2861 56) u64 64),Z7535,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4755 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1349,Z5593,Z1349,Z1349⟩,⟨(R u108 Z2175 108),(R Z6958 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3209 u125 125),(R Z7726 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z560,Z4926,Z560,Z560⟩,⟨(R u93 Z1489 93),(R Z6098 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z7149,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3505,Z7834,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,(R (R Z5121 u14 14) u78 78),Z934,Z934⟩,⟨Z1821,Z6618,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7359,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,(R (R Z4171 u14 14) u78 78),Z310,Z310⟩,⟨(R u24 Z1158 24),(R Z5423 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,Z6810,Z2030,Z2030⟩,⟨Z2978,(R Z7563 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1383,(R (R Z5709 u100 100) u103 103),Z1383,Z1383⟩,⟨(R Z2214 u44 44),(R Z7015 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩,⟨⟨Z593,Z4972,Z593,Z593⟩,⟨(R u93 Z1531 93),Z6202,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z7183,Z2435,Z2435⟩,Z3594⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5146 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1906 109),Z6690,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),Z7386,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z343,Z4364,Z343,Z343⟩,⟨(R u24 Z1204 24),Z5479,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2047 56),(R Z6847 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3009 60),Z7607,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z509,Z4831,Z509,Z509⟩,⟨Z1414,Z5935,Z1414,Z1414⟩,⟨(R (R u108 Z2291 108) u124 124),Z7058,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3366,Z7772,Z3366,Z3366⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5007,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6369,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2510 113),Z7249,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z5027,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z6386,Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z7257,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4018 u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1937,(R Z6710 u64 64),Z1937,Z1937⟩,⟨Z2769,(R Z7391 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z351 u103 103),Z4436,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5514,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6854,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3042 127),Z7618,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z518,(R Z4849 u100 100),Z518,Z518⟩,⟨(R u60 Z1423 60),Z5966,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z7085,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3378,Z7784,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 (R Z799 u14 14) 16),(R (R Z5088 u14 14) u78 78),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1723,Z6514,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z7286 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4132 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,Z6750,Z1962,Z1962⟩,⟨(R u127 Z2828 127),Z7517,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4737,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1322,Z5552,Z1322,Z1322⟩,⟨Z2154,(R Z6880 u64 64),Z2154,Z2154⟩,⟨(R Z3180 u64 64),(R Z7704 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z545,(R (R Z4910 u14 14) u78 78),Z545,Z545⟩,⟨(R u29 Z1468 29),Z6046,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z7131,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3472,Z7808,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R (R (R Z5107 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨Z1772,Z6582,Z1772,Z1772⟩,⟨(R u49 Z2590 49),Z7324,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,(R (R Z4156 u14 14) u78 78),Z286,Z286⟩,⟨Z1141,(R (R Z5269 u100 100) u103 103),Z1141,Z1141⟩,⟨Z1989,Z6773,Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z7541,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R (R Z4760 u14 14) u78 78) u103 103),Z406,Z406⟩,⟨Z1356,(R (R Z5609 u100 100) u103 103),Z1356,Z1356⟩,⟨Z2182,Z6995,Z2182,Z2182⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7733,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨(R u93 Z1496 93),Z6130,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z7163,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3547,(R Z7842 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u20 20),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,Z6662,Z1830,Z1830⟩,⟨Z2681,Z7365,Z2681,Z2681⟩⟩,⟨⟨Z320,Z4195,Z320,Z320⟩,⟨Z1187,Z5441,Z1187,Z1187⟩,⟨Z2035,Z6830,Z2035,Z2035⟩,⟨Z2991,(R Z7587 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z483,Z4804,Z483,Z483⟩,⟨Z1394,Z5745,Z1394,Z1394⟩,⟨(R u108 Z2222 108),Z7028,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,Z7757,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z601 108),(R Z4981 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1564 29),Z6254,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),Z7207,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R (R Z5058 u14 14) u78 78),Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z6414,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R Z7264 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z172,(R (R Z4050 u14 14) u78 78),Z172,Z172⟩,⟨(R u84 Z1035 84),(R (R Z5159 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1945,Z6723,Z1945,Z1945⟩,⟨Z2779,Z7490,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z355 16),(R Z4555 u100 100),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1254,Z5526,Z1254,Z1254⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6859,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z7625,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,(R Z4859 u100 100),Z525,Z525⟩,⟨(R Z1434 u20 20),Z5990,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2305 45),Z7091,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3386,Z7788,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6534,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7307,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,(R (R Z4139 u14 14) u78 78),Z244,Z244⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1968,Z6755,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7525,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u16 Z371 16),Z4742,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1330,(R Z5564 u103 103),Z1330,Z1330⟩,⟨(R Z2159 u44 44),Z6893,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3195,Z7709,Z3195,Z3195⟩⟩,⟨⟨Z551,(R (R Z4914 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1475 29),Z6066,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z7137,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,Z7812,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,⟨(R u84 Z923 84),(R (R Z5113 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1791,(R Z6598 u64 64),Z1791,Z1791⟩,⟨(R u113 Z2604 113),Z7347,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4162 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u88 88),(R Z5286 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z6797,Z1996,Z1996⟩,⟨(R Z2942 u125 125),(R Z7545 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4766 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5636,Z1360,Z1360⟩,⟨Z2204,Z7004,Z2204,Z2204⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7738,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4957,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1504 29),Z6150,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2397 45),(R Z7169 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3575,Z7846,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),(R (R Z5136 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1839 u44 44),Z6674,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2719 113),Z7372,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z325,Z4314,Z325,Z325⟩,⟨Z1193,Z5455,Z1193,Z1193⟩,⟨(R u56 Z2040 56),Z6839,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2995 u124 124),Z7593,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨Z1407,(R Z5794 u103 103),Z1407,Z1407⟩,⟨Z2235,(R Z7035 u64 64),Z2235,Z2235⟩,⟨Z3341,(R Z7762 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z612 u80 80),Z4989,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z6274,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),Z7222,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z785 16),(R (R Z5062 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z7269,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4065,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1039 84),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1950,Z6734,Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z7495,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4560 u100 100) u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1286 93),(R Z5534 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6869,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7689,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z534,(R Z4876 u103 103),Z534,Z534⟩,⟨(R u84 Z1444 84),Z6010,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2314 109),Z7097,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7794,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5096 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u100 100),Z6547,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),Z7312,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4144 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1108 24),Z5236,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1972,Z6760,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7531,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z383,(R (R Z4751 u14 14) u78 78),Z383,Z383⟩,⟨Z1345,Z5575,Z1345,Z1345⟩,⟨Z2170,Z6950,Z2170,Z2170⟩,⟨(R Z3205 u125 125),(R Z7722 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z557,Z4923,Z557,Z557⟩,⟨(R u93 Z1485 93),Z6086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z7146,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R Z7816 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R (R Z5118 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1815 u100 100),Z6607,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),Z7354,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4167 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1149 24),Z5418,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2001,Z6803,Z2001,Z2001⟩,⟨(R u60 Z2959 60),Z7557,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4774 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,Z5658,Z1377,Z1377⟩,⟨(R Z2211 u44 44),Z7012,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3306,Z7743,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z577 16),Z4968,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1527 93),Z6170,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7179,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3978 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R (R Z5141 u14 14) u78 78),Z979,Z979⟩,⟨(R u45 Z1873 45),Z6682,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R Z7376 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z332,Z4336,Z332,Z332⟩,⟨(R Z1197 u88 88),Z5474,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2044 56),Z6844,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3002 60),Z7601,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4818 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1411,(R Z5830 u103 103),Z1411,Z1411⟩,⟨(R u108 Z2275 108),(R Z7052 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3355,(R Z7768 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5002 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1591 93),Z6350,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z7244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z795 16),(R (R Z5066 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z7280,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,(R (R Z4123 u14 14) u78 78),Z194,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z6743,Z1956,Z1956⟩,⟨Z2787,Z7512,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z363 24),Z4616,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1299 93),(R Z5544 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6875,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7697,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z539,(R (R Z4906 u14 14) u78 78),Z539,Z539⟩,⟨Z1451,(R Z6026 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z7120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,Z7804,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),(R (R Z5103 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,(R Z6566 u64 64),Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z7318,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,(R (R (R Z4150 u14 14) u78 78) u100 100),Z276,Z276⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨Z1976,Z6768,Z1976,Z1976⟩,⟨Z2893,Z7536,Z2893,Z2893⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4756 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1350,(R Z5600 u103 103),Z1350,Z1350⟩,⟨(R u108 Z2176 108),Z6984,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3242 127),Z7727,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z561,(R Z4927 u100 100),Z561,Z561⟩,⟨(R u93 Z1490 93),Z6106,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R Z7151 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,Z7835,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,(R (R Z5122 u14 14) u78 78),Z936,Z936⟩,⟨Z1822,Z6622,Z1822,Z1822⟩,⟨Z2628,Z7360,Z2628,Z2628⟩⟩,⟨⟨Z314,(R (R Z4172 u14 14) u78 78),Z314,Z314⟩,⟨Z1165,Z5426,Z1165,Z1165⟩,⟨Z2031,Z6813,Z2031,Z2031⟩,⟨Z2979,(R Z7565 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z462,Z4799,Z462,Z462⟩,⟨Z1384,(R Z5717 u103 103),Z1384,Z1384⟩,⟨(R u108 Z2217 108),Z7022,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,(R Z7747 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z594,Z4973,Z594,Z594⟩,⟨(R u93 Z1533 93),Z6210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2450 16),(R Z7187 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3596⟩⟩,⟨⟨⟨Z150,Z3991,Z150,Z150⟩,⟨(R u84 Z1018 84),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1917 109),Z6694,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2749 56),(R Z7387 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z347,(R Z4382 u100 100),Z347,Z347⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5489,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2048,Z6848,Z2048,Z2048⟩,⟨Z3015,Z7608,Z3015,Z3015⟩⟩,⟨⟨(R Z510 u78 78),Z4836,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1416,Z5939,Z1416,Z1416⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z7063,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩,⟨⟨Z724,Z5010,Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6370,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2511 113),Z7251,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36000 ok36000)
